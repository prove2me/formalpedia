-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_4_5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:41:00.878998+00:00
-- url     : https://prove2.me/submissions/93486684-07d8-4518-8f31-2e5a82e26dc7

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

def smallRowParametersB8T4Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)]⟩,(5184621273129/8000000000000:ℚ),(4191797273129/8000000000000:ℚ),(56221/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (232871063/1606092000:ℚ) (145661837366,148502010276)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (2414697937/12848736000:ℚ) (257078210056,261411833610)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (145661837366,148502010276), powerIntervalFromScaled (882523/3212184:ℚ) (590536986665,598215756045)⟩,⟨powerIntervalFromScaled (232776986439010057/500000000000000000:ℚ) (3278405840064,3283659994720), powerIntervalFromScaled (710251925073397333/1000000000000000000:ℚ) (6070898597904,6075250771350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (257078210056,261411833610), powerIntervalFromScaled (1595946611/5139494400:ℚ) (772137306099,781220365739)⟩,⟨powerIntervalFromScaled (223626755954310057/500000000000000000:ℚ) (3092126970003,3097342744384), powerIntervalFromScaled (699110287804397333/1000000000000000000:ℚ) (5932481300310,5936930859970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235)⟩,⟨powerIntervalFromScaled (206200371179510057/500000000000000000:ℚ) (2747011421704,2752112696559), powerIntervalFromScaled (678792703011597333/1000000000000000000:ℚ) (5682669235931,5687282750470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (590536986665,598215756045), powerIntervalFromScaled (1090913437/3212184000:ℚ) (939437364788,949637663649)⟩,⟨powerIntervalFromScaled (313978186583258537/500000000000000000:ℚ) (5072669527148,5077615665618), powerIntervalFromScaled (74877767858683311/100000000000000000:ℚ) (6557172368691,6561147173284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (772137306099,781220365739), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1145606435257,1156996609694)⟩,⟨powerIntervalFromScaled (303610239281008537/500000000000000000:ℚ) (4830187936233,4835237709977), powerIntervalFromScaled (73061764664343311/100000000000000000:ℚ) (6326488265928,6330648787402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405)⟩,⟨powerIntervalFromScaled (282411209895458537/500000000000000000:ℚ) (4346203515421,4351406959270), powerIntervalFromScaled (69598099217363311/100000000000000000:ℚ) (5893785711925,5898261672370)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (939437364788,949637663649), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (666969814713195661/1000000000000000000:ℚ) (5538867045587,5543567835362), powerIntervalFromScaled (786611387053602759/1000000000000000000:ℚ) (7046019167788,7049562415570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1145606435257,1156996609694), powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567)⟩,⟨powerIntervalFromScaled (644622573035795661/1000000000000000000:ℚ) (5270247031615,5275096386054), powerIntervalFromScaled (765994480006702759/1000000000000000000:ℚ) (6778258625474,6782044505618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (594467370641395661/1000000000000000000:ℚ) (4682923063498,4688027302889), powerIntervalFromScaled (723789457144902759/1000000000000000000:ℚ) (6240425511566,6244652251479)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (561399637/1284873600:ℚ) (1631179182960,1644741130732)⟩,⟨powerIntervalFromScaled (89295256431861771/125000000000000000:ℚ) (6122213298825,6126528212640), powerIntervalFromScaled (193841377015614257/250000000000000000:ℚ) (6899559680662,6903237488206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567), powerIntervalFromScaled (381364945/822319104:ℚ) (1858651022853,1872987379907)⟩,⟨powerIntervalFromScaled (86442178317174271/125000000000000000:ℚ) (5838975431529,5843488162836), powerIntervalFromScaled (188277559966489257/250000000000000000:ℚ) (6612590824955,6616519263436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818)⟩,⟨powerIntervalFromScaled (79678973668286771/125000000000000000:ℚ) (5184709345292,5189601929461), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1631179182960,1644741130732), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1908153071074,1922640479829)⟩,⟨powerIntervalFromScaled (359616452806749461/500000000000000000:ℚ) (6183201194707,6187471022977), powerIntervalFromScaled (390049782049265701/500000000000000000:ℚ) (6961095217734,6964717027357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1858651022853,1872987379907), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2138269420663,2153384094210)⟩,⟨powerIntervalFromScaled (348079272087699461/500000000000000000:ℚ) (5895979115624,5900453589302), powerIntervalFromScaled (378676190054615701/500000000000000000:ℚ) (6666994582301,6670876855424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382)⟩,⟨powerIntervalFromScaled (319028947729099461/500000000000000000:ℚ) (5192139657747,5197028566574), powerIntervalFromScaled (351690928896265701/500000000000000000:ℚ) (5985430128612,5989842976565)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1908153071074,1922640479829), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2208876031505,2224159836663)⟩,⟨powerIntervalFromScaled (143854036628667449/200000000000000000:ℚ) (6183668678700,6187938158037), powerIntervalFromScaled (48752385331948651/62500000000000000:ℚ) (6960296027590,6963918569500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2138269420663,2153384094210), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2439299980103,2455065525993)⟩,⟨powerIntervalFromScaled (139235922842067449/200000000000000000:ℚ) (5896239423120,5900713720275), powerIntervalFromScaled (47314158147017401/62500000000000000:ℚ) (6662810721052,6666696567146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246)⟩,⟨powerIntervalFromScaled (126808307417007449/200000000000000000:ℚ) (5144533712764,5149445904195), powerIntervalFromScaled (43689751125348651/62500000000000000:ℚ) (5931561988209,5936012179297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2208876031505,2224159836663), powerIntervalFromScaled (429021187/803046000:ℚ) (2533651709910,2549585208540)⟩,⟨powerIntervalFromScaled (178618951772571751/250000000000000000:ℚ) (6123635462195,6127949334563), powerIntervalFromScaled (24224484762325529/31250000000000000:ℚ) (6897197445156,6900877386708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2439299980103,2455065525993), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2761988908145,2778263467212)⟩,⟨powerIntervalFromScaled (172901995305771751/250000000000000000:ℚ) (5839844447201,5844356601249), powerIntervalFromScaled (23504409922956779/31250000000000000:ℚ) (6600181901746,6604120780307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249)⟩,⟨powerIntervalFromScaled (156347999754846751/250000000000000000:ℚ) (5042480309958,5047440274472), powerIntervalFromScaled (10782586705964327/15625000000000000:ℚ) (5821101822288,5825626385260)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2533651709910,2549585208540), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2882768228232,2899187804887)⟩,⟨powerIntervalFromScaled (140971005349058207/200000000000000000:ℚ) (6003725274609,6008125281207), powerIntervalFromScaled (765541772477257037/1000000000000000000:ℚ) (6772415812838,6776206820434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2761988908145,2778263467212), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3106571021589,3123198857199)⟩,⟨powerIntervalFromScaled (136490784302818207/200000000000000000:ℚ) (5727435195405,5732020468829), powerIntervalFromScaled (742708052653757037/1000000000000000000:ℚ) (6479782004267,6483820432158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3809700283682,3826524962779)⟩,⟨powerIntervalFromScaled (122424262191218207/200000000000000000:ℚ) (4887159760125,4892186723091), powerIntervalFromScaled (676544399111957037/1000000000000000000:ℚ) (5655233879602,5659864452191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2882768228232,2899187804887), powerIntervalFromScaled (384895037/642436800:ℚ) (3256499854430,3273225637226)⟩,⟨powerIntervalFromScaled (690416525756833409/1000000000000000000:ℚ) (5825174855152,5829696728847), powerIntervalFromScaled (751123225983316351/1000000000000000000:ℚ) (6587156418252,6591106219620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3106571021589,3123198857199), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3473270861798,3490082850365)⟩,⟨powerIntervalFromScaled (668730804442933409/1000000000000000000:ℚ) (5560212480186,5564900650458), powerIntervalFromScaled (728742946647616351/1000000000000000000:ℚ) (6302822575839,6307001474603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3809700283682,3826524962779), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445)⟩,⟨powerIntervalFromScaled (594244435334933409/1000000000000000000:ℚ) (4680361523618,4685466652168), powerIntervalFromScaled (658430020438316351/1000000000000000000:ℚ) (5435721002605,5440481100966)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3256499854430,3273225637226), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (314404506660920491/500000000000000000:ℚ) (5082719819631,5087661297983), powerIntervalFromScaled (747880052895085881/1000000000000000000:ℚ) (6545709055463,6549693367202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3473270861798,3490082850365), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681)⟩,⟨powerIntervalFromScaled (304658669285420491/500000000000000000:ℚ) (4854538067272,4859578208906), powerIntervalFromScaled (726202952158285881/1000000000000000000:ℚ) (6270802925908,6275006486084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063)⟩,⟨powerIntervalFromScaled (263208879316320491/500000000000000000:ℚ) (3921935982211,3927210671132), powerIntervalFromScaled (651701240002685881/1000000000000000000:ℚ) (5354879665467,5359684286438)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (359902776986862769/500000000000000000:ℚ) (6190383796122,6194648257647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (350151194825462769/500000000000000000:ℚ) (5947243274325,5951682666788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (308655278190212769/500000000000000000:ℚ) (4947712834923,4952714508422)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (434529073097/1000000000000:ℚ) (2964643216095,2969823489011)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159), powerIntervalFromScaled (527096249/401523000:ℚ) (18098030086144,18147345214437)⟩,⟨powerIntervalFromScaled (36368666908778207/200000000000000000:ℚ) (831972615950,834948451596), powerIntervalFromScaled (632884559781785881/1000000000000000000:ℚ) (5130845652380,5135764421445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360), powerIntervalFromScaled (33182430503/25697472000:ℚ) (17458976743741,17503663853624)⟩,⟨powerIntervalFromScaled (28813560993418207/200000000000000000:ℚ) (592363746241,594772567920), powerIntervalFromScaled (568516423700485881/1000000000000000000:ℚ) (4387729152905,4392922330303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983)⟩,⟨powerIntervalFromScaled (59686769685538207/200000000000000000:ℚ) (1713770658219,1718116789565), powerIntervalFromScaled (742977988136385881/1000000000000000000:ℚ) (6483217655446,6487253286870)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (18098030086144,18147345214437), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (54157396642811771/125000000000000000:ℚ) (2952013244484,2957189576963), powerIntervalFromScaled (7589693034505601/7812500000000000:ℚ) (9586720011476,9587301028813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33182430503/25697472000:ℚ) (17458976743741,17503663853624), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388)⟩,⟨powerIntervalFromScaled (46169229862774271/125000000000000000:ℚ) (2338954639859,2343839292699), powerIntervalFromScaled (13682352352870577/15625000000000000:ℚ) (8239323302808,8241614888198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273)⟩,⟨powerIntervalFromScaled (67817155160524271/125000000000000000:ℚ) (4098342498513,4103595182002), powerIntervalFromScaled (33424391186631779/31250000000000000:ℚ) (11029427597802,11030981708685)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24463446988867,24564042592270)⟩,⟨powerIntervalFromScaled (773237269479695661/1000000000000000000:ℚ) (6871951854823,6875654530305), powerIntervalFromScaled (1081579382759402759/1000000000000000000:ℚ) (11210117918793,11211959475830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23338376084758,23429284789600)⟩,⟨powerIntervalFromScaled (678203926070395661/1000000000000000000:ℚ) (5675480538396,5680098540953), powerIntervalFromScaled (968103602492402759/1000000000000000000:ℚ) (9538145935107,9538793584261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206)⟩,⟨powerIntervalFromScaled (870522392105495661/1000000000000000000:ℚ) (8168758731939,8171131609637), powerIntervalFromScaled (1171857977153002759/1000000000000000000:ℚ) (12598671250810,12602857002382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24463446988867,24564042592270), powerIntervalFromScaled (252516587/160609200:ℚ) (26817142046702,26938765346372)⟩,⟨powerIntervalFromScaled (456942419209058537/500000000000000000:ℚ) (8769034540672,8770688707422), powerIntervalFromScaled (124632791189053311/100000000000000000:ℚ) (13781612921578,13787970913695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23338376084758,23429284789600), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25504425942483,25614197966588)⟩,⟨powerIntervalFromScaled (400688874003608537/500000000000000000:ℚ) (7239789503454,7243148027620), powerIntervalFromScaled (111387117391213311/100000000000000000:ℚ) (11700941111155,11703584463916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474)⟩,⟨powerIntervalFromScaled (501687879315058537/500000000000000000:ℚ) (10049209884034,10049280820939), powerIntervalFromScaled (132754652040073311/100000000000000000:ℚ) (15109039222616,15118008584281)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26817142046702,26938765346372), powerIntervalFromScaled (10309053917/6424368000:ℚ) (28037979494747,28170891944492)⟩,⟨powerIntervalFromScaled (1103829026622359881/1000000000000000000:ℚ) (11547598565680,11549988177225), powerIntervalFromScaled (1286527303259197333/1000000000000000000:ℚ) (14433844577246,14441463691303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25504425942483,25614197966588), powerIntervalFromScaled (9475456273/6046464000:ℚ) (26626561091154,26746445005279)⟩,⟨powerIntervalFromScaled (972557416200459881/1000000000000000000:ℚ) (9602222974235,9602782650900), powerIntervalFromScaled (1144082609337897333/1000000000000000000:ℚ) (12166068394325,12169498961561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716)⟩,⟨powerIntervalFromScaled (1184306277152759881/1000000000000000000:ℚ) (12794085564662,12798619507368), powerIntervalFromScaled (1362746384281597333/1000000000000000000:ℚ) (15696100409573,15706279183977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (28037979494747,28170891944492), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29288288357285,29433017581894)⟩,⟨powerIntervalFromScaled (1177861490665674001/1000000000000000000:ℚ) (12692797126569,12697150051630), powerIntervalFromScaled (1367308874753360869/1000000000000000000:ℚ) (15772705372999,15783044321775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9475456273/6046464000:ℚ) (26626561091154,26746445005279), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27774894201863,27905352709298)⟩,⟨powerIntervalFromScaled (1036719650306374001/1000000000000000000:ℚ) (10539320771633,10540116881044), powerIntervalFromScaled (1214542387493760869/1000000000000000000:ℚ) (13272638848603,13278043509315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501)⟩,⟨powerIntervalFromScaled (1253369951002174001/1000000000000000000:ℚ) (13895185121451,13901759571073), powerIntervalFromScaled (1438212830614060869/1000000000000000000:ℚ) (16978078146622,16991006393543)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29288288357285,29433017581894), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30568174996146,30725256550739)⟩,⟨powerIntervalFromScaled (313048261329179767/250000000000000000:ℚ) (13876183959611,13882722101421), powerIntervalFromScaled (362113149975655251/250000000000000000:ℚ) (17154440784095,17167758439941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27774894201863,27905352709298), powerIntervalFromScaled (55794477001/34263296000:ℚ) (28949516773321,29091019375892)⟩,⟨powerIntervalFromScaled (275213407443629767/250000000000000000:ℚ) (11502286501209,11504601692958), powerIntervalFromScaled (321257220604480251/250000000000000000:ℚ) (14409363649863,14416934649572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109)⟩,⟨powerIntervalFromScaled (330605586754054767/250000000000000000:ℚ) (15024165290159,15032962491758), powerIntervalFromScaled (378430988609905251/250000000000000000:ℚ) (18291940547522,18307831450043)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30568174996146,30725256550739), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31877744058664,32047721323156)⟩,⟨powerIntervalFromScaled (663406524048560057/500000000000000000:ℚ) (15096881209835,15105825867685), powerIntervalFromScaled (1529946199645242107/1000000000000000000:ℚ) (18578180263199,18594735008807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (28949516773321,29091019375892), powerIntervalFromScaled (21316721023/12848736000:ℚ) (30150518876005,30303541786523)⟩,⟨powerIntervalFromScaled (582473612907310057/500000000000000000:ℚ) (12490593614019,12494588662738), powerIntervalFromScaled (1355528245981942107/1000000000000000000:ℚ) (15575145784690,15585072751320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643)⟩,⟨powerIntervalFromScaled (695725536772060057/500000000000000000:ℚ) (16179996196046,16191195695700), powerIntervalFromScaled (1589265637993942107/1000000000000000000:ℚ) (19636633679021,19655697645051)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31877744058664,32047721323156), powerIntervalFromScaled (2228523133/1284873600:ℚ) (33217098537849,33400522614760)⟩,⟨powerIntervalFromScaled (700855715545867077/500000000000000000:ℚ) (16354076284427,16365648120776), powerIntervalFromScaled (1611778070637501391/1000000000000000000:ℚ) (20043112804244,20063162494343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (30150518876005,30303541786523), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31377989200718,31543015258125)⟩,⟨powerIntervalFromScaled (614494456412917077/500000000000000000:ℚ) (13503223210923,13509056346014), powerIntervalFromScaled (1426027334974001391/1000000000000000000:ℚ) (16768949788371,16781419703384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502)⟩,⟨powerIntervalFromScaled (730222175496017077/500000000000000000:ℚ) (17361703100767,17375481730046), powerIntervalFromScaled (1664824477311701391/1000000000000000000:ℚ) (21011155537940,21033600175981)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (33217098537849,33400522614760), powerIntervalFromScaled (22493621767/12848736000:ℚ) (33897977055731,34088333588459)⟩,⟨powerIntervalFromScaled (376650673193201909/250000000000000000:ℚ) (18166727526503,18182330060584), powerIntervalFromScaled (1624393639700835531/1000000000000000000:ℚ) (20272034863373,20292644942628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31377989200718,31543015258125), powerIntervalFromScaled (350518547911/205579776000:ℚ) (32001677296338,32172888039891)⟩,⟨powerIntervalFromScaled (330672939764926909/250000000000000000:ℚ) (15028623945956,15037430174427), powerIntervalFromScaled (1432849084844035531/1000000000000000000:ℚ) (16885925051854,16898650873098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982)⟩,⟨powerIntervalFromScaled (389778750507751909/250000000000000000:ℚ) (19096349970820,19114122551501), powerIntervalFromScaled (1674182559553135531/1000000000000000000:ℚ) (21183410340413,21206287963987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (33897977055731,34088333588459), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34586339829339,34783769444803)⟩,⟨powerIntervalFromScaled (96560406441216933/62500000000000000:ℚ) (18844450684344,18861628669602), powerIntervalFromScaled (1664828844697490491/1000000000000000000:ℚ) (21011235825797,21033680665180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (350518547911/205579776000:ℚ) (32001677296338,32172888039891), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32632015104641,32809533691723)⟩,⟨powerIntervalFromScaled (84708532945010683/62500000000000000:ℚ) (15571937145125,15581857450274), powerIntervalFromScaled (1467405269389490491/1000000000000000000:ℚ) (17482371168065,17496419821092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532)⟩,⟨powerIntervalFromScaled (99640604895848183/62500000000000000:ℚ) (19726399152864,19745679768081), powerIntervalFromScaled (1711279340070390491/1000000000000000000:ℚ) (21870571627993,21895196458503)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34586339829339,34783769444803), powerIntervalFromScaled (22910402641/12848736000:ℚ) (35282199292392,35486843555494)⟩,⟨powerIntervalFromScaled (791698251552997933/500000000000000000:ℚ) (19531091846675,19549901844008), powerIntervalFromScaled (852670337798939859/500000000000000000:ℚ) (21760105244469,21784447072647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32632015104641,32809533691723), powerIntervalFromScaled (356819222273/205579776000:ℚ) (33269013344065,33452963737584)⟩,⟨powerIntervalFromScaled (693982015318097933/500000000000000000:ℚ) (16120967163441,16132041018309), powerIntervalFromScaled (750976346903439859/500000000000000000:ℚ) (18085112321058,18100527562545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220)⟩,⟨powerIntervalFromScaled (814685527594297933/500000000000000000:ℚ) (20362578946873,20383411704067), powerIntervalFromScaled (874185796885239859/500000000000000000:ℚ) (22564483900596,22590904691550)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (35282199292392,35486843555494), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35985567785366,36197569193175)⟩,⟨powerIntervalFromScaled (40547289824711059/25000000000000000:ℚ) (20226567973266,20247066454060), powerIntervalFromScaled (436481979868778127/250000000000000000:ℚ) (22518559562207,22544860532100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (356819222273/205579776000:ℚ) (33269013344065,33452963737584), powerIntervalFromScaled (179984779727/102789888000:ℚ) (33912682655043,34103189618589)⟩,⟨powerIntervalFromScaled (35514324953893559/25000000000000000:ℚ) (16675605691673,16687872241444), powerIntervalFromScaled (384122490504128127/250000000000000000:ℚ) (18694037898583,18710863152264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027)⟩,⟨powerIntervalFromScaled (41611945815713559/25000000000000000:ℚ) (21004783300500,21027211960014), powerIntervalFromScaled (446364473690078127/250000000000000000:ℚ) (23265038424782,23293303578328)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35985567785366,36197569193175), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36696457557033,36915959533055)⟩,⟨powerIntervalFromScaled (1660450699440790071/1000000000000000000:ℚ) (20930798470426,20953041815568), powerIntervalFromScaled (893294696464167129/500000000000000000:ℚ) (23286517590545,23314839777978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (33912682655043,34103189618589), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34563033601247,34760222694318)⟩,⟨powerIntervalFromScaled (1453162186408490071/1000000000000000000:ℚ) (17235746992774,17249245054488), powerIntervalFromScaled (785507854527317129/500000000000000000:ℚ) (19309039783033,19327318139020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053)⟩,⟨powerIntervalFromScaled (1699568739318290071/1000000000000000000:ℚ) (21652908399841,21676976374765), powerIntervalFromScaled (911268424364067129/500000000000000000:ℚ) (23972128659534,24002286225868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36696457557033,36915959533055), powerIntervalFromScaled (367743343/200761500:ℚ) (37414880765959,37642027654493)⟩,⟨powerIntervalFromScaled (1699072774805593181/1000000000000000000:ℚ) (21643705054087,21667749553050), powerIntervalFromScaled (1827323940909662883/1000000000000000000:ℚ) (24063900380888,24094305783323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34563033601247,34760222694318), powerIntervalFromScaled (45783779227/25697472000:ℚ) (35220076670811,35424074244107)⟩,⟨powerIntervalFromScaled (1485730379226993181/1000000000000000000:ℚ) (17801287764734,17816055827081), powerIntervalFromScaled (1605528599871062883/1000000000000000000:ℚ) (19930012222460,19949786436660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695)⟩,⟨powerIntervalFromScaled (1734642531466293181/1000000000000000000:ℚ) (22306852561876,22332602917950), powerIntervalFromScaled (1859607091729862883/1000000000000000000:ℚ) (24685650153553,24717747830407)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (37414880765959,37642027654493), powerIntervalFromScaled (23743964389/12848736000:ℚ) (38140849481966,38375786542545)⟩,⟨powerIntervalFromScaled (1737756796040528271/1000000000000000000:ℚ) (22365211623529,22391113473535), powerIntervalFromScaled (467032608904307311/250000000000000000:ℚ) (24850631105467,24883181640821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (35220076670811,35424074244107), powerIntervalFromScaled (369420570997/205579776000:ℚ) (35883822277513,36094755468304)⟩,⟨powerIntervalFromScaled (1518276386525728271/1000000000000000000:ℚ) (18372127014065,18388203237260), powerIntervalFromScaled (410006832048282311/250000000000000000:ℚ) (20556851711340,20578164204964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791)⟩,⟨powerIntervalFromScaled (1769697991792428271/1000000000000000000:ℚ) (22966516134467,22993991590048), powerIntervalFromScaled (474166822260457311/250000000000000000:ℚ) (25405500449647,25439585581847)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (38140849481966,38375786542545), powerIntervalFromScaled (9539263843/5139494400:ℚ) (38506667153030,38745554056465)⟩,⟨powerIntervalFromScaled (35870291057796743/20000000000000000:ℚ) (23418112798070,23446785034470), powerIntervalFromScaled (935919136072820263/500000000000000000:ℚ) (24922508786549,24955257114489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (35883822277513,36094755468304), powerIntervalFromScaled (29679659167/16446382080:ℚ) (36218211766554,36432660687117)⟩,⟨powerIntervalFromScaled (31356236648890743/20000000000000000:ℚ) (19251707377182,19269849062986), powerIntervalFromScaled (820274467605420263/500000000000000000:ℚ) (20566375879284,20587711960114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849)⟩,⟨powerIntervalFromScaled (36434934353232743/20000000000000000:ℚ) (23956991897061,23987108634100), powerIntervalFromScaled (949235582792020263/500000000000000000:ℚ) (25440703820916,25474886908312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (38506667153030,38745554056465), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38874375687557,39117249089466)⟩,⟨powerIntervalFromScaled (1813083530886156541/1000000000000000000:ℚ) (23791225555402,23820896065270), powerIntervalFromScaled (473027565002930017/250000000000000000:ℚ) (25316636305627,25350474481870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29679659167/16446382080:ℚ) (36218211766554,36432660687117), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36554280761944,36772277489491)⟩,⟨powerIntervalFromScaled (1584237992238556541/1000000000000000000:ℚ) (19546212989219,19565059322691), powerIntervalFromScaled (414403275003555017/250000000000000000:ℚ) (20878716436812,20900829554896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744)⟩,⟨powerIntervalFromScaled (1839430944271756541/1000000000000000000:ℚ) (24296489489876,24327525271669), powerIntervalFromScaled (479204654659880017/250000000000000000:ℚ) (25799628238074,25834814043355)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38874375687557,39117249089466), powerIntervalFromScaled (48113100089/25697472000:ℚ) (39243976569944,39490873238820)⟩,⟨powerIntervalFromScaled (1832667649993422763/1000000000000000000:ℚ) (24166472555094,24197155558152), powerIntervalFromScaled (1912399398259753797/1000000000000000000:ℚ) (25713032622915,25747975845399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36554280761944,36772277489491), powerIntervalFromScaled (748292153537/411159552000:ℚ) (36892030545006,37113607253795)⟩,⟨powerIntervalFromScaled (1600658157432122763/1000000000000000000:ℚ) (19842008013364,19861568517951), powerIntervalFromScaled (1674672799757253797/1000000000000000000:ℚ) (21192446368876,21215346761603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482)⟩,⟨powerIntervalFromScaled (1857110123156522763/1000000000000000000:ℚ) (24637383206511,24669348694891), powerIntervalFromScaled (1935162621925953797/1000000000000000000:ℚ) (26160056927328,26196256898843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (39243976569944,39490873238820), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39615471279303,39866428096182)⟩,⟨powerIntervalFromScaled (1852266789682498077/1000000000000000000:ℚ) (24543844993416,24575554697491), powerIntervalFromScaled (241588194585219447/125000000000000000:ℚ) (26111688882509,26147752338903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748292153537/411159552000:ℚ) (36892030545006,37113607253795), powerIntervalFromScaled (22101249727/12092928000:ℚ) (37231462392630,37456651353685)⟩,⟨powerIntervalFromScaled (1617072187188698077/1000000000000000000:ℚ) (20139080565707,20159364723476), powerIntervalFromScaled (211465985304006947/125000000000000000:ℚ) (21507553547514,21531251410608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614)⟩,⟨powerIntervalFromScaled (1874784110245998077/1000000000000000000:ℚ) (24979661236366,25012567049458), powerIntervalFromScaled (244187877503119447/125000000000000000:ℚ) (26521977817803,26559203359960)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39615471279303,39866428096182), powerIntervalFromScaled (48529880963/25697472000:ℚ) (39988861289502,40243915247632)⟩,⟨powerIntervalFromScaled (1871880830774589053/1000000000000000000:ℚ) (24923334177848,24956084778832), powerIntervalFromScaled (976514303262808497/500000000000000000:ℚ) (26512596338053,26549795205693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (37231462392630,37456651353685), powerIntervalFromScaled (251530942633/137053184000:ℚ) (37572577577303,37801411158140)⟩,⟨powerIntervalFromScaled (1633479942107289053/1000000000000000000:ℚ) (20437418881289,20458436132933), powerIntervalFromScaled (854389098788208497/500000000000000000:ℚ) (21824025962106,21848531449608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270)⟩,⟨powerIntervalFromScaled (1892452762930289053/1000000000000000000:ℚ) (25323311875628,25357168587862), powerIntervalFromScaled (985919829544708497/500000000000000000:ℚ) (26885378944312,26923641417569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (39988861289502,40243915247632), powerIntervalFromScaled (243691357/128487360:ℚ) (40364148069205,40623336273721)⟩,⟨powerIntervalFromScaled (189150965541602663/100000000000000000:ℚ) (25304931524307,25338737206123), powerIntervalFromScaled (98668421023440433/50000000000000000:ℚ) (26915746350050,26954095795888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (251530942633/137053184000:ℚ) (37572577577303,37801411158140), powerIntervalFromScaled (18943579127/10278988800:ℚ) (37915377367145,38147888031501)⟩,⟨powerIntervalFromScaled (164988128419612663/100000000000000000:ℚ) (20737011311310,20758771056162), powerIntervalFromScaled (86291179812340433/50000000000000000:ℚ) (22141851716685,22167174940945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190)⟩,⟨powerIntervalFromScaled (191011594003292663/100000000000000000:ℚ) (25668323524991,25703141667111), powerIntervalFromScaled (99508619340785433/50000000000000000:ℚ) (27250248445139,27289559165993)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (40364148069205,40623336273721), powerIntervalFromScaled (48946661837/25697472000:ℚ) (40741333081914,41004692749511)⟩,⟨powerIntervalFromScaled (477788286763574851/250000000000000000:ℚ) (25688628554487,25723503489046), powerIntervalFromScaled (996862436296248209/500000000000000000:ℚ) (27321130383277,27360645563819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (37915377367145,38147888031501), powerIntervalFromScaled (760893502261/411159552000:ℚ) (38259863025945,38496083333498)⟩,⟨powerIntervalFromScaled (416569019212074851/250000000000000000:ℚ) (21037846320466,21060357916501), powerIntervalFromScaled (871431965495598209/500000000000000000:ℚ) (22461019027323,22487170058985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759)⟩,⟨powerIntervalFromScaled (481943375446499851/250000000000000000:ℚ) (26014684687462,26050474746538), powerIntervalFromScaled (1004250526208648209/500000000000000000:ℚ) (27616574559905,27656944800881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (40741333081914,41004692749511), powerIntervalFromScaled (24577526137/12848736000:ℚ) (41120417786011,41387986244616)⟩,⟨powerIntervalFromScaled (965405595207256227/500000000000000000:ℚ) (26074416893279,26110375240451), powerIntervalFromScaled (251762229794441503/125000000000000000:ℚ) (27728740004256,27769436065517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (760893502261/411159552000:ℚ) (38259863025945,38496083333498), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38606035813188,38845998419295)⟩,⟨powerIntervalFromScaled (841332092408806227/500000000000000000:ℚ) (21339912484360,21363185248212), powerIntervalFromScaled (219987381977929003/125000000000000000:ℚ) (22781516219622,22808505087618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035)⟩,⟨powerIntervalFromScaled (972712654902906227/500000000000000000:ℚ) (26362383966239,26399156385680), powerIntervalFromScaled (253353188324679003/125000000000000000:ℚ) (27984345627467,28025786617112)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (41120417786011,41387986244616), powerIntervalFromScaled (49363442711/25697472000:ℚ) (41501403634791,41773218323250)⟩,⟨powerIntervalFromScaled (1950483671477086627/1000000000000000000:ℚ) (26462288266303,26499344173878), powerIntervalFromScaled (2034487194570948127/1000000000000000000:ℚ) (28138566878866,28180458956310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38606035813188,38845998419295), powerIntervalFromScaled (767194176623/411159552000:ℚ) (38953896984090,39197634639516)⟩,⟨powerIntervalFromScaled (1699045474194786627/1000000000000000000:ℚ) (21643198487005,21667241693977), powerIntervalFromScaled (1776928826197548127/1000000000000000000:ℚ) (23103331726276,23131168417820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783)⟩,⟨powerIntervalFromScaled (1963071227069186627/1000000000000000000:ℚ) (26711410062655,26749175242225), powerIntervalFromScaled (2045145601524248127/1000000000000000000:ℚ) (28353550083917,28396073006793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (41501403634791,41773218323250), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41884292076510,42160390544263)⟩,⟨powerIntervalFromScaled (492542619363554879/250000000000000000:ℚ) (26852234497482,26890402101142), powerIntervalFromScaled (2054892819380463867/1000000000000000000:ℚ) (28550602769970,28593705988464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (38953896984090,39197634639516), powerIntervalFromScaled (192586128451/102789888000:ℚ) (39303447789633,39550993340281)⟩,⟨powerIntervalFromScaled (428854953096029879/250000000000000000:ℚ) (21947693118408,21972516002484), powerIntervalFromScaled (1793953098982263867/1000000000000000000:ℚ) (23426454084712,23455148545291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506)⟩,⟨powerIntervalFromScaled (495177779472354879/250000000000000000:ℚ) (27061751774168,27100520070000), powerIntervalFromScaled (2063461190804763867/1000000000000000000:ℚ) (28724176460614,28767792457292)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41884292076510,42160390544263), powerIntervalFromScaled (9956044717/5139494400:ℚ) (42269084554417,42549504461184)⟩,⟨powerIntervalFromScaled (1989871496769763511/1000000000000000000:ℚ) (27244247506759,27283540930043), powerIntervalFromScaled (2075314592232171391/1000000000000000000:ℚ) (28964839535179,29009169008943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (39303447789633,39550993340281), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39654689476591,39906075863242)⟩,⟨powerIntervalFromScaled (1731787068082063511/1000000000000000000:ℚ) (22253385272253,22278997026118), powerIntervalFromScaled (1810971732437971391/1000000000000000000:ℚ) (23750871934835,23780434068210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474)⟩,⟨powerIntervalFromScaled (1998344847894463511/1000000000000000000:ℚ) (27413397992448,27453179717060), powerIntervalFromScaled (2081772129461171391/1000000000000000000:ℚ) (29096213382301,29140933549359)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (42269084554417,42549504461184), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42655782506794,42940561622260)⟩,⟨powerIntervalFromScaled (1004793309518300849/500000000000000000:ℚ) (27638319307828,27678752662101), powerIntervalFromScaled (2095752393856469141/1000000000000000000:ℚ) (29381269124645,29426839957203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39654689476591,39906075863242), powerIntervalFromScaled (388322594083/205579776000:ℚ) (40007623287565,40262883545613)⟩,⟨powerIntervalFromScaled (874073555627000849/500000000000000000:ℚ) (22560263943632,22586673718682), powerIntervalFromScaled (1827984586191769141/1000000000000000000:ℚ) (24076574016811,24107013685007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755)⟩,⟨powerIntervalFromScaled (1007986142002000849/500000000000000000:ℚ) (27766337701484,27807143123797), powerIntervalFromScaled (2100078273905969141/1000000000000000000:ℚ) (29469649565251,29515484955272)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42655782506794,42940561622260), powerIntervalFromScaled (50197004459/25697472000:ℚ) (43044387366996,43333563570499)⟩,⟨powerIntervalFromScaled (405863147007257951/200000000000000000:ℚ) (28034442005973,28076029390398), powerIntervalFromScaled (2116206106244988829/1000000000000000000:ℚ) (29799883578970,29846710863106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (40007623287565,40262883545613), powerIntervalFromScaled (779795525347/411159552000:ℚ) (40362250461012,40621417720204)⟩,⟨powerIntervalFromScaled (352899962622677951/200000000000000000:ℚ) (22868318226868,22895535133231), powerIntervalFromScaled (1844991521215488829/1000000000000000000:ℚ) (24403549168953,24434876192266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247)⟩,⟨powerIntervalFromScaled (406718658881597951/200000000000000000:ℚ) (28120559975773,28162399321133), powerIntervalFromScaled (2118379481919788829/1000000000000000000:ℚ) (29844473815509,29891435437079)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (43044387366996,43333563570499), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1024529368349687231/500000000000000000:ℚ) (28432607795986,28475363297497), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (40362250461012,40621417720204), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (890422523050487231/500000000000000000:ℚ) (23177537313409,23205570419965), powerIntervalFromScaled (1861992399802407491/1000000000000000000:ℚ) (24731786325655,24764010482645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1025603874272837231/500000000000000000:ℚ) (28476053978560,28518937428751), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T4Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T4Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (739617643/2141456000:ℚ) (974704237354,985121671239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (974704237354,985121671239), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1832854418566,1847109675806)⟩,⟨powerIntervalFromScaled (170332290450960057/500000000000000000:ℚ) (2078729956735,2083423981253), powerIntervalFromScaled (627347685074597333/1000000000000000000:ℚ) (5065498589450,5070448035472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1370714200667,1383208960929)⟩,⟨powerIntervalFromScaled (193527326194810057/500000000000000000:ℚ) (2504246140690,2509229946008), powerIntervalFromScaled (659280804670297333/1000000000000000000:ℚ) (5445969642936,5450723973181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (460254057984,466769703844), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235)⟩,⟨powerIntervalFromScaled (206200371179510057/500000000000000000:ℚ) (2747011421704,2752112696559), powerIntervalFromScaled (678792703011597333/1000000000000000000:ℚ) (5682669235931,5687282750470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1832854418566,1847109675806), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2373367516783,2389005825245)⟩,⟨powerIntervalFromScaled (242009778503458537/500000000000000000:ℚ) (3469801349587,3475079105443), powerIntervalFromScaled (62454593539673311/100000000000000000:ℚ) (5032532425573,5037496889266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1370714200667,1383208960929), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1836902440929,1851170533831)⟩,⟨powerIntervalFromScaled (268901543074158537/500000000000000000:ℚ) (4046280554856,4051540888180), powerIntervalFromScaled (67075995718663311/100000000000000000:ℚ) (5584840381312,5589513845391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1118503850797,1129748061235), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405)⟩,⟨powerIntervalFromScaled (282411209895458537/500000000000000000:ℚ) (4346203515421,4351406959270), powerIntervalFromScaled (69598099217363311/100000000000000000:ℚ) (5893785711925,5898261672370)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2373367516783,2389005825245), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2672257247088,2688408487128)⟩,⟨powerIntervalFromScaled (537144872179695661/1000000000000000000:ℚ) (4039058704782,4044320023587), powerIntervalFromScaled (608128941805333969/1000000000000000000:ℚ) (4840732887208,4845778511294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1836902440929,1851170533831), powerIntervalFromScaled (25190762251/51394944000:ℚ) (2097987020494,2113000442107)⟩,⟨powerIntervalFromScaled (594685676681795661/1000000000000000000:ℚ) (4685431839895,4690535206493), powerIntervalFromScaled (661775449390733969/1000000000000000000:ℚ) (5476055376372,5480792614141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1567656663875,1580977197405), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1823351556506,1837576520544)⟩,⟨powerIntervalFromScaled (622228068838095661/1000000000000000000:ℚ) (5005310980928,5010287611751), powerIntervalFromScaled (688700027096133969/1000000000000000000:ℚ) (5804061169264,5808596939186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2672257247088,2688408487128), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (542971651286604321/1000000000000000000:ℚ) (4103130219969,4108382152105), powerIntervalFromScaled (613329398823602759/1000000000000000000:ℚ) (4901235935213,4906257114970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25190762251/51394944000:ℚ) (2097987020494,2113000442107), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (604307592992104321/1000000000000000000:ℚ) (4796425547946,4801488385268), powerIntervalFromScaled (670756421483002759/1000000000000000000:ℚ) (5584797438588,5589470928446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1823351556506,1837576520544), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511)⟩,⟨powerIntervalFromScaled (632156553222304321/1000000000000000000:ℚ) (5122238574162,5127161452425), powerIntervalFromScaled (698219967881802759/1000000000000000000:ℚ) (5921463865158,5925920978651)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3328295152644,3345056579306)⟩,⟨powerIntervalFromScaled (68041313324686771/125000000000000000:ℚ) (4118117785224,4123367313503), powerIntervalFromScaled (153519628239764257/250000000000000000:ℚ) (4909970717054,4914988278932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2677225231200,2693383654882)⟩,⟨powerIntervalFromScaled (76187224879986771/125000000000000000:ℚ) (4856635492953,4861674796701), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2100164517725,2115183502511), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818)⟩,⟨powerIntervalFromScaled (79678973668286771/125000000000000000:ℚ) (5184709345292,5189601929461), powerIntervalFromScaled (175778093895214257/250000000000000000:ℚ) (5982085354713,5986500541692)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3328295152644,3345056579306), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3504578221262,3521397459230)⟩,⟨powerIntervalFromScaled (279678603836699461/500000000000000000:ℚ) (4284995372424,4290212908766), powerIntervalFromScaled (595652289169519179/1000000000000000000:ℚ) (4696545241335,4701644718450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2677225231200,2693383654882), powerIntervalFromScaled (19265864309/34263296000:ℚ) (2834072763334,2850436711366)⟩,⟨powerIntervalFromScaled (313226641229899461/500000000000000000:ℚ) (5054967446339,5059921723370), powerIntervalFromScaled (660759281313919179/1000000000000000000:ℚ) (5463793968684,5468538201184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2398356246020,2414043751818), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2555547051632,2571517205608)⟩,⟨powerIntervalFromScaled (327172616517799461/500000000000000000:ℚ) (5386599852369,5391387211086), powerIntervalFromScaled (688646179831919179/1000000000000000000:ℚ) (5803399214424,5807935418239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3504578221262,3521397459230), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3685815657514,3702652111897)⟩,⟨powerIntervalFromScaled (556633428762899567/1000000000000000000:ℚ) (4254592273246,4259816344096), powerIntervalFromScaled (296379830134165701/500000000000000000:ℚ) (4663312618117,4668423613343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19265864309/34263296000:ℚ) (2834072763334,2850436711366), powerIntervalFromScaled (14820201653/25697472000:ℚ) (2995784214626,3012318513494)⟩,⟨powerIntervalFromScaled (625666788603199567/1000000000000000000:ℚ) (5045712571867,5050671068443), powerIntervalFromScaled (329905103030565701/500000000000000000:ℚ) (5452349933481,5457100658803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2555547051632,2571517205608), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382)⟩,⟨powerIntervalFromScaled (653459581814399567/1000000000000000000:ℚ) (5375968065779,5380761240303), powerIntervalFromScaled (343831388615665701/500000000000000000:ℚ) (5791314233225,5795858339365)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3685815657514,3702652111897), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4063240123321,4079983988503)⟩,⟨powerIntervalFromScaled (106737553591867449/200000000000000000:ℚ) (4001194440818,4006460622329), powerIntervalFromScaled (37641994166698651/62500000000000000:ℚ) (4772874769704,4777946517634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (2995784214626,3012318513494), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3333892303159,3350656209332)⟩,⟨powerIntervalFromScaled (121324109175287449/200000000000000000:ℚ) (4823228207264,4828280701709), powerIntervalFromScaled (41954690684748651/62500000000000000:ℚ) (5591097538061,5595767240914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2718174544130,2734390581382), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246)⟩,⟨powerIntervalFromScaled (126808307417007449/200000000000000000:ℚ) (5144533712764,5149445904195), powerIntervalFromScaled (43689751125348651/62500000000000000:ℚ) (5931561988209,5936012179297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4063240123321,4079983988503), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4460737655958,4477211030686)⟩,⟨powerIntervalFromScaled (130428306218921751/250000000000000000:ℚ) (3870913141446,3876192093137), powerIntervalFromScaled (18429596975400529/31250000000000000:ℚ) (4628781169415,4633903772736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3333892303159,3350656209332), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3691731764920,3708568084262)⟩,⟨powerIntervalFromScaled (149644379879521751/250000000000000000:ℚ) (4730227783365,4735315242014), powerIntervalFromScaled (20708808913406779/31250000000000000:ℚ) (5487000010641,5491730971571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3059855663632,3076446297246), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249)⟩,⟨powerIntervalFromScaled (156347999754846751/250000000000000000:ℚ) (5042480309958,5047440274472), powerIntervalFromScaled (10782586705964327/15625000000000000:ℚ) (5821101822288,5825626385260)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4460737655958,4477211030686), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4878471495575,4894486484166)⟩,⟨powerIntervalFromScaled (101065031763478207/200000000000000000:ℚ) (3694828454112,3700114618327), powerIntervalFromScaled (572833177872457037/1000000000000000000:ℚ) (4436412382601,4441592805924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3691731764920,3708568084262), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4069477958098,4086218905769)⟩,⟨powerIntervalFromScaled (117230383331418207/200000000000000000:ℚ) (4587677124171,4592813062740), powerIntervalFromScaled (649733766976257037/1000000000000000000:ℚ) (5331314006060,5336131277061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3423625443563,3440423289249), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3809700283682,3826524962779)⟩,⟨powerIntervalFromScaled (122424262191218207/200000000000000000:ℚ) (4887159760125,4892186723091), powerIntervalFromScaled (676544399111957037/1000000000000000000:ℚ) (5655233879602,5659864452191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4878471495575,4894486484166), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5316599452766,5331958435650)⟩,⟨powerIntervalFromScaled (484543245914433409/1000000000000000000:ℚ) (3475278989020,3480557193068), powerIntervalFromScaled (551552899249016351/1000000000000000000:ℚ) (4198065179836,4203300569241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4069477958098,4086218905769), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4467299890443,4483767402103)⟩,⟨powerIntervalFromScaled (569362349269133409/1000000000000000000:ℚ) (4397255967703,4402446710013), powerIntervalFromScaled (632452252996716351/1000000000000000000:ℚ) (5125734026337,5130655238300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3809700283682,3826524962779), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445)⟩,⟨powerIntervalFromScaled (594244435334933409/1000000000000000000:ℚ) (4680361523618,4685466652168), powerIntervalFromScaled (658430020438316351/1000000000000000000:ℚ) (5435721002605,5440481100966)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5316599452766,5331958435650), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325)⟩,⟨powerIntervalFromScaled (205780525553220491/500000000000000000:ℚ) (2738856339444,2743954184434), powerIntervalFromScaled (541870093061485881/1000000000000000000:ℚ) (4090993145254,4096246966474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4467299890443,4483767402103), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (252225308686570491/500000000000000000:ℚ) (3685504461862,3690790677018), powerIntervalFromScaled (626800049293785881/1000000000000000000:ℚ) (5059049634154,5064002042275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4218287983354,4234946541445), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063)⟩,⟨powerIntervalFromScaled (263208879316320491/500000000000000000:ℚ) (3921935982211,3927210671132), powerIntervalFromScaled (651701240002685881/1000000000000000000:ℚ) (5354879665467,5359684286438)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251112795010462769/500000000000000000:ℚ) (3661815592277,3667101784311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (297654092624762769/500000000000000000:ℚ) (4692588037799,4697688904194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5103794436198,5119493492063), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (308655278190212769/500000000000000000:ℚ) (4947712834923,4952714508422)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16805508080725,16845574584569)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5568674584569/10000000000000:ℚ) (4257201862335,4262425384514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (987153071411/2500000000000:ℚ) (2578263421106,2583286481004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (434529073097/1000000000000:ℚ) (2964643216095,2969823489011)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16805508080725,16845574584569), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20318351341022,20384534491689)⟩,⟨powerIntervalFromScaled (83988923061298207/200000000000000000:ℚ) (2820618293696,2825748964890), powerIntervalFromScaled (856603487506985881/1000000000000000000:ℚ) (7978934531304,7981521730914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18530981832868,18583491877227)⟩,⟨powerIntervalFromScaled (51805036956358207/200000000000000000:ℚ) (1393903839309,1397853387773), powerIntervalFromScaled (676499226060785881/1000000000000000000:ℚ) (5654683074863,5659313987964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15590400411937,15622190730970), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983)⟩,⟨powerIntervalFromScaled (59686769685538207/200000000000000000:ℚ) (1713770658219,1718116789565), powerIntervalFromScaled (742977988136385881/1000000000000000000:ℚ) (6483217655446,6487253286870)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20318351341022,20384534491689), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22210717550010,22292168954043)⟩,⟨powerIntervalFromScaled (143628260182367449/200000000000000000:ℚ) (6169516705039,6173796725034), powerIntervalFromScaled (30309625342163029/31250000000000000:ℚ) (9564089709658,9564701814283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18530981832868,18583491877227), powerIntervalFromScaled (11861731081/8565824000:ℚ) (20333215381207,20399515379543)⟩,⟨powerIntervalFromScaled (107880870019287449/200000000000000000:ℚ) (4063866372715,4069124228979), powerIntervalFromScaled (24395082921850529/31250000000000000:ℚ) (6968165533721,6971780859175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19190810767561,19248279497983), powerIntervalFromScaled (72457755163/51394944000:ℚ) (21143581854294,21216327281345)⟩,⟨powerIntervalFromScaled (121077448713147449/200000000000000000:ℚ) (4808930768887,4813988807249), powerIntervalFromScaled (26947620114981779/31250000000000000:ℚ) (8056778081791,8059278166608)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22210717550010,22292168954043), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241)⟩,⟨powerIntervalFromScaled (105565989941136771/125000000000000000:ℚ) (7815391068089,7818157728157), powerIntervalFromScaled (558562455709315701/500000000000000000:ℚ) (11750761177373,11753487593947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11861731081/8565824000:ℚ) (20333215381207,20399515379543), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (82097212831099271/125000000000000000:ℚ) (5415834354582,5420605566344), powerIntervalFromScaled (459313537633165701/500000000000000000:ℚ) (8835489939028,8837060839210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (21143581854294,21216327281345), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273)⟩,⟨powerIntervalFromScaled (92226793744686771/125000000000000000:ℚ) (6417595969092,6421684560475), powerIntervalFromScaled (508363442410915701/500000000000000000:ℚ) (10244574987198,10244930953444)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26270694292077,26387347235941)⟩,⟨powerIntervalFromScaled (970067273461095661/1000000000000000000:ℚ) (9566380649249,9566989610296), powerIntervalFromScaled (1263909847126502759/1000000000000000000:ℚ) (14065714694612,14072616665211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24210952664206,24309353047739)⟩,⟨powerIntervalFromScaled (773237269479695661/1000000000000000000:ℚ) (6871951854823,6875654530305), powerIntervalFromScaled (1056110428306302759/1000000000000000000:ℚ) (10827682426061,10828920637242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206)⟩,⟨powerIntervalFromScaled (870522392105495661/1000000000000000000:ℚ) (8168758731939,8171131609637), powerIntervalFromScaled (1171857977153002759/1000000000000000000:ℚ) (12598671250810,12602857002382)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26270694292077,26387347235941), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27343498736742,27469958400656)⟩,⟨powerIntervalFromScaled (1137431891424656299/1000000000000000000:ℚ) (12063188483978,12066442688707), powerIntervalFromScaled (129944721731893311/100000000000000000:ℚ) (14645467165338,14653504681492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24210952664206,24309353047739), powerIntervalFromScaled (78586454911/51394944000:ℚ) (25237801227638,25345203847948)⟩,⟨powerIntervalFromScaled (931457728637556299/1000000000000000000:ℚ) (9016081042214,9017422061996), powerIntervalFromScaled (108697176204813311/100000000000000000:ℚ) (11291620694998,11293593285322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25358356190987,25466828536206), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26477042479922,26595566192361)⟩,⟨powerIntervalFromScaled (1046198081315656299/1000000000000000000:ℚ) (10679970342960,10680980688787), powerIntervalFromScaled (121200799648943311/100000000000000000:ℚ) (13232315391870,13237645713142)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27343498736742,27469958400656), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28439582695272,28576263125668)⟩,⟨powerIntervalFromScaled (600945006602808537/500000000000000000:ℚ) (13071717038756,13076753046303), powerIntervalFromScaled (136987068672745211/100000000000000000:ℚ) (15815769837536,15826199065972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (25237801227638,25345203847948), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26287775772121,26404583293992)⟩,⟨powerIntervalFromScaled (495660131147608537/500000000000000000:ℚ) (9873639764616,9873820057620), powerIntervalFromScaled (115270270355985211/100000000000000000:ℚ) (12299819342669,12303481065368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26477042479922,26595566192361), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474)⟩,⟨powerIntervalFromScaled (557622193761808537/500000000000000000:ℚ) (11721959174279,11724637532772), powerIntervalFromScaled (128733951730805211/100000000000000000:ℚ) (14447119826040,14454765056040)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28439582695272,28576263125668), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28996378183489,29138326027211)⟩,⟨powerIntervalFromScaled (1289112581693861121/1000000000000000000:ℚ) (14476112999837,14483815328206), powerIntervalFromScaled (1383270711531097333/1000000000000000000:ℚ) (16041625022536,16052530486546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26287775772121,26404583293992), powerIntervalFromScaled (161622550877/102789888000:ℚ) (26821459698507,26943122477121)⟩,⟨powerIntervalFromScaled (1073931889378761121/1000000000000000000:ℚ) (11094848287191,11096505982014), powerIntervalFromScaled (1163750356522097333/1000000000000000000:ℚ) (12471905381968,12475867591609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27621914552006,27750951431474), powerIntervalFromScaled (22052360267/13705318400:ℚ) (28204198966761,28338667736357)⟩,⟨powerIntervalFromScaled (1207345767367261121/1000000000000000000:ℚ) (13158237487113,13163431701703), powerIntervalFromScaled (1303304882445697333/1000000000000000000:ℚ) (14708840969836,14717004643446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28996378183489,29138326027211), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29559021840735,29706342716077)⟩,⟨powerIntervalFromScaled (1321752640301059881/1000000000000000000:ℚ) (15013083723233,15021858497655), powerIntervalFromScaled (708843263050687959/500000000000000000:ℚ) (16626273501774,16638432877243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161622550877/102789888000:ℚ) (26821459698507,26943122477121), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27360954265230,27487575125737)⟩,⟨powerIntervalFromScaled (1104260791802859881/1000000000000000000:ℚ) (11554178519288,11556578958960), powerIntervalFromScaled (597904883533687959/500000000000000000:ℚ) (12975504144551,12980365190968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/13705318400:ℚ) (28204198966761,28338667736357), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716)⟩,⟨powerIntervalFromScaled (1242534718628259881/1000000000000000000:ℚ) (13720558486241,13726800671154), powerIntervalFromScaled (670180264982637959/500000000000000000:ℚ) (15321937951973,15331342176353)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29559021840735,29706342716077), powerIntervalFromScaled (170474092199/102789888000:ℚ) (30127522954431,30280323173138)⟩,⟨powerIntervalFromScaled (1354321011275873317/1000000000000000000:ℚ) (15554944755356,15564829798365), powerIntervalFromScaled (1452039433877760869/1000000000000000000:ℚ) (17216352875993,17229807854871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27360954265230,27487575125737), powerIntervalFromScaled (54862992749/34263296000:ℚ) (27906269034872,28037951512762)⟩,⟨powerIntervalFromScaled (1134514253725373317/1000000000000000000:ℚ) (12018142081882,12021319462752), powerIntervalFromScaled (1227802267840160869/1000000000000000000:ℚ) (13484236003565,13490033640767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28793064098112,28933082754716), powerIntervalFromScaled (337086078367/205579776000:ℚ) (29388521183629,29534208561692)⟩,⟨powerIntervalFromScaled (1277725237013573317/1000000000000000000:ℚ) (14290224730435,14297562434120), powerIntervalFromScaled (1377427972733160869/1000000000000000000:ℚ) (15943023213545,15953720199551)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (30127522954431,30280323173138), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30701890745388,30860277308563)⟩,⟨powerIntervalFromScaled (1386815836634074001/1000000000000000000:ℚ) (16101545220281,16112577803095), powerIntervalFromScaled (743163700082673523/500000000000000000:ℚ) (17811708236641,17826499945133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54862992749/34263296000:ℚ) (27906269034872,28037951512762), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28457413498969,28594261835729)⟩,⟨powerIntervalFromScaled (1164690444678174001/1000000000000000000:ℚ) (12486583426742,12490571425339), powerIntervalFromScaled (629862926440973523/500000000000000000:ℚ) (13997941993228,14004713440137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (29388521183629,29534208561692), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501)⟩,⟨powerIntervalFromScaled (1312915659553874001/1000000000000000000:ℚ) (14867099487652,14875579918834), powerIntervalFromScaled (707252691679573523/500000000000000000:ℚ) (16571958250276,16583999869733)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30701890745388,30860277308563), powerIntervalFromScaled (57813506523/34263296000:ℚ) (31282134368866,31446214962918)⟩,⟨powerIntervalFromScaled (1419235304384084909/1000000000000000000:ℚ) (16652737704500,16664954547325), powerIntervalFromScaled (380137110280130251/250000000000000000:ℚ) (18412188056691,18428357054922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28457413498969,28594261835729), powerIntervalFromScaled (167555405617/102789888000:ℚ) (29014397079179,29156516218000)⟩,⟨powerIntervalFromScaled (1194787579742184909/1000000000000000000:ℚ) (12959351098724,12964182871717), powerIntervalFromScaled (322894641657180251/250000000000000000:ℚ) (14516467100455,14524249040321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29990581374280,30142057140501), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30599255735899,30756640383982)⟩,⟨powerIntervalFromScaled (1348104367273284909/1000000000000000000:ℚ) (15451049990285,15460720016556), powerIntervalFromScaled (362897745806730251/250000000000000000:ℚ) (17208608376675,17222046160420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (31282134368866,31446214962918), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31868262915598,32038145908255)⟩,⟨powerIntervalFromScaled (362894411618704767/250000000000000000:ℚ) (17208378074932,17221815347414), powerIntervalFromScaled (388675155361961213/250000000000000000:ℚ) (19017644017710,19035230299570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (29014397079179,29156516218000), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29577229128405,29724724709964)⟩,⟨powerIntervalFromScaled (306200979376529767/250000000000000000:ℚ) (13436297492174,13442005676549), powerIntervalFromScaled (330839625404686213/250000000000000000:ℚ) (15039660037382,15048488617417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30599255735899,30756640383982), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109)⟩,⟨powerIntervalFromScaled (345822445794529767/250000000000000000:ℚ) (16041947186763,16052853333372), powerIntervalFromScaled (372170760058311213/250000000000000000:ℚ) (17852842494155,17867727630295)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31868262915598,32038145908255), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32460285412785,32636079849169)⟩,⟨powerIntervalFromScaled (741920568436486927/500000000000000000:ℚ) (17768325311405,17783018633232), powerIntervalFromScaled (1588782052246542107/1000000000000000000:ℚ) (19627930850383,19646973843525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29577229128405,29724724709964), powerIntervalFromScaled (170521832987/102789888000:ℚ) (30145918931905,30298897290202)⟩,⟨powerIntervalFromScaled (627368879076836927/500000000000000000:ℚ) (13917278628980,13923895342399), powerIntervalFromScaled (1355063796349842107/1000000000000000000:ℚ) (15567373033549,15577283864754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31214555250616,31377970096109), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458)⟩,⟨powerIntervalFromScaled (709235185187386927/500000000000000000:ℚ) (16639665515331,16651853964148), powerIntervalFromScaled (1525779866675442107/1000000000000000000:ℚ) (18504532879287,18520916211634)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32460285412785,32636079849169), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32758509696672,32937300957461)⟩,⟨powerIntervalFromScaled (382404409939962467/250000000000000000:ℚ) (18572369049785,18588910254561), powerIntervalFromScaled (1592518342358206491/1000000000000000000:ℚ) (19695202235289,19714407489776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (30145918931905,30298897290202), powerIntervalFromScaled (114175626553/68526592000:ℚ) (30432463374919,30588223212376)⟩,⟨powerIntervalFromScaled (324545247917962467/250000000000000000:ℚ) (14624684290926,14632680520820), powerIntervalFromScaled (1357610567849706491/1000000000000000000:ℚ) (15610009223742,15620008631976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31836490818251,32006057993458), powerIntervalFromScaled (702525191363/411159552000:ℚ) (32149950505933,32322639899478)⟩,⟨powerIntervalFromScaled (366809545076612467/250000000000000000:ℚ) (17479471597948,17493513748382), powerIntervalFromScaled (1531052236559906491/1000000000000000000:ℚ) (18597746840781,18614347198145)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32758509696672,32937300957461), powerIntervalFromScaled (3706045013/2141456000:ℚ) (33058210825084,33240026423825)⟩,⟨powerIntervalFromScaled (772923259074860057/500000000000000000:ℚ) (18860087833217,18877302588540), powerIntervalFromScaled (1609344417954328603/1000000000000000000:ℚ) (19999045618767,20018987865985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114175626553/68526592000:ℚ) (30432463374919,30588223212376), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30720475708366,30879043866623)⟩,⟨powerIntervalFromScaled (656620942987210057/500000000000000000:ℚ) (14872480695339,14880971939933), powerIntervalFromScaled (1373246162234128603/1000000000000000000:ℚ) (15872568281626,15883116839740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (702525191363/411159552000:ℚ) (32149950505933,32322639899478), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643)⟩,⟨powerIntervalFromScaled (742495299537910057/500000000000000000:ℚ) (17788378209449,17803116989612), powerIntervalFromScaled (1549433346236128603/1000000000000000000:ℚ) (18923864876068,18941229793668)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (33058210825084,33240026423825), powerIntervalFromScaled (357263534933/205579776000:ℚ) (33359389908985,33544257442819)⟩,⟨powerIntervalFromScaled (1562054961240889831/1000000000000000000:ℚ) (19148824307145,19166721355705), powerIntervalFromScaled (1626151553443401391/1000000000000000000:ℚ) (20303998594105,20324687216338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30720475708366,30879043866623), powerIntervalFromScaled (345493307029/205579776000:ℚ) (31009957074353,31171360480573)⟩,⟨powerIntervalFromScaled (1328281449569089831/1000000000000000000:ℚ) (15121224461145,15130218596089), powerIntervalFromScaled (1388861857218801391/1000000000000000000:ℚ) (16136159201404,16147265363188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32465073257667,32640915706643), powerIntervalFromScaled (9451011543/5482127360:ℚ) (32781860413379,32960886855580)⟩,⟨powerIntervalFromScaled (1502741204499189831/1000000000000000000:ℚ) (18098943880837,18114390826036), powerIntervalFromScaled (1567814494719501391/1000000000000000000:ℚ) (19251754995599,19269896794815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (33359389908985,33544257442819), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33662048055549,33849995204972)⟩,⟨powerIntervalFromScaled (1578242766238375209/1000000000000000000:ℚ) (19438561837106,19457149852666), powerIntervalFromScaled (41073488257960487/25000000000000000:ℚ) (20610044110230,20631488419558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345493307029/205579776000:ℚ) (31009957074353,31171360480573), powerIntervalFromScaled (57829420119/34263296000:ℚ) (31300908610955,31465174277573)⟩,⟨powerIntervalFromScaled (1343299482775175209/1000000000000000000:ℚ) (15370898753611,15380403589375), powerIntervalFromScaled (35111435939462987/25000000000000000:ℚ) (16400764756924,16412436909695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/5482127360:ℚ) (32781860413379,32960886855580), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711)⟩,⟨powerIntervalFromScaled (1520489816677775209/1000000000000000000:ℚ) (18411154042225,18427320644262), powerIntervalFromScaled (39654887199807987/25000000000000000:ℚ) (19581402406106,19600333365086)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33662048055549,33849995204972), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33966186368187,34157240896818)⟩,⟨powerIntervalFromScaled (24912652072044081/15625000000000000:ℚ) (19729283950049,19748571537511), powerIntervalFromScaled (165970813250958169/100000000000000000:ℚ) (20917165275776,20939374514109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (31300908610955,31465174277573), powerIntervalFromScaled (348459734399/205579776000:ℚ) (31593331452250,31760486476725)⟩,⟨powerIntervalFromScaled (5305842922466489/3906250000000000:ℚ) (15621486921328,15631510203258), powerIntervalFromScaled (142003269050028169/100000000000000000:ℚ) (16666367902763,16678614367392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33100313308098,33282554781711), powerIntervalFromScaled (715126540087/411159552000:ℚ) (33420433271997,33605920915302)⟩,⟨powerIntervalFromScaled (48069883058303787/31250000000000000:ℚ) (18724994297675,18741892004809), powerIntervalFromScaled (160457613435798169/100000000000000000:ℚ) (19912792485457,19932524839053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33966186368187,34157240896818), powerIntervalFromScaled (90428293997/51394944000:ℚ) (34271805946574,34465995700922)⟩,⟨powerIntervalFromScaled (805277831022017077/500000000000000000:ℚ) (20020974330680,20040970026146), powerIntervalFromScaled (419114286583416017/250000000000000000:ℚ) (21225345355500,21248328694613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348459734399/205579776000:ℚ) (31593331452250,31760486476725), powerIntervalFromScaled (87485737021/51394944000:ℚ) (31887226728344,32057298292917)⟩,⟨powerIntervalFromScaled (686635085225167077/500000000000000000:ℚ) (15872972491581,15883521899963), powerIntervalFromScaled (358896851383291017/250000000000000000:ℚ) (16932951769724,16945780800664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (33420433271997,33605920915302), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502)⟩,⟨powerIntervalFromScaled (777990176212517077/500000000000000000:ℚ) (19040450420482,19058090637401), powerIntervalFromScaled (405739061097916017/250000000000000000:ℚ) (20245910778075,20266456717788)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (34271805946574,34465995700922), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34578907886680,34776260795914)⟩,⟨powerIntervalFromScaled (203335044799553971/125000000000000000:ℚ) (20313616817933,20334329088779), powerIntervalFromScaled (1693186360446335531/1000000000000000000:ℚ) (21534567766855,21558334308427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (31887226728344,32057298292917), powerIntervalFromScaled (117142053923/68526592000:ℚ) (32182595565409,32355610936854)⟩,⟨powerIntervalFromScaled (173527804571678971/125000000000000000:ℚ) (16125339165897,16136422316016), powerIntervalFromScaled (1451121374540335531/1000000000000000000:ℚ) (17200499660512,17213919445836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33742221630431,33930986681502), powerIntervalFromScaled (721427214449/411159552000:ℚ) (34065679703978,34257753500383)⟩,⟨powerIntervalFromScaled (196715240847766471/125000000000000000:ℚ) (19357508348661,19375902436454), powerIntervalFromScaled (1641335630893235531/1000000000000000000:ℚ) (20580742990552,20602114664471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34578907886680,34776260795914), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34887493280796,35088037356513)⟩,⟨powerIntervalFromScaled (410695906913976909/250000000000000000:ℚ) (20607195401587,20628632646530), powerIntervalFromScaled (1709895565794826737/1000000000000000000:ℚ) (21844816076658,21869374852311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117142053923/68526592000:ℚ) (32182595565409,32355610936854), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32479439085707,32655425615093)⟩,⟨powerIntervalFromScaled (350788098882201909/250000000000000000:ℚ) (16378570815782,16390195257988), powerIntervalFromScaled (1466634391652826737/1000000000000000000:ℚ) (17468995045590,17483013707027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (34065679703978,34257753500383), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982)⟩,⟨powerIntervalFromScaled (397865202346426909/250000000000000000:ℚ) (19676154180603,19695313456737), powerIntervalFromScaled (1659714108841726737/1000000000000000000:ℚ) (20917274987428,20939484500181)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34887493280796,35088037356513), powerIntervalFromScaled (366162817043/205579776000:ℚ) (35197563217560,35401326553561)⟩,⟨powerIntervalFromScaled (829432638948718249/500000000000000000:ℚ) (20901694218976,20923864768150), powerIntervalFromScaled (1726584555573290491/1000000000000000000:ℚ) (22156073997901,22181433969248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32479439085707,32655425615093), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32777758407625,32956743530073)⟩,⟨powerIntervalFromScaled (709029929194268249/500000000000000000:ℚ) (16632651478599,16644824698378), powerIntervalFromScaled (1482126253224490491/1000000000000000000:ℚ) (17738421559184,17753047152163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34390808808472,34586222786982), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34717610255046,34916395951337)⟩,⟨powerIntervalFromScaled (804598415332518249/500000000000000000:ℚ) (19996374170895,20016309909191), powerIntervalFromScaled (1678091495350890491/1000000000000000000:ℚ) (21255492787137,21278552199843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (35197563217560,35401326553561), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35509118781986,35716129554048)⟩,⟨powerIntervalFromScaled (104682819952648183/62500000000000000:ℚ) (21197097551831,21220009666862), powerIntervalFromScaled (43581328129434373/25000000000000000:ℚ) (22468325386638,22494495445329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32777758407625,32956743530073), powerIntervalFromScaled (14828158451/8565824000:ℚ) (33077554645701,33259565880148)⟩,⟨powerIntervalFromScaled (89559039890554433/62500000000000000:ℚ) (16887565353625,16900294771671), powerIntervalFromScaled (37439918944684373/25000000000000000:ℚ) (18008762995427,18024003509120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34717610255046,34916395951337), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532)⟩,⟨powerIntervalFromScaled (101683113936935683/62500000000000000:ℚ) (20318154726316,20338878156932), powerIntervalFromScaled (42411690240644373/25000000000000000:ℚ) (21595382558093,21619303888315)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35509118781986,35716129554048), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35822161055491,36032447521141)⟩,⟨powerIntervalFromScaled (211370370477282947/125000000000000000:ℚ) (21493389823217,21517051697298), powerIntervalFromScaled (879950536081289859/500000000000000000:ℚ) (22781554239010,22808543206784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (33077554645701,33259565880148), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33378828910655,33563893859612)⟩,⟨powerIntervalFromScaled (180975818773720447/125000000000000000:ℚ) (17143296798238,17156589770526), powerIntervalFromScaled (756522853004839859/500000000000000000:ℚ) (18280003304666,18295866662038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35046085350165,35248274398532), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35376235395666,35581859528732)⟩,⟨powerIntervalFromScaled (205582452579520447/125000000000000000:ℚ) (20641482401960,20663004711374), powerIntervalFromScaled (857421136460839859/500000000000000000:ℚ) (21936930614952,21961725836654)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35822161055491,36032447521141), powerIntervalFromScaled (185306229049/102789888000:ℚ) (36136691115919,36350281614213)⟩,⟨powerIntervalFromScaled (853489312860597933/500000000000000000:ℚ) (21790555594592,21814975352570), powerIntervalFromScaled (1776528196201710239/1000000000000000000:ℚ) (23095744688351,23123561317084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33378828910655,33563893859612), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33681582309416,33869728658739)⟩,⟨powerIntervalFromScaled (731322705618797933/500000000000000000:ℚ) (17399830324265,17413694142131), powerIntervalFromScaled (1528472900654310239/1000000000000000000:ℚ) (18552126589898,18568620647757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35376235395666,35581859528732), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220)⟩,⟨powerIntervalFromScaled (831193029869347933/500000000000000000:ℚ) (20966343897540,20988676228537), powerIntervalFromScaled (1733215308502410239/1000000000000000000:ℚ) (22280123414973,22305804458479)⟩⟩])

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (36136691115919,36350281614213), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36452710037569,36669632988868)⟩,⟨powerIntervalFromScaled (10768574506107063/6250000000000000:ℚ) (22088579562939,22113765261393), powerIntervalFromScaled (448283574761103127/250000000000000000:ℚ) (23410881002384,23439533974151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33681582309416,33869728658739), powerIntervalFromScaled (120108481293/68526592000:ℚ) (33985815945154,34177071463805)⟩,⟨powerIntervalFromScaled (144283304719417/97656250000000:ℚ) (17657150594442,17671592484661), powerIntervalFromScaled (385969536634528127/250000000000000000:ℚ) (18825117103324,18842249652377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35708061688793,35917152737220), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440)⟩,⟨powerIntervalFromScaled (10500681114153313/6250000000000000:ℚ) (21292726053795,21315879505455), powerIntervalFromScaled (437896635400403127/250000000000000000:ℚ) (22624947554547,22651526306506)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36452710037569,36669632988868), powerIntervalFromScaled (745674557251/411159552000:ℚ) (36611278156107,36829878016893)⟩,⟨powerIntervalFromScaled (436694921921983797/250000000000000000:ℚ) (22534563640225,22560906350998), powerIntervalFromScaled (896828353235267961/500000000000000000:ℚ) (23420816502541,23449495942110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (33985815945154,34177071463805), powerIntervalFromScaled (722134101443/411159552000:ℚ) (34138488195609,34331308738192)⟩,⟨powerIntervalFromScaled (375022569611608797/250000000000000000:ℚ) (18052456164178,18067796614070), powerIntervalFromScaled (771899889300217961/500000000000000000:ℚ) (18823725214270,18840854493322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36041565522229,36254155414440), powerIntervalFromScaled (494602937417/274106368000:ℚ) (36208946919291,36423298237022)⟩,⟨powerIntervalFromScaled (426416309038483797/250000000000000000:ℚ) (21766137934588,21790495197000), powerIntervalFromScaled (876499364241717961/500000000000000000:ℚ) (22651522638481,22678170891455)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (36611278156107,36829878016893), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36770218891219,36990502796973)⟩,⟨powerIntervalFromScaled (43869986983998559/25000000000000000:ℚ) (22685424053581,22712161033141), powerIntervalFromScaled (900951571172416463/500000000000000000:ℚ) (23577827766058,23606926282924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (722134101443/411159552000:ℚ) (34138488195609,34331308738192), powerIntervalFromScaled (90452164391/51394944000:ℚ) (34291530917306,34485923457122)⟩,⟨powerIntervalFromScaled (37688012082753559/25000000000000000:ℚ) (18182849882209,18198489476854), powerIntervalFromScaled (775722604179866463/500000000000000000:ℚ) (18959667134225,18977116483650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (494602937417/274106368000:ℚ) (36208946919291,36423298237022), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027)⟩,⟨powerIntervalFromScaled (42864158891958559/25000000000000000:ℚ) (21931789454753,21956571465049), powerIntervalFromScaled (881069878625116463/500000000000000000:ℚ) (22823778372922,22850878208766)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36770218891219,36990502796973), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36929532376207,37151507472510)⟩,⟨powerIntervalFromScaled (352562720423647543/200000000000000000:ℚ) (22836492647827,22863625889663), powerIntervalFromScaled (905072093436917129/500000000000000000:ℚ) (23735064512597,23764584219395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (34291530917306,34485923457122), powerIntervalFromScaled (241700176271/137053184000:ℚ) (34444944247098,34640915767770)⟩,⟨powerIntervalFromScaled (302988960945387543/200000000000000000:ℚ) (18313433794355,18329374320775), powerIntervalFromScaled (779542508199917129/500000000000000000:ℚ) (19095815000029,19113586312841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36376748184141,36592868946027), powerIntervalFromScaled (1490109486613/822319104000:ℚ) (36544969477097,36762867713916)⟩,⟨powerIntervalFromScaled (344693306282087543/200000000000000000:ℚ) (22097816498032,22123026029021), powerIntervalFromScaled (885640105507217129/500000000000000000:ℚ) (22996431741071,23023986083075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36929532376207,37151507472510), powerIntervalFromScaled (375062099153/205579776000:ℚ) (37089218744156,37312892186679)⟩,⟨powerIntervalFromScaled (177082203358505571/100000000000000000:ℚ) (22987767554567,23015299043635), powerIntervalFromScaled (1818379816110150069/1000000000000000000:ℚ) (23892524828492,23922467829185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241700176271/137053184000:ℚ) (34444944247098,34640915767770), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34598728321604,34796285817066)⟩,⟨powerIntervalFromScaled (152236322067415571/100000000000000000:ℚ) (18444206033553,18460449270696), powerIntervalFromScaled (1566719179148850069/1000000000000000000:ℚ) (19232166900912,19250262061919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1490109486613/822319104000:ℚ) (36544969477097,36762867713916), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852)⟩,⟨powerIntervalFromScaled (173236574367405571/100000000000000000:ℚ) (22264217466927,22289857285932), powerIntervalFromScaled (1780420068727450069/1000000000000000000:ℚ) (23169481120275,23197492886272)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (37089218744156,37312892186679), powerIntervalFromScaled (250535803997/137053184000:ℚ) (37249278127934,37474657082421)⟩,⟨powerIntervalFromScaled (889412375747901263/500000000000000000:ℚ) (23139246913255,23167178625982), powerIntervalFromScaled (228326250778332277/125000000000000000:ℚ) (24050206807878,24080575197761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34598728321604,34796285817066), powerIntervalFromScaled (728066956183/411159552000:ℚ) (34752883277217,34952033751696)⟩,⟨powerIntervalFromScaled (764887854620301263/500000000000000000:ℚ) (18575164741392,18591712460141), powerIntervalFromScaled (196793459144269777/125000000000000000:ℚ) (19368720934711,19387141820516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36713610958203,36933294712852), powerIntervalFromScaled (59856406439/32892764160:ℚ) (36882672787221,37104150114706)⟩,⟨powerIntervalFromScaled (870631986450251263/500000000000000000:ℚ) (22430990771984,22457063640843), powerIntervalFromScaled (223694913681894777/125000000000000000:ℚ) (23342924895850,23371396998219)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (37249278127934,37474657082421), powerIntervalFromScaled (188272656419/102789888000:ℚ) (37409710660194,37636802302451)⟩,⟨powerIntervalFromScaled (1786821733697590071/1000000000000000000:ℚ) (23290928871109,23319262775404), powerIntervalFromScaled (1834834733515161651/1000000000000000000:ℚ) (24208108552606,24238904418310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728066956183/411159552000:ℚ) (34752883277217,34952033751696), powerIntervalFromScaled (60795847489/34263296000:ℚ) (34907409250102,35108159718106)⟩,⟨powerIntervalFromScaled (1537182248625890071/1000000000000000000:ℚ) (18706308068031,18723162031211), powerIntervalFromScaled (1581970475080661651/1000000000000000000:ℚ) (19505475207763,19524223686768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/32892764160:ℚ) (36882672787221,37104150114706), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053)⟩,⟨powerIntervalFromScaled (1750161199626290071/1000000000000000000:ℚ) (22598134831675,22624643506740), powerIntervalFromScaled (1798697912375361651/1000000000000000000:ℚ) (23516761460961,23545696806625)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (37409710660194,37636802302451), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37570516473377,37799327989256)⟩,⟨powerIntervalFromScaled (1794812958148646597/1000000000000000000:ℚ) (23442811583047,23471549638303), powerIntervalFromScaled (1843053974385962883/1000000000000000000:ℚ) (24366228172186,24397453591681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (34907409250102,35108159718106), powerIntervalFromScaled (731033383553/411159552000:ℚ) (35062306376194,35264663862499)⟩,⟨powerIntervalFromScaled (1544582817139446597/1000000000000000000:ℚ) (18837634172106,18854796134488), powerIntervalFromScaled (1589587561710262883/1000000000000000000:ℚ) (19642427834828,19661505767238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37052155123640,37275434091053), powerIntervalFromScaled (500903611779/274106368000:ℚ) (37222058126673,37447146813178)⟩,⟨powerIntervalFromScaled (1759057404493246597/1000000000000000000:ℚ) (22765648072324,22792595304461), powerIntervalFromScaled (1807835856778162883/1000000000000000000:ℚ) (23690989216561,23720390706982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37570516473377,37799327989256), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37731695699706,37962234285096)⟩,⟨powerIntervalFromScaled (901399201458518967/500000000000000000:ℚ) (23594893211606,23624037368705), powerIntervalFromScaled (925633852683079837/500000000000000000:ℚ) (24524563783697,24556220826300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (731033383553/411159552000:ℚ) (35062306376194,35264663862499), powerIntervalFromScaled (366258298619/205579776000:ℚ) (35217574791204,35421546330836)⟩,⟨powerIntervalFromScaled (775988696599368967/500000000000000000:ℚ) (18969141220629,18986612928934), powerIntervalFromScaled (798599454970079837/500000000000000000:ℚ) (19779576938985,19798986176815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (500903611779/274106368000:ℚ) (37222058126673,37447146813178), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073)⟩,⟨powerIntervalFromScaled (883976284123318967/500000000000000000:ℚ) (22933528928002,22960917462592), powerIntervalFromScaled (908486561031929837/500000000000000000:ℚ) (23865606571279,23895477102459)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37731695699706,37962234285096), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37893248471195,38125521332002)⟩,⟨powerIntervalFromScaled (1810778046179729183/1000000000000000000:ℚ) (23747171926870,23776724128191), powerIntervalFromScaled (929737951549215059/500000000000000000:ℚ) (24683113511718,24715204238092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (35217574791204,35421546330836), powerIntervalFromScaled (244666603641/137053184000:ℚ) (35373214630617,35578807268841)⟩,⟨powerIntervalFromScaled (1559365955329529183/1000000000000000000:ℚ) (19100827388918,19118610581826), powerIntervalFromScaled (802402248391165059/500000000000000000:ℚ) (19916920651561,19936663038635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37392381955258,37619288452073), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37563126768062,37791859178441)⟩,⟨powerIntervalFromScaled (1776846671734929183/1000000000000000000:ℚ) (23101775840450,23129608417390), powerIntervalFromScaled (913054843871165059/500000000000000000:ℚ) (24040611941338,24070954403819)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37893248471195,38125521332002), powerIntervalFromScaled (23719483763/12848736000:ℚ) (38055174919644,38289189271784)⟩,⟨powerIntervalFromScaled (1818751866221793181/1000000000000000000:ℚ) (23899645906405,23929608085828), powerIntervalFromScaled (1867678544340930489/1000000000000000000:ℚ) (24841875488270,24874401950432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244666603641/137053184000:ℚ) (35373214630617,35578807268841), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35529226029693,35736446821998)⟩,⟨powerIntervalFromScaled (1566748482163993181/1000000000000000000:ℚ) (19232690860500,19250787268652), powerIntervalFromScaled (1612404299362330489/1000000000000000000:ℚ) (20054457112034,20074534483996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37563126768062,37791859178441), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695)⟩,⟨powerIntervalFromScaled (1785739695908493181/1000000000000000000:ℚ) (23270387258988,23298666612685), powerIntervalFromScaled (1835245533432030489/1000000000000000000:ℚ) (24216003750474,24246821029332)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (38055174919644,38289189271784), powerIntervalFromScaled (253502231367/137053184000:ℚ) (38217475176641,38453238246023)⟩,⟨powerIntervalFromScaled (91335992071744779/50000000000000000:ℚ) (24052313335173,24082687418087), powerIntervalFromScaled (468968901491257311/250000000000000000:ℚ) (25000847852726,25033812094051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35529226029693,35736446821998), powerIntervalFromScaled (736966238293/411159552000:ℚ) (35685609123467,35894465135553)⟩,⟨powerIntervalFromScaled (78706247621989779/50000000000000000:ℚ) (19364729827018,19383141173027), powerIntervalFromScaled (404999573729507311/250000000000000000:ℚ) (20192184467953,20212598652266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37734292723478,37964859162695), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37905879979630,38138288574961)⟩,⟨powerIntervalFromScaled (89731581090914779/50000000000000000:ℚ) (23439361640414,23468090499793), powerIntervalFromScaled (461095159714707311/250000000000000000:ℚ) (24391780429842,24423075404691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (38217475176641,38453238246023), powerIntervalFromScaled (380994953893/205579776000:ℚ) (38380149373564,38617668396078)⟩,⟨powerIntervalFromScaled (1834681950316818233/1000000000000000000:ℚ) (24205172405476,24235960308784), powerIntervalFromScaled (47101676623880441/25000000000000000:ℚ) (25160028751760,25193432806984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736966238293/411159552000:ℚ) (35685609123467,35894465135553), powerIntervalFromScaled (123074908663/68526592000:ℚ) (35842364046753,36052862354515)⟩,⟨powerIntervalFromScaled (1581495344999418233/1000000000000000000:ℚ) (19496942488161,19515670486613), powerIntervalFromScaled (40689661519972941/25000000000000000:ℚ) (20330100874856,20350853690809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37905879979630,38138288574961), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078)⟩,⟨powerIntervalFromScaled (1803522430615718233/1000000000000000000:ℚ) (23608697448943,23637878537443), powerIntervalFromScaled (46337874596380441/25000000000000000:ℚ) (24567940417941,24599715962929)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (38380149373564,38617668396078), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38543197641582,38782479863086)⟩,⟨powerIntervalFromScaled (115164885716908219/62500000000000000:ℚ) (24358221316885,24389424949008), powerIntervalFromScaled (75690115936314771/40000000000000000:ℚ) (25319416339271,25353262234498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (35842364046753,36052862354515), powerIntervalFromScaled (739932665663/411159552000:ℚ) (35999490934141,36211638623656)⟩,⟨powerIntervalFromScaled (99303727424339469/62500000000000000:ℚ) (19629327051578,19648373409042), powerIntervalFromScaled (65406750978594771/40000000000000000:ℚ) (20468204496187,20489297754898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38077888694370,38312147585078), powerIntervalFromScaled (507204286141/274106368000:ℚ) (38250319025282,38486436362598)⟩,⟨powerIntervalFromScaled (113275756471945719/62500000000000000:ℚ) (23778393156107,23808029191681), powerIntervalFromScaled (74505941934362771/40000000000000000:ℚ) (24744482160525,24776741144330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38543197641582,38782479863086), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38706620111654,38947672787959)⟩,⟨powerIntervalFromScaled (1850588483602828271/1000000000000000000:ℚ) (24511458276167,24543079537054), powerIntervalFromScaled (950216541764906199/500000000000000000:ℚ) (25479008776315,25513298529019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739932665663/411159552000:ℚ) (35999490934141,36211638623656), powerIntervalFromScaled (185353969837/102789888000:ℚ) (36156989920001,36370794087515)⟩,⟨powerIntervalFromScaled (1596217812858728271/1000000000000000000:ℚ) (19761881732788,19781248147817), powerIntervalFromScaled (821372606742706199/500000000000000000:ℚ) (20606493503219,20627929007643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (38250319025282,38486436362598), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791)⟩,⟨powerIntervalFromScaled (1821300621972828271/1000000000000000000:ℚ) (23948447240674,23978540935789), powerIntervalFromScaled (935890656206506199/500000000000000000:ℚ) (24921404110525,24954149396361)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38706620111654,38947672787959), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38870416914529,39113247311390)⟩,⟨powerIntervalFromScaled (464633216380999597/250000000000000000:ℚ) (24664881497227,24696922278359), powerIntervalFromScaled (954303798819070263/500000000000000000:ℚ) (25638804231049,25673539850081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (36156989920001,36370794087515), powerIntervalFromScaled (14566648883/8061952000:ℚ) (36314861138480,36530328890394)⟩,⟨powerIntervalFromScaled (400892461589674597/250000000000000000:ℚ) (19894604755116,19914292918258), powerIntervalFromScaled (825157877769270263/500000000000000000:ℚ) (20744966074973,20766745619904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38423171129684,38661155076791), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38596445164624,38836303896640)⟩,⟨powerIntervalFromScaled (457546991831749597/250000000000000000:ℚ) (24118858188580,24149412250220), powerIntervalFromScaled (940456628081570263/500000000000000000:ℚ) (25098704727973,25131939173580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38870416914529,39113247311390), powerIntervalFromScaled (383961381263/205579776000:ℚ) (39034588180751,39279203573850)⟩,⟨powerIntervalFromScaled (37329425922922743/20000000000000000:ℚ) (24818489201032,24850951385426), powerIntervalFromScaled (958388209079166839/500000000000000000:ℚ) (25798800878652,25833984364242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14566648883/8061952000:ℚ) (36314861138480,36530328890394), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36473104723507,36690243176363)⟩,⟨powerIntervalFromScaled (32218314370824743/20000000000000000:ℚ) (20027494349595,20047505943398), powerIntervalFromScaled (828940189204816839/500000000000000000:ℚ) (20883620398137,20905745770213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38596445164624,38836303896640), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849)⟩,⟨powerIntervalFromScaled (36781482423112743/20000000000000000:ℚ) (24289624492833,24320641622496), powerIntervalFromScaled (945022179929116839/500000000000000000:ℚ) (25276382479914,25310108937566)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (39034588180751,39279203573850), powerIntervalFromScaled (256468658737/137053184000:ℚ) (39199134040655,39445541715589)⟩,⟨powerIntervalFromScaled (1874403754482968679/1000000000000000000:ℚ) (24972279615555,25005165077775), powerIntervalFromScaled (481234880656005017/250000000000000000:ℚ) (25958996901274,25994630245039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36473104723507,36690243176363), powerIntervalFromScaled (745865520403/411159552000:ℚ) (36631720808792,36850537089257)⟩,⟨powerIntervalFromScaled (1618255408758568679/1000000000000000000:ℚ) (20160548754904,20180885453921), powerIntervalFromScaled (416359764997705017/250000000000000000:ℚ) (21022454666997,21044927644705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38770141286886,39011882990849), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38944259652989,39187892527836)⟩,⟨powerIntervalFromScaled (1847959065096468679/1000000000000000000:ℚ) (24460744653442,24492227547144), powerIntervalFromScaled (474793650962180017/250000000000000000:ℚ) (25454435840338,25488657156835)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (39199134040655,39445541715589), powerIntervalFromScaled (96361148737/51394944000:ℚ) (39364054624371,39612261876639)⟩,⟨powerIntervalFromScaled (1882330219648656541/1000000000000000000:ℚ) (25126250975712,25159561581870), powerIntervalFromScaled (241637111084419879/125000000000000000:ℚ) (26119390487961,26155475672907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745865520403/411159552000:ℚ) (36631720808792,36850537089257), powerIntervalFromScaled (31139530587/17131648000:ℚ) (36790709527826,37011210772683)⟩,⟨powerIntervalFromScaled (1625588896462356541/1000000000000000000:ℚ) (20293766217292,20314429688086), powerIntervalFromScaled (209123972284969879/125000000000000000:ℚ) (21161467083359,21184289437041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38944259652989,39187892527836), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744)⟩,⟨powerIntervalFromScaled (1856842780882056541/1000000000000000000:ℚ) (24632217177348,24664168525619), powerIntervalFromScaled (238537996073232379/125000000000000000:ℚ) (25632863290100,25667582306771)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (39364054624371,39612261876639), powerIntervalFromScaled (772372403581/411159552000:ℚ) (39529350061823,39779364196815)⟩,⟨powerIntervalFromScaled (1890250670856963287/1000000000000000000:ℚ) (25280401523293,25314139131059), powerIntervalFromScaled (1941248494059253797/1000000000000000000:ℚ) (26279979834616,26316518835145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (36790709527826,37011210772683), powerIntervalFromScaled (748831947773/411159552000:ℚ) (36950071013882,37172264370013)⟩,⟨powerIntervalFromScaled (1632916161202463287/1000000000000000000:ℚ) (20427144990494,20448136891648), powerIntervalFromScaled (1680538511379053797/1000000000000000000:ℚ) (21300655856476,21323829348332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39118800419188,39364332675744), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39293763741474,39541203602432)⟩,⟨powerIntervalFromScaled (1865725250338663287/1000000000000000000:ℚ) (24804040578338,24836463066227), powerIntervalFromScaled (1917432434620953797/1000000000000000000:ℚ) (25811663316852,25846882869553)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (39529350061823,39779364196815), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39695020482730,39946848815710)⟩,⟨powerIntervalFromScaled (1898165087420022763/1000000000000000000:ℚ) (25434729506901,25468895965509), powerIntervalFromScaled (243674289578366801/125000000000000000:ℚ) (26440763143908,26477757925822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748831947773/411159552000:ℚ) (36950071013882,37172264370013), powerIntervalFromScaled (375157580729/205579776000:ℚ) (37109805400018,37333698024390)⟩,⟨powerIntervalFromScaled (1640237182625922763/1000000000000000000:ℚ) (20560683335657,20582005317777), powerIntervalFromScaled (211009904686866801/125000000000000000:ℚ) (21440019202975,21463545587070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39293763741474,39541203602432), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482)⟩,⟨powerIntervalFromScaled (1874606455385122763/1000000000000000000:ℚ) (24976213376967,25009109684038), powerIntervalFromScaled (240819997825516801/125000000000000000:ℚ) (25990834414961,26026557334072)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39695020482730,39946848815710), powerIntervalFromScaled (775338830951/411159552000:ℚ) (39861066016607,40114715872705)⟩,⟨powerIntervalFromScaled (1906073448748327341/1000000000000000000:ℚ) (25589233181903,25623830332154), powerIntervalFromScaled (244691791791756947/125000000000000000:ℚ) (26601738625232,26639191145738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (37109805400018,37333698024390), powerIntervalFromScaled (250599458381/137053184000:ℚ) (37269912819074,37495511878728)⟩,⟨powerIntervalFromScaled (1647551940477127341/1000000000000000000:ℚ) (20694379521285,20716033227009), powerIntervalFromScaled (211951741867044447/125000000000000000:ℚ) (21579555346780,21603436369049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39469149775579,39718505475482), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39644958676971,39896238462200)⟩,⟨powerIntervalFromScaled (1883486378033227341/1000000000000000000:ℚ) (25148734100507,25182106900845), powerIntervalFromScaled (241960824160444447/125000000000000000:ℚ) (26170375085438,26206604195865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (39861066016607,40114715872705), powerIntervalFromScaled (194205511159/102789888000:ℚ) (40027486792765,40282965506961)⟩,⟨powerIntervalFromScaled (1913975734348798077/1000000000000000000:ℚ) (25743910810349,25778940484623), powerIntervalFromScaled (98283426261983557/50000000000000000:ℚ) (26762904494649,26800816702364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250599458381/137053184000:ℚ) (37269912819074,37495511878728), powerIntervalFromScaled (188320397207/102789888000:ℚ) (37430393403676,37657706075712)⟩,⟨powerIntervalFromScaled (1654860414595498077/1000000000000000000:ℚ) (20828231823144,20850218887147), powerIntervalFromScaled (85157129105738557/50000000000000000:ℚ) (21719262519058,21743499917309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39644958676971,39896238462200), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614)⟩,⟨powerIntervalFromScaled (1892365000385198077/1000000000000000000:ℚ) (25321601282847,25355453245053), powerIntervalFromScaled (97240612375248557/50000000000000000:ℚ) (26350283835879,26387021957054)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (40027486792765,40282965506961), powerIntervalFromScaled (259435086107/137053184000:ℚ) (40194282940314,40451597857425)⟩,⟨powerIntervalFromScaled (960935961912561509/500000000000000000:ℚ) (25898760660940,25934224683197), powerIntervalFromScaled (986898433752458497/500000000000000000:ℚ) (26924258974819,26962632809775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (37430393403676,37657706075712), powerIntervalFromScaled (754764802513/411159552000:ℚ) (37591247286236,37820280757800)⟩,⟨powerIntervalFromScaled (831081292458111509/500000000000000000:ℚ) (20962238524217,20984560573217), powerIntervalFromScaled (855332578771208497/500000000000000000:ℚ) (21859138958135,21883734462056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39821190600860,40074402729614), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39997845702196,40252998444478)⟩,⟨powerIntervalFromScaled (950621152317311509/500000000000000000:ℚ) (25494813464450,25529147251644), powerIntervalFromScaled (976968463105108497/500000000000000000:ℚ) (26530559180381,26567809126258)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (40194282940314,40451597857425), powerIntervalFromScaled (22934955059/12092928000:ℚ) (40361454588160,40620613062829)⟩,⟨powerIntervalFromScaled (1929761996875689053/1000000000000000000:ℚ) (26053781008942,26089681194732), powerIntervalFromScaled (1981919339392460011/1000000000000000000:ℚ) (27085800294949,27124637688599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (754764802513/411159552000:ℚ) (37591247286236,37820280757800), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37752474598951,37983236067221)⟩,⟨powerIntervalFromScaled (1669458431467889053/1000000000000000000:ℚ) (21096397914607,21119056567373), powerIntervalFromScaled (1718181639831660011/1000000000000000000:ℚ) (21999182909429,22024138240593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39997845702196,40252998444478), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270)⟩,⟨powerIntervalFromScaled (1910118273063889053/1000000000000000000:ℚ) (25668369192252,25703187462076), powerIntervalFromScaled (1963060610436560011/1000000000000000000:ℚ) (26711199639476,26748964218534)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (40361454588160,40620613062829), powerIntervalFromScaled (781271685691/411159552000:ℚ) (40529001865010,40790011261692)⟩,⟨powerIntervalFromScaled (1937645933293958527/1000000000000000000:ℚ) (26208970136153,26245308292620), powerIntervalFromScaled (99501795963295433/50000000000000000:ℚ) (27247526690743,27286829565964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37752474598951,37983236067221), powerIntervalFromScaled (757731229883/411159552000:ℚ) (37914075473808,38146572145980)⟩,⟨powerIntervalFromScaled (1676747934373058527/1000000000000000000:ℚ) (21230708291499,21253705158856), powerIntervalFromScaled (86284600384735433/50000000000000000:ℚ) (22139392625395,22164709497267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40174924135671,40432025773270), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196)⟩,⟨powerIntervalFromScaled (1918992888045058527/1000000000000000000:ℚ) (25842267019628,25877572424242), powerIntervalFromScaled (98609164065815433/50000000000000000:ℚ) (26892203740075,26930485755314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (40529001865010,40790011261692), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40696924899367,40959792592319)⟩,⟨powerIntervalFromScaled (194552371296682663/100000000000000000:ℚ) (26364326330831,26401104256723), powerIntervalFromScaled (1998146585588247009/1000000000000000000:ℚ) (27409436404331,27449206675434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757731229883/411159552000:ℚ) (37914075473808,38146572145980), powerIntervalFromScaled (47450902723/25697472000:ℚ) (38076050042577,38310289135855)⟩,⟨powerIntervalFromScaled (168403107384662663/100000000000000000:ℚ) (21365167959074,21388504643910), powerIntervalFromScaled (1733196239941847009/1000000000000000000:ℚ) (22279766365445,22305446483382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40352426055720,40611484882196), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190)⟩,⟨powerIntervalFromScaled (192786613203782663/100000000000000000:ℚ) (26016505506297,26052300692385), powerIntervalFromScaled (1981304920075347009/1000000000000000000:ℚ) (27073570015388,27112372264331)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40696924899367,40959792592319), powerIntervalFromScaled (784238113061/411159552000:ℚ) (40865223819538,41129957192802)⟩,⟨powerIntervalFromScaled (488348828968502157/250000000000000000:ℚ) (26519847887642,26557067373314), powerIntervalFromScaled (1003125658460798209/500000000000000000:ℚ) (27571527684230,27611767256960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (38076050042577,38310289135855), powerIntervalFromScaled (253565885751/137053184000:ℚ) (38238398436822,38474387178400)⟩,⟨powerIntervalFromScaled (422826957548752157/250000000000000000:ℚ) (21499775228442,21523453325717), powerIntervalFromScaled (870347157740698209/500000000000000000:ℚ) (22420302395895,22446347457158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40530351616522,40791375937190), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914)⟩,⟨powerIntervalFromScaled (484184496897377157/250000000000000000:ℚ) (26191083218273,26227370827038), powerIntervalFromScaled (995212754016398209/500000000000000000:ℚ) (27255297004868,27294622279559)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (40865223819538,41129957192802), powerIntervalFromScaled (392860663373/205579776000:ℚ) (41033898753629,41300505201021)⟩,⟨powerIntervalFromScaled (490315180521899851/250000000000000000:ℚ) (26675533107613,26713195935035), powerIntervalFromScaled (1007175045962924771/500000000000000000:ℚ) (27733798785275,27774509556818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253565885751/137053184000:ℚ) (38238398436822,38474387178400), powerIntervalFromScaled (381090435469/205579776000:ℚ) (38401120787892,38638866414945)⟩,⟨powerIntervalFromScaled (424644545953999851/250000000000000000:ℚ) (21634528417593,21658549514342), powerIntervalFromScaled (874093106659124771/500000000000000000:ℚ) (22560998989890,22587410683644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40708700972001,40971699103914), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759)⟩,⟨powerIntervalFromScaled (486402109333474851/250000000000000000:ℚ) (26365998727791,26402781394961), powerIntervalFromScaled (999772513299824771/500000000000000000:ℚ) (27437383254136,27477234341140)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (41033898753629,41300505201021), powerIntervalFromScaled (197171938529/102789888000:ℚ) (41372377175000,41642751991138)⟩,⟨powerIntervalFromScaled (980033878793006227/500000000000000000:ℚ) (26651901593801,26689497041684), powerIntervalFromScaled (254946801625966503/125000000000000000:ℚ) (28241113585923,28283306281441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (38401120787892,38638866414945), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38727687884867,38968969034242)⟩,⟨powerIntervalFromScaled (848394980506156227/500000000000000000:ℚ) (21601359930027,21625296487473), powerIntervalFromScaled (221524514664766503/125000000000000000:ℚ) (23013754699479,23041354747183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40887474275827,41152454547759), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035)⟩,⟨powerIntervalFromScaled (972712654902906227/500000000000000000:ℚ) (26362383966239,26399156385680), powerIntervalFromScaled (253353188324679003/125000000000000000:ℚ) (27984345627467,28025786617112)⟩⟩])

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (41372377175000,41642751991138), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41712361184371,41986534061507)⟩,⟨powerIntervalFromScaled (1975679610375986627/1000000000000000000:ℚ) (26961676360214,27000157443960), powerIntervalFromScaled (2055818768396648127/1000000000000000000:ℚ) (28569344273257,28612502785505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38727687884867,38968969034242), powerIntervalFromScaled (22591580167/12092928000:ℚ) (39055752380126,39300598119941)⟩,⟨powerIntervalFromScaled (1711210681362686627/1000000000000000000:ℚ) (21869293490891,21893915042351), powerIntervalFromScaled (1787225174240048127/1000000000000000000:ℚ) (23298589317475,23326943571650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41246293341932,41515262927035), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783)⟩,⟨powerIntervalFromScaled (1963071227069186627/1000000000000000000:ℚ) (26711410062655,26749175242225), powerIntervalFromScaled (2045145601524248127/1000000000000000000:ℚ) (28353550083917,28396073006793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41712361184371,41986534061507), powerIntervalFromScaled (99327576107/51394944000:ℚ) (42053851799487,42331852507623)⟩,⟨powerIntervalFromScaled (497816558103054879/250000000000000000:ℚ) (27272067545982,27311441175965), powerIntervalFromScaled (2072039015716463867/1000000000000000000:ℚ) (28898271623740,28942403458691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (39055752380126,39300598119941), powerIntervalFromScaled (96385019131/51394944000:ℚ) (39385315316970,39633754794703)⟩,⟨powerIntervalFromScaled (431401337996929879/250000000000000000:ℚ) (22137773273725,22163085962661), powerIntervalFromScaled (1802229244424463867/1000000000000000000:ℚ) (23584043471544,23613158609779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41606810039143,41879802392783), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506)⟩,⟨powerIntervalFromScaled (495177779472354879/250000000000000000:ℚ) (27061751774168,27100520070000), powerIntervalFromScaled (2063461190804763867/1000000000000000000:ℚ) (28724176460614,28767792457292)⟩⟩])

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (42053851799487,42331852507623), powerIntervalFromScaled (398793518113/205579776000:ℚ) (42396850034972,42678708421659)⟩,⟨powerIntervalFromScaled (2006827469067463511/1000000000000000000:ℚ) (27583061890660,27623334910758), powerIntervalFromScaled (2088234988279671391/1000000000000000000:ℚ) (29227881934984,29272994530154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (39385315316970,39633754794703), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39716377735404,39968440177688)⟩,⟨powerIntervalFromScaled (1739973820815763511/1000000000000000000:ℚ) (22406786176061,22432796083139), powerIntervalFromScaled (1817208163882571391/1000000000000000000:ℚ) (23870103629468,23899986264614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41969025587757,42246074258506), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474)⟩,⟨powerIntervalFromScaled (1998344847894463511/1000000000000000000:ℚ) (27413397992448,27453179717060), powerIntervalFromScaled (2081772129461171391/1000000000000000000:ℚ) (29096213382301,29140933549359)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (42396850034972,42678708421659), powerIntervalFromScaled (66712788633/34263296000:ℚ) (42741356902348,43027102892493)⟩,⟨powerIntervalFromScaled (1011181583546050849/500000000000000000:ℚ) (27894646229307,27935825417011), powerIntervalFromScaled (2104406520879769141/1000000000000000000:ℚ) (29558161599720,29604262324257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39716377735404,39968440177688), powerIntervalFromScaled (194253251947/102789888000:ℚ) (40048940672156,40304655384568)⟩,⟨powerIntervalFromScaled (877157968567650849/500000000000000000:ℚ) (22676319198180,22703032341387), powerIntervalFromScaled (1832161770087269141/1000000000000000000:ℚ) (24156756361152,24187413041413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42332941204091,42614079833474), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755)⟩,⟨powerIntervalFromScaled (1007986142002000849/500000000000000000:ℚ) (27766337701484,27807143123797), powerIntervalFromScaled (2100078273905969141/1000000000000000000:ℚ) (29469649565251,29515484955272)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (42741356902348,43027102892493), powerIntervalFromScaled (401759945483/205579776000:ℚ) (43087373410058,43377037005726)⟩,⟨powerIntervalFromScaled (407574634918337951/200000000000000000:ℚ) (28206807490943,28248899557467), powerIntervalFromScaled (2120553449767688829/1000000000000000000:ℚ) (29889097104287,29936193259063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (40048940672156,40304655384568), powerIntervalFromScaled (389989717579/205579776000:ℚ) (40383005160699,40642401527562)⟩,⟨powerIntervalFromScaled (353726310314497951/200000000000000000:ℚ) (22946359441311,22973781776064), powerIntervalFromScaled (1847089901951288829/1000000000000000000:ℚ) (24443988336897,24475425545926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42698558100511,42983820422755), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247)⟩,⟨powerIntervalFromScaled (406718658881597951/200000000000000000:ℚ) (28120559975773,28162399321133), powerIntervalFromScaled (2118379481919788829/1000000000000000000:ℚ) (29844473815509,29891435437079)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (43087373410058,43377037005726), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1026678670502787231/500000000000000000:ℚ) (28519532697054,28562544287451), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (40383005160699,40642401527562), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (891460258034837231/500000000000000000:ℚ) (23216894105874,23245031525137), powerIntervalFromScaled (1861992399802407491/1000000000000000000:ℚ) (24731786325655,24764010482645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43065877485459,43355297327247), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1025603874272837231/500000000000000000:ℚ) (28476053978560,28518937428751), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T4Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T4Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T4Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T4Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T4Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T4Pack4Fast.wy smallRowParametersB8T4Pack4Fast.wz smallRowParametersB8T4Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T5Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5538670273129/8000000000000:ℚ),(3836094273129/8000000000000:ℚ),(22659/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (2414697937/12848736000:ℚ) (257078210056,261411833610)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (232871063/1606092000:ℚ) (145661837366,148502010276)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742), powerIntervalFromScaled (6508454567/25697472000:ℚ) (494147465853,500980356828)⟩,⟨powerIntervalFromScaled (237638756399860057/500000000000000000:ℚ) (3378764631696,3384033105386), powerIntervalFromScaled (713217254224997333/1000000000000000000:ℚ) (6107906924843,6112232288790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (257078210056,261411833610), powerIntervalFromScaled (1595946611/5139494400:ℚ) (772137306099,781220365739)⟩,⟨powerIntervalFromScaled (223626755954310057/500000000000000000:ℚ) (3092126970003,3097342744384), powerIntervalFromScaled (699110287804397333/1000000000000000000:ℚ) (5932481300310,5936930859970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (145661837366,148502010276), powerIntervalFromScaled (882523/3212184:ℚ) (590536986665,598215756045)⟩,⟨powerIntervalFromScaled (232776986439010057/500000000000000000:ℚ) (3278405840064,3283659994720), powerIntervalFromScaled (710251925073397333/1000000000000000000:ℚ) (6070898597904,6075250771350)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (494147465853,500980356828), powerIntervalFromScaled (1077816421/3426329600:ℚ) (794323279362,803563374901)⟩,⟨powerIntervalFromScaled (321281901020658537/500000000000000000:ℚ) (5245712051903,5250574011249), powerIntervalFromScaled (75841663066803311/100000000000000000:ℚ) (6680665149551,6684535721916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (772137306099,781220365739), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1145606435257,1156996609694)⟩,⟨powerIntervalFromScaled (303610239281008537/500000000000000000:ℚ) (4830187936233,4835237709977), powerIntervalFromScaled (73061764664343311/100000000000000000:ℚ) (6326488265928,6330648787402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (590536986665,598215756045), powerIntervalFromScaled (1090913437/3212184000:ℚ) (939437364788,949637663649)⟩,⟨powerIntervalFromScaled (313978186583258537/500000000000000000:ℚ) (5072669527148,5077615665618), powerIntervalFromScaled (74877767858683311/100000000000000000:ℚ) (6557172368691,6561147173284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (794323279362,803563374901), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884)⟩,⟨powerIntervalFromScaled (687526019404095661/1000000000000000000:ℚ) (5789634251253,5794179453064), powerIntervalFromScaled (801122795596202759/1000000000000000000:ℚ) (7236429910072,7239791700939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1145606435257,1156996609694), powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567)⟩,⟨powerIntervalFromScaled (644622573035795661/1000000000000000000:ℚ) (5270247031615,5275096386054), powerIntervalFromScaled (765994480006702759/1000000000000000000:ℚ) (6778258625474,6782044505618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (939437364788,949637663649), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (666969814713195661/1000000000000000000:ℚ) (5538867045587,5543567835362), powerIntervalFromScaled (786611387053602759/1000000000000000000:ℚ) (7046019167788,7049562415570)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678)⟩,⟨powerIntervalFromScaled (92287663557536771/125000000000000000:ℚ) (6423775472601,6427859117726), powerIntervalFromScaled (198955657420989257/250000000000000000:ℚ) (7166699042779,7170128129752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567), powerIntervalFromScaled (381364945/822319104:ℚ) (1858651022853,1872987379907)⟩,⟨powerIntervalFromScaled (86442178317174271/125000000000000000:ℚ) (5838975431529,5843488162836), powerIntervalFromScaled (188277559966489257/250000000000000000:ℚ) (6612590824955,6616519263436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (561399637/1284873600:ℚ) (1631179182960,1644741130732)⟩,⟨powerIntervalFromScaled (89295256431861771/125000000000000000:ℚ) (6122213298825,6126528212640), powerIntervalFromScaled (193841377015614257/250000000000000000:ℚ) (6899559680662,6903237488206)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111)⟩,⟨powerIntervalFromScaled (373416106042649461/500000000000000000:ℚ) (6532335371224,6536330738076), powerIntervalFromScaled (401970978450515701/500000000000000000:ℚ) (7273606194642,7276931712762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1858651022853,1872987379907), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2138269420663,2153384094210)⟩,⟨powerIntervalFromScaled (348079272087699461/500000000000000000:ℚ) (5895979115624,5900453589302), powerIntervalFromScaled (378676190054615701/500000000000000000:ℚ) (6666994582301,6670876855424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1631179182960,1644741130732), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1908153071074,1922640479829)⟩,⟨powerIntervalFromScaled (359616452806749461/500000000000000000:ℚ) (6183201194707,6187471022977), powerIntervalFromScaled (390049782049265701/500000000000000000:ℚ) (6961095217734,6964717027357)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976)⟩,⟨powerIntervalFromScaled (150161945902407449/200000000000000000:ℚ) (6583146380241,6587099536879), powerIntervalFromScaled (50471601862623651/62500000000000000:ℚ) (7321214967459,7324493636041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2138269420663,2153384094210), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2439299980103,2455065525993)⟩,⟨powerIntervalFromScaled (139235922842067449/200000000000000000:ℚ) (5896239423120,5900713720275), powerIntervalFromScaled (47314158147017401/62500000000000000:ℚ) (6662810721052,6666696567146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1908153071074,1922640479829), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2208876031505,2224159836663)⟩,⟨powerIntervalFromScaled (143854036628667449/200000000000000000:ℚ) (6183668678700,6187938158037), powerIntervalFromScaled (48752385331948651/62500000000000000:ℚ) (6960296027590,6963918569500)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475)⟩,⟨powerIntervalFromScaled (187559705449196751/250000000000000000:ℚ) (6575845681967,6579804938229), powerIntervalFromScaled (12603738398726827/15625000000000000:ℚ) (7309231527765,7312522030620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2439299980103,2455065525993), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2761988908145,2778263467212)⟩,⟨powerIntervalFromScaled (172901995305771751/250000000000000000:ℚ) (5839844447201,5844356601249), powerIntervalFromScaled (23504409922956779/31250000000000000:ℚ) (6600181901746,6604120780307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2208876031505,2224159836663), powerIntervalFromScaled (429021187/803046000:ℚ) (2533651709910,2549585208540)⟩,⟨powerIntervalFromScaled (178618951772571751/250000000000000000:ℚ) (6123635462195,6127949334563), powerIntervalFromScaled (24224484762325529/31250000000000000:ℚ) (6897197445156,6900877386708)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175)⟩,⟨powerIntervalFromScaled (149025527303298207/200000000000000000:ℚ) (6510598110396,6514611362109), powerIntervalFromScaled (801232251711957037/1000000000000000000:ℚ) (7237872189928,7241232578669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2761988908145,2778263467212), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3106571021589,3123198857199)⟩,⟨powerIntervalFromScaled (136490784302818207/200000000000000000:ℚ) (5727435195405,5732020468829), powerIntervalFromScaled (742708052653757037/1000000000000000000:ℚ) (6479782004267,6483820432158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2533651709910,2549585208540), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2882768228232,2899187804887)⟩,⟨powerIntervalFromScaled (140971005349058207/200000000000000000:ℚ) (6003725274609,6008125281207), powerIntervalFromScaled (765541772477257037/1000000000000000000:ℚ) (6772415812838,6776206820434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922)⟩,⟨powerIntervalFromScaled (735487629187233409/1000000000000000000:ℚ) (6388095715114,6392207801573), powerIntervalFromScaled (791337989773016351/1000000000000000000:ℚ) (7107863626201,7111348737575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3106571021589,3123198857199), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3473270861798,3490082850365)⟩,⟨powerIntervalFromScaled (668730804442933409/1000000000000000000:ℚ) (5560212480186,5564900650458), powerIntervalFromScaled (728742946647616351/1000000000000000000:ℚ) (6302822575839,6307001474603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2882768228232,2899187804887), powerIntervalFromScaled (384895037/642436800:ℚ) (3256499854430,3273225637226)⟩,⟨powerIntervalFromScaled (690416525756833409/1000000000000000000:ℚ) (5825174855152,5829696728847), powerIntervalFromScaled (751123225983316351/1000000000000000000:ℚ) (6587156418252,6591106219620)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837)⟩,⟨powerIntervalFromScaled (342177161277620491/500000000000000000:ℚ) (5750715029729,5755285418109), powerIntervalFromScaled (792911615079385881/1000000000000000000:ℚ) (7128491144974,7131956693601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3473270861798,3490082850365), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681)⟩,⟨powerIntervalFromScaled (304658669285420491/500000000000000000:ℚ) (4854538067272,4859578208906), powerIntervalFromScaled (726202952158285881/1000000000000000000:ℚ) (6270802925908,6275006486084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3256499854430,3273225637226), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (314404506660920491/500000000000000000:ℚ) (5082719819631,5087661297983), powerIntervalFromScaled (747880052895085881/1000000000000000000:ℚ) (6545709055463,6549693367202)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (341551153898231759/1000000000000000000:ℚ) (2086626104182,2091326573834), powerIntervalFromScaled (387679755506512769/500000000000000000:ℚ) (6899481837157,6903159715042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (350151194825462769/500000000000000000:ℚ) (5947243274325,5951682666788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (359902776986862769/500000000000000000:ℚ) (6190383796122,6194648257647)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12589799644432,12603106920179)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12589799644432,12603106920179), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (768343152331485881/1000000000000000000:ℚ) (6808596887236,6812356027536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388)⟩,⟨powerIntervalFromScaled (3516270282649271/125000000000000000:ℚ) (54674315592,55084791048), powerIntervalFromScaled (953129473376885881/1000000000000000000:ℚ) (9323705564987,9324643109641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (8238211479749271/125000000000000000:ℚ) (189297312325,190378684757), powerIntervalFromScaled (1048939631209885881/1000000000000000000:ℚ) (10720760791497,10721833769618)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21408829735270,21483716340563)⟩,⟨powerIntervalFromScaled (494859999266395661/1000000000000000000:ℚ) (3583741197395,3589025747635), powerIntervalFromScaled (773546757588702759/1000000000000000000:ℚ) (6875964417111,6879663488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23338376084758,23429284789600)⟩,⟨powerIntervalFromScaled (678203926070395661/1000000000000000000:ℚ) (5675480538396,5680098540953), powerIntervalFromScaled (968103602492402759/1000000000000000000:ℚ) (9538145935107,9538793584261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24463446988867,24564042592270)⟩,⟨powerIntervalFromScaled (773237269479695661/1000000000000000000:ℚ) (6871951854823,6875654530305), powerIntervalFromScaled (1081579382759402759/1000000000000000000:ℚ) (11210117918793,11211959475830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21408829735270,21483716340563), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236)⟩,⟨powerIntervalFromScaled (304211556529208537/500000000000000000:ℚ) (4844149017922,4849193290615), powerIntervalFromScaled (90946479317693311/100000000000000000:ℚ) (8707236430011,8708967379888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23338376084758,23429284789600), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25504425942483,25614197966588)⟩,⟨powerIntervalFromScaled (400688874003608537/500000000000000000:ℚ) (7239789503454,7243148027620), powerIntervalFromScaled (111387117391213311/100000000000000000:ℚ) (11700941111155,11703584463916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24463446988867,24564042592270), powerIntervalFromScaled (252516587/160609200:ℚ) (26817142046702,26938765346372)⟩,⟨powerIntervalFromScaled (456942419209058537/500000000000000000:ℚ) (8769034540672,8770688707422), powerIntervalFromScaled (124632791189053311/100000000000000000:ℚ) (13781612921578,13787970913695)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504)⟩,⟨powerIntervalFromScaled (721867178686774001/1000000000000000000:ℚ) (6216263998795,6220509023911), powerIntervalFromScaled (1045641065060397333/1000000000000000000:ℚ) (10671688675935,10672686332929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25504425942483,25614197966588), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27774894201863,27905352709298)⟩,⟨powerIntervalFromScaled (924506135439274001/1000000000000000000:ℚ) (8918094914408,8919561314412), powerIntervalFromScaled (1259973379739797333/1000000000000000000:ℚ) (14001948598205,14008727748323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26817142046702,26938765346372), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29288288357285,29433017581894)⟩,⟨powerIntervalFromScaled (1055777745861174001/1000000000000000000:ℚ) (10822714542658,10823945042838), powerIntervalFromScaled (1412739866999397333/1000000000000000000:ℚ) (16541837642178,16553814070380)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26776535554287,26897787721358)⟩,⟨powerIntervalFromScaled (222114800600029767/250000000000000000:ℚ) (8415437629999,8417522561629), powerIntervalFromScaled (266426429241130251/250000000000000000:ℚ) (10971274096264,10972736598820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27774894201863,27905352709298), powerIntervalFromScaled (55794477001/34263296000:ℚ) (28949516773321,29091019375892)⟩,⟨powerIntervalFromScaled (275213407443629767/250000000000000000:ℚ) (11502286501209,11504601692958), powerIntervalFromScaled (321257220604480251/250000000000000000:ℚ) (14409363649863,14416934649572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29288288357285,29433017581894), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30568174996146,30725256550739)⟩,⟨powerIntervalFromScaled (313048261329179767/250000000000000000:ℚ) (13876183959611,13882722101421), powerIntervalFromScaled (362113149975655251/250000000000000000:ℚ) (17154440784095,17167758439941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26776535554287,26897787721358), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597)⟩,⟨powerIntervalFromScaled (473824551955610057/500000000000000000:ℚ) (9245606937171,9246648312534), powerIntervalFromScaled (1131196027389342107/1000000000000000000:ℚ) (11966975112407,11970065526238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (28949516773321,29091019375892), powerIntervalFromScaled (21316721023/12848736000:ℚ) (30150518876005,30303541786523)⟩,⟨powerIntervalFromScaled (582473612907310057/500000000000000000:ℚ) (12490593614019,12494588662738), powerIntervalFromScaled (1355528245981942107/1000000000000000000:ℚ) (15575145784690,15585072751320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30568174996146,30725256550739), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31877744058664,32047721323156)⟩,⟨powerIntervalFromScaled (663406524048560057/500000000000000000:ℚ) (15096881209835,15105825867685), powerIntervalFromScaled (1529946199645242107/1000000000000000000:ℚ) (18578180263199,18594735008807)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597), powerIntervalFromScaled (167798991413/102789888000:ℚ) (29106428459629,29249423294487)⟩,⟨powerIntervalFromScaled (503385077394917077/500000000000000000:ℚ) (10098767739999,10098910466120), powerIntervalFromScaled (1196668138610201391/1000000000000000000:ℚ) (12989073373903,12993959033603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (30150518876005,30303541786523), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31377989200718,31543015258125)⟩,⟨powerIntervalFromScaled (614494456412917077/500000000000000000:ℚ) (13503223210923,13509056346014), powerIntervalFromScaled (1426027334974001391/1000000000000000000:ℚ) (16768949788371,16781419703384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31877744058664,32047721323156), powerIntervalFromScaled (2228523133/1284873600:ℚ) (33217098537849,33400522614760)⟩,⟨powerIntervalFromScaled (700855715545867077/500000000000000000:ℚ) (16354076284427,16365648120776), powerIntervalFromScaled (1611778070637501391/1000000000000000000:ℚ) (20043112804244,20063162494343)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (29106428459629,29249423294487), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430)⟩,⟨powerIntervalFromScaled (66613227715579433/62500000000000000:ℚ) (10972862572613,10974327571586), powerIntervalFromScaled (1262109819697935531/1000000000000000000:ℚ) (14036545117985,14043390852988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31377989200718,31543015258125), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32632015104641,32809533691723)⟩,⟨powerIntervalFromScaled (80810482347385683/62500000000000000:ℚ) (14539215074158,14547041963016), powerIntervalFromScaled (1496513650027235531/1000000000000000000:ℚ) (17989794385727,18004991561444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (33217098537849,33400522614760), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34586339829339,34783769444803)⟩,⟨powerIntervalFromScaled (92304915704454433/62500000000000000:ℚ) (17647013225157,17661432238898), powerIntervalFromScaled (1693937225335235531/1000000000000000000:ℚ) (21548479579756,21572281508508)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856)⟩,⟨powerIntervalFromScaled (28119083923733559/25000000000000000:ℚ) (11867978670033,11870901718293), powerIntervalFromScaled (663754710517039859/500000000000000000:ℚ) (15108424191069,15117392302716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32632015104641,32809533691723), powerIntervalFromScaled (179984779727/102789888000:ℚ) (33912682655043,34103189618589)⟩,⟨powerIntervalFromScaled (33921829355333559/25000000000000000:ℚ) (15597660557900,15607634294399), powerIntervalFromScaled (783487640953689859/500000000000000000:ℚ) (19236746359028,19254852420906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34586339829339,34783769444803), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35985567785366,36197569193175)⟩,⟨powerIntervalFromScaled (38807641167078559/25000000000000000:ℚ) (18974985610270,18992471114760), powerIntervalFromScaled (888206619682989859/500000000000000000:ℚ) (23093567806702,23121378679654)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856), powerIntervalFromScaled (351349668731/205579776000:ℚ) (32167326600191,32340189483969)⟩,⟨powerIntervalFromScaled (1216082443410290071/1000000000000000000:ℚ) (13297160704746,13302610659746), powerIntervalFromScaled (664506194009867129/500000000000000000:ℚ) (15133346586863,15142365380813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (33912682655043,34103189618589), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34563033601247,34760222694318)⟩,⟨powerIntervalFromScaled (1453162186408490071/1000000000000000000:ℚ) (17235746992774,17249245054488), powerIntervalFromScaled (785507854527317129/500000000000000000:ℚ) (19309039783033,19327318139020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35985567785366,36197569193175), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36696457557033,36915959533055)⟩,⟨powerIntervalFromScaled (1660450699440790071/1000000000000000000:ℚ) (20930798470426,20953041815568), powerIntervalFromScaled (893294696464167129/500000000000000000:ℚ) (23286517590545,23314839777978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (32167326600191,32340189483969), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517)⟩,⟨powerIntervalFromScaled (1246159679121393181/1000000000000000000:ℚ) (13778903282146,13785256126380), powerIntervalFromScaled (1360983563112062883/1000000000000000000:ℚ) (15666533683158,15676650780039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34563033601247,34760222694318), powerIntervalFromScaled (45783779227/25697472000:ℚ) (35220076670811,35424074244107)⟩,⟨powerIntervalFromScaled (1485730379226993181/1000000000000000000:ℚ) (17801287764734,17816055827081), powerIntervalFromScaled (1605528599871062883/1000000000000000000:ℚ) (19930012222460,19949786436660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36696457557033,36915959533055), powerIntervalFromScaled (367743343/200761500:ℚ) (37414880765959,37642027654493)⟩,⟨powerIntervalFromScaled (1699072774805593181/1000000000000000000:ℚ) (21643705054087,21667749553050), powerIntervalFromScaled (1827323940909662883/1000000000000000000:ℚ) (24063900380888,24094305783323)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33438177692379,33623845689476)⟩,⟨powerIntervalFromScaled (1276210771783128271/1000000000000000000:ℚ) (14265559232087,14272848814587), powerIntervalFromScaled (348234087577582311/250000000000000000:ℚ) (16205159649126,16216412804235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (35220076670811,35424074244107), powerIntervalFromScaled (369420570997/205579776000:ℚ) (35883822277513,36094755468304)⟩,⟨powerIntervalFromScaled (1518276386525728271/1000000000000000000:ℚ) (18372127014065,18388203237260), powerIntervalFromScaled (410006832048282311/250000000000000000:ℚ) (20556851711340,20578164204964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (37414880765959,37642027654493), powerIntervalFromScaled (23743964389/12848736000:ℚ) (38140849481966,38375786542545)⟩,⟨powerIntervalFromScaled (1737756796040528271/1000000000000000000:ℚ) (22365211623529,22391113473535), powerIntervalFromScaled (467032608904307311/250000000000000000:ℚ) (24850631105467,24883181640821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33438177692379,33623845689476), powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323)⟩,⟨powerIntervalFromScaled (1306234584821056541/1000000000000000000:ℚ) (14757027454263,14765287315504), powerIntervalFromScaled (712434750365720263/500000000000000000:ℚ) (16749121261680,16761547914255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (35883822277513,36094755468304), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36554280761944,36772277489491)⟩,⟨powerIntervalFromScaled (1550799043334456541/1000000000000000000:ℚ) (18948165938887,18965588154616), powerIntervalFromScaled (837255307724120263/500000000000000000:ℚ) (21189456880106,21212349739248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (38140849481966,38375786542545), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38874375687557,39117249089466)⟩,⟨powerIntervalFromScaled (1776501763779756541/1000000000000000000:ℚ) (23095244144746,23123059449992), powerIntervalFromScaled (954503887722870263/500000000000000000:ℚ) (25646634947077,25681392452606)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34735724171578,34934697173346)⟩,⟨powerIntervalFromScaled (1336230005411498077/1000000000000000000:ℚ) (15253209271077,15262472642825), powerIntervalFromScaled (1456781791712353797/1000000000000000000:ℚ) (17298317633502,17311954906272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36554280761944,36772277489491), powerIntervalFromScaled (22101249727/12092928000:ℚ) (37231462392630,37456651353685)⟩,⟨powerIntervalFromScaled (1583297208882498077/1000000000000000000:ℚ) (19529307820694,19548113532120), powerIntervalFromScaled (1708977209746253797/1000000000000000000:ℚ) (21827728392700,21852243367994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38874375687557,39117249089466), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39615471279303,39866428096182)⟩,⟨powerIntervalFromScaled (1815306701443798077/1000000000000000000:ℚ) (23833730542503,23863515313441), powerIntervalFromScaled (1949954883995953797/1000000000000000000:ℚ) (26451838996887,26488865228143)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34735724171578,34934697173346), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920)⟩,⟨powerIntervalFromScaled (136619594362362663/100000000000000000:ℚ) (15754008297135,15764308102380), powerIntervalFromScaled (744336012927208497/500000000000000000:ℚ) (17852650091537,17867534790358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (37231462392630,37456651353685), powerIntervalFromScaled (18943579127/10278988800:ℚ) (37915377367145,38147888031501)⟩,⟨powerIntervalFromScaled (161576976572882663/100000000000000000:ℚ) (20115457923949,20135684305784), powerIntervalFromScaled (871712942456258497/500000000000000000:ℚ) (22471568851341,22497747357676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39615471279303,39866428096182), powerIntervalFromScaled (243691357/128487360:ℚ) (40364148069205,40623336273721)⟩,⟨powerIntervalFromScaled (185417065439612663/100000000000000000:ℚ) (24580600600262,24612410752942), powerIntervalFromScaled (995485354567258497/500000000000000000:ℚ) (27266172159492,27305528789333)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920), powerIntervalFromScaled (370251691817/205579776000:ℚ) (36060050088298,36272834324760)⟩,⟨powerIntervalFromScaled (698065665802206227/500000000000000000:ℚ) (16259330318970,16270699171927), powerIntervalFromScaled (760269515058698209/500000000000000000:ℚ) (18412022064746,18428190678307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (37915377367145,38147888031501), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38606035813188,38845998419295)⟩,⟨powerIntervalFromScaled (824107809468806227/500000000000000000:ℚ) (20706523402844,20728207301468), powerIntervalFromScaled (888927719785448209/500000000000000000:ℚ) (23120882707880,23148765824190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (40364148069205,40623336273721), powerIntervalFromScaled (24577526137/12848736000:ℚ) (41120417786011,41387986244616)⟩,⟨powerIntervalFromScaled (946546344571806227/500000000000000000:ℚ) (25335785867298,25369677222746), powerIntervalFromScaled (1016027111051498209/500000000000000000:ℚ) (28089565064594,28131313682257)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (36060050088298,36272834324760), powerIntervalFromScaled (49576914721/27410636800:ℚ) (36395325590910,36611642470231)⟩,⟨powerIntervalFromScaled (1444446901705786627/1000000000000000000:ℚ) (17085381410318,17098546270216), powerIntervalFromScaled (1518329609269048127/1000000000000000000:ℚ) (18373065128680,18389143522961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38606035813188,38845998419295), powerIntervalFromScaled (767194176623/411159552000:ℚ) (38953896984090,39197634639516)⟩,⟨powerIntervalFromScaled (1699045474194786627/1000000000000000000:ℚ) (21643198487005,21667241693977), powerIntervalFromScaled (1776928826197548127/1000000000000000000:ℚ) (23103331726276,23131168417820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (41120417786011,41387986244616), powerIntervalFromScaled (49363442711/25697472000:ℚ) (41501403634791,41773218323250)⟩,⟨powerIntervalFromScaled (1950483671477086627/1000000000000000000:ℚ) (26462288266303,26499344173878), powerIntervalFromScaled (2034487194570948127/1000000000000000000:ℚ) (28138566878866,28180458956310)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (36395325590910,36611642470231), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133)⟩,⟨powerIntervalFromScaled (364890668266529879/250000000000000000:ℚ) (17346437848788,17360182404355), powerIntervalFromScaled (1534070057667463867/1000000000000000000:ℚ) (18651167065409,18667892101944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (38953896984090,39197634639516), powerIntervalFromScaled (192586128451/102789888000:ℚ) (39303447789633,39550993340281)⟩,⟨powerIntervalFromScaled (428854953096029879/250000000000000000:ℚ) (21947693118408,21972516002484), powerIntervalFromScaled (1793953098982263867/1000000000000000000:ℚ) (23426454084712,23455148545291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (41501403634791,41773218323250), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41884292076510,42160390544263)⟩,⟨powerIntervalFromScaled (492542619363554879/250000000000000000:ℚ) (26852234497482,26890402101142), powerIntervalFromScaled (2054892819380463867/1000000000000000000:ℚ) (28550602769970,28593705988464)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133), powerIntervalFromScaled (749954395177/411159552000:ℚ) (37070918424055,37294397071345)⟩,⟨powerIntervalFromScaled (1474670416769063511/1000000000000000000:ℚ) (17608592121411,17622924508459), powerIntervalFromScaled (1549803853248271391/1000000000000000000:ℚ) (18930456670396,18947837125978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (39303447789633,39550993340281), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39654689476591,39906075863242)⟩,⟨powerIntervalFromScaled (1731787068082063511/1000000000000000000:ℚ) (22253385272253,22278997026118), powerIntervalFromScaled (1810971732437971391/1000000000000000000:ℚ) (23750871934835,23780434068210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41884292076510,42160390544263), powerIntervalFromScaled (9956044717/5139494400:ℚ) (42269084554417,42549504461184)⟩,⟨powerIntervalFromScaled (1989871496769763511/1000000000000000000:ℚ) (27244247506759,27283540930043), powerIntervalFromScaled (2075314592232171391/1000000000000000000:ℚ) (28964839535179,29009169008943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (37070918424055,37294397071345), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052)⟩,⟨powerIntervalFromScaled (744885003000200849/500000000000000000:ℚ) (17871833149394,17886761464845), powerIntervalFromScaled (1565530859035669141/1000000000000000000:ℚ) (19210922628943,19228967240979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39654689476591,39906075863242), powerIntervalFromScaled (388322594083/205579776000:ℚ) (40007623287565,40262883545613)⟩,⟨powerIntervalFromScaled (874073555627000849/500000000000000000:ℚ) (22560263943632,22586673718682), powerIntervalFromScaled (1827984586191769141/1000000000000000000:ℚ) (24076574016811,24107013685007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (42269084554417,42549504461184), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42655782506794,42940561622260)⟩,⟨powerIntervalFromScaled (1004793309518300849/500000000000000000:ℚ) (27638319307828,27678752662101), powerIntervalFromScaled (2095752393856469141/1000000000000000000:ℚ) (29381269124645,29426839957203)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37753242198905,37984011901778)⟩,⟨powerIntervalFromScaled (300972263033957951/200000000000000000:ℚ) (18136149965488,18151682267392), powerIntervalFromScaled (1581250939372888829/1000000000000000000:ℚ) (19492553736199,19511271202702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (40007623287565,40262883545613), powerIntervalFromScaled (779795525347/411159552000:ℚ) (40362250461012,40621417720204)⟩,⟨powerIntervalFromScaled (352899962622677951/200000000000000000:ℚ) (22868318226868,22895535133231), powerIntervalFromScaled (1844991521215488829/1000000000000000000:ℚ) (24403549168953,24434876192266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42655782506794,42940561622260), powerIntervalFromScaled (50197004459/25697472000:ℚ) (43044387366996,43333563570499)⟩,⟨powerIntervalFromScaled (405863147007257951/200000000000000000:ℚ) (28034442005973,28076029390398), powerIntervalFromScaled (2116206106244988829/1000000000000000000:ℚ) (29799883578970,29846710863106)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37753242198905,37984011901778), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (759972109945137231/500000000000000000:ℚ) (18401531711375,18417676018922), powerIntervalFromScaled (1596963959900207491/1000000000000000000:ℚ) (19775338894624,19794737874212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (40362250461012,40621417720204), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (890422523050487231/500000000000000000:ℚ) (23177537313409,23205570419965), powerIntervalFromScaled (1861992399802407491/1000000000000000000:ℚ) (24731786325655,24764010482645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (43044387366996,43333563570499), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1024529368349687231/500000000000000000:ℚ) (28432607795986,28475363297497), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T5Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T5Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (739617643/2141456000:ℚ) (974704237354,985121671239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655)⟩,⟨powerIntervalFromScaled (179455661708510057/500000000000000000:ℚ) (2243121665591,2247941216763), powerIntervalFromScaled (635976461257797333/1000000000000000000:ℚ) (5167451178461,5172352240228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1370714200667,1383208960929)⟩,⟨powerIntervalFromScaled (193527326194810057/500000000000000000:ℚ) (2504246140690,2509229946008), powerIntervalFromScaled (659280804670297333/1000000000000000000:ℚ) (5445969642936,5450723973181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (974704237354,985121671239), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1832854418566,1847109675806)⟩,⟨powerIntervalFromScaled (170332290450960057/500000000000000000:ℚ) (2078729956735,2083423981253), powerIntervalFromScaled (627347685074597333/1000000000000000000:ℚ) (5065498589450,5070448035472)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605)⟩,⟨powerIntervalFromScaled (254231362235458537/500000000000000000:ℚ) (3728340747408,3733626450193), powerIntervalFromScaled (64273064823183311/100000000000000000:ℚ) (5247699066121,5252560010753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1370714200667,1383208960929), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1836902440929,1851170533831)⟩,⟨powerIntervalFromScaled (268901543074158537/500000000000000000:ℚ) (4046280554856,4051540888180), powerIntervalFromScaled (67075995718663311/100000000000000000:ℚ) (5584840381312,5589513845391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1832854418566,1847109675806), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2373367516783,2389005825245)⟩,⟨powerIntervalFromScaled (242009778503458537/500000000000000000:ℚ) (3469801349587,3475079105443), powerIntervalFromScaled (62454593539673311/100000000000000000:ℚ) (5032532425573,5037496889266)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2393676621219,2409355004886)⟩,⟨powerIntervalFromScaled (565050220403895661/1000000000000000000:ℚ) (4348760710236,4353963538268), powerIntervalFromScaled (632517566684733969/1000000000000000000:ℚ) (5126506197259,5131427040662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1836902440929,1851170533831), powerIntervalFromScaled (25190762251/51394944000:ℚ) (2097987020494,2113000442107)⟩,⟨powerIntervalFromScaled (594685676681795661/1000000000000000000:ℚ) (4685431839895,4690535206493), powerIntervalFromScaled (661775449390733969/1000000000000000000:ℚ) (5476055376372,5480792614141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2373367516783,2389005825245), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2672257247088,2688408487128)⟩,⟨powerIntervalFromScaled (537144872179695661/1000000000000000000:ℚ) (4039058704782,4044320023587), powerIntervalFromScaled (608128941805333969/1000000000000000000:ℚ) (4840732887208,4845778511294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2393676621219,2409355004886), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627)⟩,⟨powerIntervalFromScaled (574585358610704321/1000000000000000000:ℚ) (4456221160457,4461396174274), powerIntervalFromScaled (641187461410502759/1000000000000000000:ℚ) (5229329888405,5234200172481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25190762251/51394944000:ℚ) (2097987020494,2113000442107), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (604307592992104321/1000000000000000000:ℚ) (4796425547946,4801488385268), powerIntervalFromScaled (670756421483002759/1000000000000000000:ℚ) (5584797438588,5589470928446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2672257247088,2688408487128), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (542971651286604321/1000000000000000000:ℚ) (4103130219969,4108382152105), powerIntervalFromScaled (613329398823602759/1000000000000000000:ℚ) (4901235935213,4906257114970)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718)⟩,⟨powerIntervalFromScaled (72487655957036771/125000000000000000:ℚ) (4516487908796,4521645689620), powerIntervalFromScaled (161413691528389257/250000000000000000:ℚ) (5282561522271,5287404488275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2677225231200,2693383654882)⟩,⟨powerIntervalFromScaled (76187224879986771/125000000000000000:ℚ) (4856635492953,4861674796701), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3328295152644,3345056579306)⟩,⟨powerIntervalFromScaled (68041313324686771/125000000000000000:ℚ) (4118117785224,4123367313503), powerIntervalFromScaled (153519628239764257/250000000000000000:ℚ) (4909970717054,4914988278932)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3128320790575,3144964848522)⟩,⟨powerIntervalFromScaled (298500234372099461/500000000000000000:ℚ) (4712059440607,4717153424933), powerIntervalFromScaled (631198148145619179/1000000000000000000:ℚ) (5110914471276,5115842724276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2677225231200,2693383654882), powerIntervalFromScaled (19265864309/34263296000:ℚ) (2834072763334,2850436711366)⟩,⟨powerIntervalFromScaled (313226641229899461/500000000000000000:ℚ) (5054967446339,5059921723370), powerIntervalFromScaled (660759281313919179/1000000000000000000:ℚ) (5463793968684,5468538201184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3328295152644,3345056579306), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3504578221262,3521397459230)⟩,⟨powerIntervalFromScaled (279678603836699461/500000000000000000:ℚ) (4284995372424,4290212908766), powerIntervalFromScaled (595652289169519179/1000000000000000000:ℚ) (4696545241335,4701644718450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3128320790575,3144964848522), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216)⟩,⟨powerIntervalFromScaled (596412266030999567/1000000000000000000:ℚ) (4705288709470,4710385099999), powerIntervalFromScaled (315192701668515701/500000000000000000:ℚ) (5101317605506,5106250385260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19265864309/34263296000:ℚ) (2834072763334,2850436711366), powerIntervalFromScaled (14820201653/25697472000:ℚ) (2995784214626,3012318513494)⟩,⟨powerIntervalFromScaled (625666788603199567/1000000000000000000:ℚ) (5045712571867,5050671068443), powerIntervalFromScaled (329905103030565701/500000000000000000:ℚ) (5452349933481,5457100658803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3504578221262,3521397459230), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3685815657514,3702652111897)⟩,⟨powerIntervalFromScaled (556633428762899567/1000000000000000000:ℚ) (4254592273246,4259816344096), powerIntervalFromScaled (296379830134165701/500000000000000000:ℚ) (4663312618117,4668423613343)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3452257016383,3469063416880)⟩,⟨powerIntervalFromScaled (118955965024327449/200000000000000000:ℚ) (4686513925623,4691616915173), powerIntervalFromScaled (628527826407974511/1000000000000000000:ℚ) (5079404704655,5084347723315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (2995784214626,3012318513494), powerIntervalFromScaled (60764020297/102789888000:ℚ) (3162383059975,3179051137041)⟩,⟨powerIntervalFromScaled (124756210621107449/200000000000000000:ℚ) (5023544377371,5028512881865), powerIntervalFromScaled (657761542512474511/1000000000000000000:ℚ) (5427672704170,5432437312820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3685815657514,3702652111897), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3872029183226,3888840944931)⟩,⟨powerIntervalFromScaled (110560414463307449/200000000000000000:ℚ) (4211941703809,4217174415320), powerIntervalFromScaled (588758398223674511/1000000000000000000:ℚ) (4617465738189,4622592065001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3452257016383,3469063416880), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313)⟩,⟨powerIntervalFromScaled (592105288259745551/1000000000000000000:ℚ) (4655805016278,4660918566579), powerIntervalFromScaled (39101735673767401/62500000000000000:ℚ) (5045253578031,5050212283242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60764020297/102789888000:ℚ) (3162383059975,3179051137041), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3333892303159,3350656209332)⟩,⟨powerIntervalFromScaled (620797780957845551/1000000000000000000:ℚ) (4988536602738,4993520625442), powerIntervalFromScaled (40913447901317401/62500000000000000:ℚ) (5389841576740,5394627156173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3872029183226,3888840944931), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4063240123321,4079983988503)⟩,⟨powerIntervalFromScaled (547865003040745551/1000000000000000000:ℚ) (4157182064658,4162424960066), powerIntervalFromScaled (36478159630998651/62500000000000000:ℚ) (4559146956938,4564291840926)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031)⟩,⟨powerIntervalFromScaled (142667627260296751/250000000000000000:ℚ) (4412001251081,4417188166046), powerIntervalFromScaled (9906195440914327/15625000000000000:ℚ) (5144000767172,5148913215682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3333892303159,3350656209332), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3691731764920,3708568084262)⟩,⟨powerIntervalFromScaled (149644379879521751/250000000000000000:ℚ) (4730227783365,4735315242014), powerIntervalFromScaled (20708808913406779/31250000000000000:ℚ) (5487000010641,5491730971571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4063240123321,4079983988503), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4460737655958,4477211030686)⟩,⟨powerIntervalFromScaled (130428306218921751/250000000000000000:ℚ) (3870913141446,3876192093137), powerIntervalFromScaled (18429596975400529/31250000000000000:ℚ) (4628781169415,4633903772736)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041)⟩,⟨powerIntervalFromScaled (111851421925978207/200000000000000000:ℚ) (4283876863360,4289094645602), powerIntervalFromScaled (621821316607057037/1000000000000000000:ℚ) (5000538799897,5005517541877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3691731764920,3708568084262), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4069477958098,4086218905769)⟩,⟨powerIntervalFromScaled (117230383331418207/200000000000000000:ℚ) (4587677124171,4592813062740), powerIntervalFromScaled (649733766976257037/1000000000000000000:ℚ) (5331314006060,5336131277061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4460737655958,4477211030686), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4878471495575,4894486484166)⟩,⟨powerIntervalFromScaled (101065031763478207/200000000000000000:ℚ) (3694828454112,3700114618327), powerIntervalFromScaled (572833177872457037/1000000000000000000:ℚ) (4436412382601,4441592805924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992)⟩,⟨powerIntervalFromScaled (543709571780233409/1000000000000000000:ℚ) (4111267020339,4116517657147), powerIntervalFromScaled (605540790809816351/1000000000000000000:ℚ) (4810710085256,4815767436998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4069477958098,4086218905769), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4467299890443,4483767402103)⟩,⟨powerIntervalFromScaled (569362349269133409/1000000000000000000:ℚ) (4397255967703,4402446710013), powerIntervalFromScaled (632452252996716351/1000000000000000000:ℚ) (5125734026337,5130655238300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4878471495575,4894486484166), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5316599452766,5331958435650)⟩,⟨powerIntervalFromScaled (484543245914433409/1000000000000000000:ℚ) (3475278989020,3480557193068), powerIntervalFromScaled (551552899249016351/1000000000000000000:ℚ) (4198065179836,4203300569241)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803)⟩,⟨powerIntervalFromScaled (240991534579320491/500000000000000000:ℚ) (3448526106512,3453802003624), powerIntervalFromScaled (601120938506085881/1000000000000000000:ℚ) (4759575404686,4764652110889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4467299890443,4483767402103), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (252225308686570491/500000000000000000:ℚ) (3685504461862,3690790677018), powerIntervalFromScaled (626800049293785881/1000000000000000000:ℚ) (5059049634154,5064002042275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5316599452766,5331958435650), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325)⟩,⟨powerIntervalFromScaled (205780525553220491/500000000000000000:ℚ) (2738856339444,2743954184434), powerIntervalFromScaled (541870093061485881/1000000000000000000:ℚ) (4090993145254,4096246966474)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (286400154412912769/500000000000000000:ℚ) (4436041056255,4441221579773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (297654092624762769/500000000000000000:ℚ) (4692588037799,4697688904194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251112795010462769/500000000000000000:ℚ) (3661815592277,3667101784311)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3557471405557/10000000000000:ℚ) (2214333272810,2219132129405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (987153071411/2500000000000:ℚ) (2578263421106,2583286481004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16805508080725,16845574584569)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5568674584569/10000000000000:ℚ) (4257201862335,4262425384514)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557), powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964)⟩,⟨powerIntervalFromScaled (44032413747438207/200000000000000000:ℚ) (1099634178873,1103125480638), powerIntervalFromScaled (611288145234485881/1000000000000000000:ℚ) (4877459454372,4882490368860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18530981832868,18583491877227)⟩,⟨powerIntervalFromScaled (51805036956358207/200000000000000000:ℚ) (1393903839309,1397853387773), powerIntervalFromScaled (676499226060785881/1000000000000000000:ℚ) (5654683074863,5659313987964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16805508080725,16845574584569), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20318351341022,20384534491689)⟩,⟨powerIntervalFromScaled (83988923061298207/200000000000000000:ℚ) (2820618293696,2825748964890), powerIntervalFromScaled (856603487506985881/1000000000000000000:ℚ) (7978934531304,7981521730914)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19539962849563,19600098153253)⟩,⟨powerIntervalFromScaled (94933841946267449/200000000000000000:ℚ) (3372458344143,3377726045460), powerIntervalFromScaled (21896904089694279/31250000000000000:ℚ) (5952181041915,5956617021787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18530981832868,18583491877227), powerIntervalFromScaled (11861731081/8565824000:ℚ) (20333215381207,20399515379543)⟩,⟨powerIntervalFromScaled (107880870019287449/200000000000000000:ℚ) (4063866372715,4069124228979), powerIntervalFromScaled (24395082921850529/31250000000000000:ℚ) (6968165533721,6971780859175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20318351341022,20384534491689), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22210717550010,22292168954043)⟩,⟨powerIntervalFromScaled (143628260182367449/200000000000000000:ℚ) (6169516705039,6173796725034), powerIntervalFromScaled (30309625342163029/31250000000000000:ℚ) (9564089709658,9564701814283)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19539962849563,19600098153253), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388)⟩,⟨powerIntervalFromScaled (72181556185549271/125000000000000000:ℚ) (4488694022548,4493859895273), powerIntervalFromScaled (411408458716665701/500000000000000000:ℚ) (7524046569779,7527120699572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11861731081/8565824000:ℚ) (20333215381207,20399515379543), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (82097212831099271/125000000000000000:ℚ) (5415834354582,5420605566344), powerIntervalFromScaled (459313537633165701/500000000000000000:ℚ) (8835489939028,8837060839210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22210717550010,22292168954043), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241)⟩,⟨powerIntervalFromScaled (105565989941136771/125000000000000000:ℚ) (7815391068089,7818157728157), powerIntervalFromScaled (558562455709315701/500000000000000000:ℚ) (11750761177373,11753487593947)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22174050555163,22255198819584)⟩,⟨powerIntervalFromScaled (715893108651304321/1000000000000000000:ℚ) (6141363153123,6145664003811), powerIntervalFromScaled (850695005490802759/1000000000000000000:ℚ) (7898780910390,7901456671602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (25206675847/17131648000:ℚ) (23207150897973,23296945863229)⟩,⟨powerIntervalFromScaled (810926452060604321/1000000000000000000:ℚ) (7365968318008,7369202541928), powerIntervalFromScaled (954869709855302759/1000000000000000000:ℚ) (9348548180316,9349452500126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241), powerIntervalFromScaled (4621328501/3023232000:ℚ) (25221092550666,25328347119231)⟩,⟨powerIntervalFromScaled (1007756456042004321/1000000000000000000:ℚ) (10113181965569,10113345637873), powerIntervalFromScaled (1158009835455502759/1000000000000000000:ℚ) (12382393426417,12386198905471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22174050555163,22255198819584), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298)⟩,⟨powerIntervalFromScaled (768010776408795661/1000000000000000000:ℚ) (6804300934604,6808063873121), powerIntervalFromScaled (908192969413433969/1000000000000000000:ℚ) (8689480122661,8691233018320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25206675847/17131648000:ℚ) (23207150897973,23296945863229), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24210952664206,24309353047739)⟩,⟨powerIntervalFromScaled (871320810689795661/1000000000000000000:ℚ) (8179689954071,8182050295741), powerIntervalFromScaled (1021020998257533969/1000000000000000000:ℚ) (10307660257989,10308109413901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (25221092550666,25328347119231), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26270694292077,26387347235941)⟩,⟨powerIntervalFromScaled (1072714975959095661/1000000000000000000:ℚ) (11076540389145,11078169040007), powerIntervalFromScaled (1228820417077733969/1000000000000000000:ℚ) (13500526642768,13506354734095)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298), powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202)⟩,⟨powerIntervalFromScaled (819587478826256299/1000000000000000000:ℚ) (7481008328316,7484126521408), powerIntervalFromScaled (96520024597353311/100000000000000000:ℚ) (9496448040382,9497152606023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24210952664206,24309353047739), powerIntervalFromScaled (78586454911/51394944000:ℚ) (25237801227638,25345203847948)⟩,⟨powerIntervalFromScaled (931457728637556299/1000000000000000000:ℚ) (9016081042214,9017422061996), powerIntervalFromScaled (108697176204813311/100000000000000000:ℚ) (11291620694998,11293593285322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26270694292077,26387347235941), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27343498736742,27469958400656)⟩,⟨powerIntervalFromScaled (1137431891424656299/1000000000000000000:ℚ) (12063188483978,12066442688707), powerIntervalFromScaled (129944721731893311/100000000000000000:ℚ) (14645467165338,14653504681492)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674)⟩,⟨powerIntervalFromScaled (435302491947508537/500000000000000000:ℚ) (8169889290531,8172260872667), powerIntervalFromScaled (102169617872805211/100000000000000000:ℚ) (10317590444777,10318054320314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (25237801227638,25345203847948), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26287775772121,26404583293992)⟩,⟨powerIntervalFromScaled (495660131147608537/500000000000000000:ℚ) (9873639764616,9873820057620), powerIntervalFromScaled (115270270355985211/100000000000000000:ℚ) (12299819342669,12303481065368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27343498736742,27469958400656), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28439582695272,28576263125668)⟩,⟨powerIntervalFromScaled (600945006602808537/500000000000000000:ℚ) (13071717038756,13076753046303), powerIntervalFromScaled (136987068672745211/100000000000000000:ℚ) (15815769837536,15826199065972)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25476263658002,25585784801736)⟩,⟨powerIntervalFromScaled (944085505447761121/1000000000000000000:ℚ) (9194934444602,9196042682588), powerIntervalFromScaled (1028016588983597333/1000000000000000000:ℚ) (10410692790069,10411295339907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26287775772121,26404583293992), powerIntervalFromScaled (161622550877/102789888000:ℚ) (26821459698507,26943122477121)⟩,⟨powerIntervalFromScaled (1073931889378761121/1000000000000000000:ℚ) (11094848287191,11096505982014), powerIntervalFromScaled (1163750356522097333/1000000000000000000:ℚ) (12471905381968,12475867591609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28439582695272,28576263125668), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28996378183489,29138326027211)⟩,⟨powerIntervalFromScaled (1289112581693861121/1000000000000000000:ℚ) (14476112999837,14483815328206), powerIntervalFromScaled (1383270711531097333/1000000000000000000:ℚ) (16041625022536,16052530486546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25476263658002,25585784801736), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786)⟩,⟨powerIntervalFromScaled (969741187752359881/1000000000000000000:ℚ) (9561690197101,9562305593442), powerIntervalFromScaled (527637689086137959/500000000000000000:ℚ) (10815214136521,10816433001019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161622550877/102789888000:ℚ) (26821459698507,26943122477121), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27360954265230,27487575125737)⟩,⟨powerIntervalFromScaled (1104260791802859881/1000000000000000000:ℚ) (11554178519288,11556578958960), powerIntervalFromScaled (597904883533687959/500000000000000000:ℚ) (12975504144551,12980365190968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28996378183489,29138326027211), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29559021840735,29706342716077)⟩,⟨powerIntervalFromScaled (1321752640301059881/1000000000000000000:ℚ) (15013083723233,15021858497655), powerIntervalFromScaled (708843263050687959/500000000000000000:ℚ) (16626273501774,16638432877243)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26465447599560,26583865993989)⟩,⟨powerIntervalFromScaled (995249446979873317/1000000000000000000:ℚ) (9930778511456,9930877563320), powerIntervalFromScaled (1082393715962860869/1000000000000000000:ℚ) (11222414238025,11224275509531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27360954265230,27487575125737), powerIntervalFromScaled (54862992749/34263296000:ℚ) (27906269034872,28037951512762)⟩,⟨powerIntervalFromScaled (1134514253725373317/1000000000000000000:ℚ) (12018142081882,12021319462752), powerIntervalFromScaled (1227802267840160869/1000000000000000000:ℚ) (13484236003565,13490033640767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29559021840735,29706342716077), powerIntervalFromScaled (170474092199/102789888000:ℚ) (30127522954431,30280323173138)⟩,⟨powerIntervalFromScaled (1354321011275873317/1000000000000000000:ℚ) (15554944755356,15564829798365), powerIntervalFromScaled (1452039433877760869/1000000000000000000:ℚ) (17216352875993,17229807854871)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26465447599560,26583865993989), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562)⟩,⟨powerIntervalFromScaled (1020608301146974001/1000000000000000000:ℚ) (10301592009793,10302032177455), powerIntervalFromScaled (554684717432623523/500000000000000000:ℚ) (11632121613050,11634650727503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54862992749/34263296000:ℚ) (27906269034872,28037951512762), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28457413498969,28594261835729)⟩,⟨powerIntervalFromScaled (1164690444678174001/1000000000000000000:ℚ) (12486583426742,12490571425339), powerIntervalFromScaled (629862926440973523/500000000000000000:ℚ) (13997941993228,14004713440137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (30127522954431,30280323173138), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30701890745388,30860277308563)⟩,⟨powerIntervalFromScaled (1386815836634074001/1000000000000000000:ℚ) (16101545220281,16112577803095), powerIntervalFromScaled (743163700082673523/500000000000000000:ℚ) (17811708236641,17826499945133)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721)⟩,⟨powerIntervalFromScaled (1045815815179184909/1000000000000000000:ℚ) (10674286628004,10675288264478), powerIntervalFromScaled (284050104800205251/250000000000000000:ℚ) (12044168921800,12047390660233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28457413498969,28594261835729), powerIntervalFromScaled (167555405617/102789888000:ℚ) (29014397079179,29156516218000)⟩,⟨powerIntervalFromScaled (1194787579742184909/1000000000000000000:ℚ) (12959351098724,12964182871717), powerIntervalFromScaled (322894641657180251/250000000000000000:ℚ) (14516467100455,14524249040321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30701890745388,30860277308563), powerIntervalFromScaled (57813506523/34263296000:ℚ) (31282134368866,31446214962918)⟩,⟨powerIntervalFromScaled (1419235304384084909/1000000000000000000:ℚ) (16652737704500,16664954547325), powerIntervalFromScaled (380137110280130251/250000000000000000:ℚ) (18412188056691,18428357054922)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27730660920644,27860707969785)⟩,⟨powerIntervalFromScaled (541897181696489109/500000000000000000:ℚ) (11243573703330,11245468944843), powerIntervalFromScaled (284239206900211213/250000000000000000:ℚ) (12055850211680,12059091884894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (29014397079179,29156516218000), powerIntervalFromScaled (336594024919/205579776000:ℚ) (29295081463263,29439875574940)⟩,⟨powerIntervalFromScaled (618864091027989109/500000000000000000:ℚ) (13643315674048,13649411906940), powerIntervalFromScaled (323718397029086213/250000000000000000:ℚ) (14570442726869,14578331403690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (31282134368866,31446214962918), powerIntervalFromScaled (348364252823/205579776000:ℚ) (31574462461148,31741430666107)⟩,⟨powerIntervalFromScaled (732250955512339109/500000000000000000:ℚ) (17432009375765,17445945185777), powerIntervalFromScaled (381257274308261213/250000000000000000:ℚ) (18491271441687,18507623953060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27730660920644,27860707969785), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611)⟩,⟨powerIntervalFromScaled (274107575413154767/250000000000000000:ℚ) (11435027340492,11437232541251), powerIntervalFromScaled (575056339482968197/500000000000000000:ℚ) (12259583885657,12263175849940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (336594024919/205579776000:ℚ) (29295081463263,29439875574940), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29577229128405,29724724709964)⟩,⟨powerIntervalFromScaled (313218088978629767/250000000000000000:ℚ) (13887150445943,13893709538171), powerIntervalFromScaled (655293288900618197/500000000000000000:ℚ) (14828698293355,14837101639758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (31574462461148,31741430666107), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31868262915598,32038145908255)⟩,⟨powerIntervalFromScaled (370202613925754767/250000000000000000:ℚ) (17715487688770,17730061388171), powerIntervalFromScaled (770964348815168197/500000000000000000:ℚ) (18790502620739,18807553893167)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611), powerIntervalFromScaled (132403458431/82231910400:ℚ) (28245710891658,28380569048010)⟩,⟨powerIntervalFromScaled (1109027567802433217/1000000000000000000:ℚ) (11626900585216,11629421056810), powerIntervalFromScaled (1163230972130642107/1000000000000000000:ℚ) (12463798307091,12467746283470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29577229128405,29724724709964), powerIntervalFromScaled (339560452289/205579776000:ℚ) (29860841233155,30011064868161)⟩,⟨powerIntervalFromScaled (1267996021147033217/1000000000000000000:ℚ) (14132001850972,14139031939381), powerIntervalFromScaled (1326280554145742107/1000000000000000000:ℚ) (15088056530105,15096983265961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31868262915598,32038145908255), powerIntervalFromScaled (117110226731/68526592000:ℚ) (32163536858639,32336361900334)⟩,⟨powerIntervalFromScaled (1497099399866333217/1000000000000000000:ℚ) (18000051922171,18015272529917), powerIntervalFromScaled (1558810257363042107/1000000000000000000:ℚ) (19090913268970,19108672965795)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (28245710891658,28380569048010), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215)⟩,⟨powerIntervalFromScaled (560792967239486927/500000000000000000:ℚ) (11819174516176,11822015492177), powerIntervalFromScaled (1176311462153897131/1000000000000000000:ℚ) (12668474031553,12672783660619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339560452289/205579776000:ℚ) (29860841233155,30011064868161), powerIntervalFromScaled (170521832987/102789888000:ℚ) (30145918931905,30298897290202)⟩,⟨powerIntervalFromScaled (641549484314336927/500000000000000000:ℚ) (14377852270788,14385361426860), powerIntervalFromScaled (1341955291752597131/1000000000000000000:ℚ) (15348499439292,15357958217936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (32163536858639,32336361900334), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32460285412785,32636079849169)⟩,⟨powerIntervalFromScaled (756684265588536927/500000000000000000:ℚ) (18285684756509,18301561222412), powerIntervalFromScaled (1575673547649297131/1000000000000000000:ℚ) (19392485658124,19410963372395)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28765895240030,28905656601907)⟩,⟨powerIntervalFromScaled (283526294208687467/250000000000000000:ℚ) (12011830428572,12014997064712), powerIntervalFromScaled (1189353906802806491/1000000000000000000:ℚ) (12873591828191,12878268670234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (30145918931905,30298897290202), powerIntervalFromScaled (114175626553/68526592000:ℚ) (30432463374919,30588223212376)⟩,⟨powerIntervalFromScaled (324545247917962467/250000000000000000:ℚ) (14624684290926,14632680520820), powerIntervalFromScaled (1357610567849706491/1000000000000000000:ℚ) (15610009223742,15620008631976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32460285412785,32636079849169), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32758509696672,32937300957461)⟩,⟨powerIntervalFromScaled (382404409939962467/250000000000000000:ℚ) (18572369049785,18588910254561), powerIntervalFromScaled (1592518342358206491/1000000000000000000:ℚ) (19695202235289,19714407489776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28765895240030,28905656601907), powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239)⟩,⟨powerIntervalFromScaled (573292536242760057/500000000000000000:ℚ) (12204849828783,12208347203132), powerIntervalFromScaled (1202358066495728603/1000000000000000000:ℚ) (13079132674540,13084182209708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114175626553/68526592000:ℚ) (30432463374919,30588223212376), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30720475708366,30879043866623)⟩,⟨powerIntervalFromScaled (656620942987210057/500000000000000000:ℚ) (14872480695339,14880971939933), powerIntervalFromScaled (1373246162234128603/1000000000000000000:ℚ) (15872568281626,15883116839740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32758509696672,32937300957461), powerIntervalFromScaled (3706045013/2141456000:ℚ) (33058210825084,33240026423825)⟩,⟨powerIntervalFromScaled (772923259074860057/500000000000000000:ℚ) (18860087833217,18877302588540), powerIntervalFromScaled (1609344417954328603/1000000000000000000:ℚ) (19999045618767,20018987865985)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29291221708082,29435978950868)⟩,⟨powerIntervalFromScaled (1159025401459589831/1000000000000000000:ℚ) (12398214429247,12402047542397), powerIntervalFromScaled (1215323704248301391/1000000000000000000:ℚ) (13285077751583,13290505380027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30720475708366,30879043866623), powerIntervalFromScaled (345493307029/205579776000:ℚ) (31009957074353,31171360480573)⟩,⟨powerIntervalFromScaled (1328281449569089831/1000000000000000000:ℚ) (15121224461145,15130218596089), powerIntervalFromScaled (1388861857218801391/1000000000000000000:ℚ) (16136159201404,16147265363188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (33058210825084,33240026423825), powerIntervalFromScaled (357263534933/205579776000:ℚ) (33359389908985,33544257442819)⟩,⟨powerIntervalFromScaled (1562054961240889831/1000000000000000000:ℚ) (19148824307145,19166721355705), powerIntervalFromScaled (1626151553443401391/1000000000000000000:ℚ) (20303998594105,20324687216338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29291221708082,29435978950868), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977)⟩,⟨powerIntervalFromScaled (1171425946148075209/1000000000000000000:ℚ) (12591906143542,12596079918788), powerIntervalFromScaled (30706264640472987/25000000000000000:ℚ) (13491408438957,13497219480996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345493307029/205579776000:ℚ) (31009957074353,31171360480573), powerIntervalFromScaled (57829420119/34263296000:ℚ) (31300908610955,31465174277573)⟩,⟨powerIntervalFromScaled (1343299482775175209/1000000000000000000:ℚ) (15370898753611,15380403589375), powerIntervalFromScaled (35111435939462987/25000000000000000:ℚ) (16400764756924,16412436909695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (33359389908985,33544257442819), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33662048055549,33849995204972)⟩,⟨powerIntervalFromScaled (1578242766238375209/1000000000000000000:ℚ) (19438561837106,19457149852666), powerIntervalFromScaled (41073488257960487/25000000000000000:ℚ) (20610044110230,20631488419558)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300)⟩,⟨powerIntervalFromScaled (578020747684483/488281250000000:ℚ) (12785907081680,12790426365216), powerIntervalFromScaled (124113847865778169/100000000000000000:ℚ) (13698106310395,13704306006678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (31300908610955,31465174277573), powerIntervalFromScaled (348459734399/205579776000:ℚ) (31593331452250,31760486476725)⟩,⟨powerIntervalFromScaled (5305842922466489/3906250000000000:ℚ) (15621486921328,15631510203258), powerIntervalFromScaled (142003269050028169/100000000000000000:ℚ) (16666367902763,16678614367392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33662048055549,33849995204972), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33966186368187,34157240896818)⟩,⟨powerIntervalFromScaled (24912652072044081/15625000000000000:ℚ) (19729283950049,19748571537511), powerIntervalFromScaled (165970813250958169/100000000000000000:ℚ) (20917165275776,20939374514109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300), powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154)⟩,⟨powerIntervalFromScaled (598053411882217077/500000000000000000:ℚ) (12980199545571,12985069106685), powerIntervalFromScaled (313496788464216017/250000000000000000:ℚ) (13905153129333,13911746641005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348459734399/205579776000:ℚ) (31593331452250,31760486476725), powerIntervalFromScaled (87485737021/51394944000:ℚ) (31887226728344,32057298292917)⟩,⟨powerIntervalFromScaled (686635085225167077/500000000000000000:ℚ) (15872972491581,15883521899963), powerIntervalFromScaled (358896851383291017/250000000000000000:ℚ) (16932951769724,16945780800664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33966186368187,34157240896818), powerIntervalFromScaled (90428293997/51394944000:ℚ) (34271805946574,34465995700922)⟩,⟨powerIntervalFromScaled (805277831022017077/500000000000000000:ℚ) (20020974330680,20040970026146), powerIntervalFromScaled (419114286583416017/250000000000000000:ℚ) (21225345355500,21248328694613)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456)⟩,⟨powerIntervalFromScaled (151048341608403971/125000000000000000:ℚ) (13174766024678,13179990555946), powerIntervalFromScaled (1266796384100535531/1000000000000000000:ℚ) (14112530844672,14119523253548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (31887226728344,32057298292917), powerIntervalFromScaled (117142053923/68526592000:ℚ) (32182595565409,32355610936854)⟩,⟨powerIntervalFromScaled (173527804571678971/125000000000000000:ℚ) (16125339165897,16136422316016), powerIntervalFromScaled (1451121374540335531/1000000000000000000:ℚ) (17200499660512,17213919445836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (34271805946574,34465995700922), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34578907886680,34776260795914)⟩,⟨powerIntervalFromScaled (203335044799553971/125000000000000000:ℚ) (20313616817933,20334329088779), powerIntervalFromScaled (1693186360446335531/1000000000000000000:ℚ) (21534567766855,21558334308427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754)⟩,⟨powerIntervalFromScaled (305156502486476909/250000000000000000:ℚ) (13369589191840,13375173309333), powerIntervalFromScaled (1279565944618926737/1000000000000000000:ℚ) (14320221586728,14327617895469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117142053923/68526592000:ℚ) (32182595565409,32355610936854), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32479439085707,32655425615093)⟩,⟨powerIntervalFromScaled (350788098882201909/250000000000000000:ℚ) (16378570815782,16390195257988), powerIntervalFromScaled (1466634391652826737/1000000000000000000:ℚ) (17468995045590,17483013707027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34578907886680,34776260795914), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34887493280796,35088037356513)⟩,⟨powerIntervalFromScaled (410695906913976909/250000000000000000:ℚ) (20607195401587,20628632646530), powerIntervalFromScaled (1709895565794826737/1000000000000000000:ℚ) (21844816076658,21869374852311)⟩⟩])

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (205/256:ℚ) (6147456038084,6161128868016)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30762446142859,30921424588970)⟩,⟨powerIntervalFromScaled (77514634836393981/62500000000000000:ℚ) (13683570563656,13689742780673), powerIntervalFromScaled (1278594359114190491/1000000000000000000:ℚ) (14304385810545,14311751169533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32479439085707,32655425615093), powerIntervalFromScaled (235767321531/137053184000:ℚ) (32628414201715,32805896592998)⟩,⟨powerIntervalFromScaled (89091847953337731/62500000000000000:ℚ) (16759396801693,16771845869510), powerIntervalFromScaled (1467041559516990491/1000000000000000000:ℚ) (17476059744282,17490094244161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34887493280796,35088037356513), powerIntervalFromScaled (730842420401/411159552000:ℚ) (35042342613449,35244492802454)⟩,⟨powerIntervalFromScaled (104142186672643981/62500000000000000:ℚ) (21037826272903,21060337818628), powerIntervalFromScaled (1710901180462590491/1000000000000000000:ℚ) (21863532173243,21888138945430)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6147456038084,6161128868016), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30762446142859,30921424588970), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250)⟩,⟨powerIntervalFromScaled (623180282051868249/500000000000000000:ℚ) (13782138853481,13788497844874), powerIntervalFromScaled (321227810691576351/250000000000000000:ℚ) (14407442226207,14415009452122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235767321531/137053184000:ℚ) (32628414201715,32805896592998), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32777758407625,32956743530073)⟩,⟨powerIntervalFromScaled (716478684994668249/500000000000000000:ℚ) (16887783914720,16900513812037), powerIntervalFromScaled (368685470762151351/250000000000000000:ℚ) (17609835153136,17624170340913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (730842420401/411159552000:ℚ) (35042342613449,35244492802454), powerIntervalFromScaled (366162817043/205579776000:ℚ) (35197563217560,35401326553561)⟩,⟨powerIntervalFromScaled (837175105581368249/500000000000000000:ℚ) (21186500331950,21209385741118), powerIntervalFromScaled (429800046349351351/250000000000000000:ℚ) (22018181582782,22043185828100)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (207/256:ℚ) (6279564599801,6292920260660)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31034138077151,31195778885852)⟩,⟨powerIntervalFromScaled (62623836091741623/50000000000000000:ℚ) (13880763176128,13887310064573), powerIntervalFromScaled (32280451458944373/25000000000000000:ℚ) (14510565439887,14518335726720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32777758407625,32956743530073), powerIntervalFromScaled (710268391963/411159552000:ℚ) (32927471842634,33107966575986)⟩,⟨powerIntervalFromScaled (72021975794406623/50000000000000000:ℚ) (17016380390541,17029392985374), powerIntervalFromScaled (37060920684279373/25000000000000000:ℚ) (17743836109785,17758473960767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (35197563217560,35401326553561), powerIntervalFromScaled (244602949257/137053184000:ℚ) (35353155228643,35558538755588)⟩,⟨powerIntervalFromScaled (84120999844081623/50000000000000000:ℚ) (21335401705198,21358663056914), powerIntervalFromScaled (43187351133284373/25000000000000000:ℚ) (22173076058433,22198479976445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6279564599801,6292920260660), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31034138077151,31195778885852), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825)⟩,⟨powerIntervalFromScaled (78661412825091933/62500000000000000:ℚ) (13979441426418,13986177325063), powerIntervalFromScaled (1297514778727541031/1000000000000000000:ℚ) (14613753288363,14621727820325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (710268391963/411159552000:ℚ) (32927471842634,33107966575986), powerIntervalFromScaled (14828158451/8565824000:ℚ) (33077554645701,33259565880148)⟩,⟨powerIntervalFromScaled (90494748859360683/62500000000000000:ℚ) (17145184269986,17158481422228), powerIntervalFromScaled (1490126367659841031/1000000000000000000:ℚ) (17878060612056,17893003093307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244602949257/137053184000:ℚ) (35353155228643,35558538755588), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35509118781986,35716129554048)⟩,⟨powerIntervalFromScaled (105655270021916933/62500000000000000:ℚ) (21484528441284,21508167806068), powerIntervalFromScaled (1735782735049841031/1000000000000000000:ℚ) (22328213604107,22354019385672)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (209/256:ℚ) (6413200866128,6426222810109)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31307123623603,31471450568015)⟩,⟨powerIntervalFromScaled (1264678188956618179/1000000000000000000:ℚ) (14078171509717,14085097522192), powerIntervalFromScaled (651900688424989859/500000000000000000:ℚ) (14717003618897,14725183570427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (33077554645701,33259565880148), powerIntervalFromScaled (713234819333/411159552000:ℚ) (33228006955546,33411541591720)⟩,⟨powerIntervalFromScaled (1455386744496918179/1000000000000000000:ℚ) (17274193603570,17287777164996), powerIntervalFromScaled (748905239610239859/500000000000000000:ℚ) (18012506667390,18027755737731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35509118781986,35716129554048), powerIntervalFromScaled (736775275141/411159552000:ℚ) (35665454012655,35874099094219)⟩,⟨powerIntervalFromScaled (1698543158125418179/1000000000000000000:ℚ) (21633878597521,21657898037315), powerIntervalFromScaled (872033114735189859/500000000000000000:ℚ) (22483592232345,22509802059612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6413200866128,6426222810109), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31307123623603,31471450568015), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061)⟩,⟨powerIntervalFromScaled (158845430997495447/125000000000000000:ℚ) (14176951341833,14184068562264), powerIntervalFromScaled (81879864114606973/62500000000000000:ℚ) (14820314289129,14828700824914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713234819333/411159552000:ℚ) (33228006955546,33411541591720), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33378828910655,33563893859612)⟩,⟨powerIntervalFromScaled (182856472646782947/125000000000000000:ℚ) (17403406451390,17417278265665), powerIntervalFromScaled (94093071093050723/62500000000000000:ℚ) (18147172292731,18162729902747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (35665454012655,35874099094219), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35822161055491,36032447521141)⟩,⟨powerIntervalFromScaled (213324560860645447/125000000000000000:ℚ) (21783450239835,21807851808004), powerIntervalFromScaled (109521531477606973/62500000000000000:ℚ) (22639209964225,22665826010642)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (211/256:ℚ) (6548367630672,6561039134145)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061), powerIntervalFromScaled (278719504657/164463820800:ℚ) (31581403717999,31748440641401)⟩,⟨powerIntervalFromScaled (255367671455160499/200000000000000000:ℚ) (14275778848898,14283088361923), powerIntervalFromScaled (1316344098920510239/1000000000000000000:ℚ) (14923683166980,14932277441959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33378828910655,33563893859612), powerIntervalFromScaled (238733748901/137053184000:ℚ) (33530020649273,33716622832482)⟩,⟨powerIntervalFromScaled (294062213789420499/200000000000000000:ℚ) (17532820883014,17546982785694), powerIntervalFromScaled (1513162318028610239/1000000000000000000:ℚ) (18282055514417,18297923606457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35822161055491,36032447521141), powerIntervalFromScaled (739741702511/411159552000:ℚ) (35979240045113,36191174979616)⟩,⟨powerIntervalFromScaled (342928856686140499/200000000000000000:ℚ) (21933241442647,21958027183988), powerIntervalFromScaled (1760617532742010239/1000000000000000000:ℚ) (22795064829270,22822089259587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6548367630672,6561039134145), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (31581403717999,31748440641401), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268)⟩,⟨powerIntervalFromScaled (641451445985997933/500000000000000000:ℚ) (14374651967265,14382154848044), powerIntervalFromScaled (82662510592721827/62500000000000000:ℚ) (15027108130535,15035911289913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (238733748901/137053184000:ℚ) (33530020649273,33716622832482), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33681582309416,33869728658739)⟩,⟨powerIntervalFromScaled (738882292549697933/500000000000000000:ℚ) (17662434977357,17676888795895), powerIntervalFromScaled (95051874783165577/62500000000000000:ℚ) (18417154368072,18433334876253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (35979240045113,36191174979616), powerIntervalFromScaled (185306229049/102789888000:ℚ) (36136691115919,36350281614213)⟩,⟨powerIntervalFromScaled (861343262341697933/500000000000000000:ℚ) (22083250288797,22108422239541), powerIntervalFromScaled (110555330754878077/62500000000000000:ℚ) (22951154865368,22978589835640)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31856979293050,32026750108693)⟩,⟨powerIntervalFromScaled (1288957027319493559/1000000000000000000:ℚ) (14473568643413,14481265957644), powerIntervalFromScaled (332211502756728127/250000000000000000:ℚ) (15130587067952,15139600247218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33681582309416,33869728658739), powerIntervalFromScaled (719167674073/411159552000:ℚ) (33833514028861,34023211486543)⟩,⟨powerIntervalFromScaled (1485212307034293559/1000000000000000000:ℚ) (17792246822606,17806994376360), powerIntervalFromScaled (382123037202978127/250000000000000000:ℚ) (18552466898509,18568961748721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (36136691115919,36350281614213), powerIntervalFromScaled (247569376627/137053184000:ℚ) (36294514402085,36509767569264)⟩,⟨powerIntervalFromScaled (1730723187684593559/1000000000000000000:ℚ) (22233474869466,22259035057284), powerIntervalFromScaled (444286939271003127/250000000000000000:ℚ) (23107478118687,23135325776277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31856979293050,32026750108693), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505)⟩,⟨powerIntervalFromScaled (4046877308406969/3125000000000000:ℚ) (14572526833833,14580419637765), powerIntervalFromScaled (1335081597183451877/1000000000000000000:ℚ) (15234117877354,15243342202286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (719167674073/411159552000:ℚ) (33833514028861,34023211486543), powerIntervalFromScaled (120108481293/68526592000:ℚ) (33985815945154,34177071463805)⟩,⟨powerIntervalFromScaled (9329088826695813/6250000000000000:ℚ) (17922254516086,17937297616320), powerIntervalFromScaled (1536148750813451877/1000000000000000000:ℚ) (18687991159615,18704802269525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (36294514402085,36509767569264), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36452710037569,36669632988868)⟩,⟨powerIntervalFromScaled (10867214059960813/6250000000000000:ℚ) (22383913284077,22409863728088), powerIntervalFromScaled (1785404903319751877/1000000000000000000:ℚ) (23264032643585,23292295127168)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505), powerIntervalFromScaled (82631034913/48371712000:ℚ) (32133851278418,32306379969334)⟩,⟨powerIntervalFromScaled (325258500394233797/250000000000000000:ℚ) (14671524504940,14679613845387), powerIntervalFromScaled (670653450857317961/500000000000000000:ℚ) (15337698466741,15347135053423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (33985815945154,34177071463805), powerIntervalFromScaled (722134101443/411159552000:ℚ) (34138488195609,34331308738192)⟩,⟨powerIntervalFromScaled (375022569611608797/250000000000000000:ℚ) (18052456164178,18067796614070), powerIntervalFromScaled (771899889300217961/500000000000000000:ℚ) (18823725214270,18840854493322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36452710037569,36669632988868), powerIntervalFromScaled (745674557251/411159552000:ℚ) (36611278156107,36829878016893)⟩,⟨powerIntervalFromScaled (436694921921983797/250000000000000000:ℚ) (22534563640225,22560906350998), powerIntervalFromScaled (896828353235267961/500000000000000000:ℚ) (23420816502541,23449495942110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (32133851278418,32306379969334), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607)⟩,⟨powerIntervalFromScaled (32676419789776059/25000000000000000:ℚ) (14770559632964,14778846547319), powerIntervalFromScaled (673760949254116463/500000000000000000:ℚ) (15441326753880,15450976708712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (722134101443/411159552000:ℚ) (34138488195609,34331308738192), powerIntervalFromScaled (90452164391/51394944000:ℚ) (34291530917306,34485923457122)⟩,⟨powerIntervalFromScaled (37688012082753559/25000000000000000:ℚ) (18182849882209,18198489476854), powerIntervalFromScaled (775722604179866463/500000000000000000:ℚ) (18959667134225,18977116483650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (36611278156107,36829878016893), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36770218891219,36990502796973)⟩,⟨powerIntervalFromScaled (43869986983998559/25000000000000000:ℚ) (22685424053581,22712161033141), powerIntervalFromScaled (900951571172416463/500000000000000000:ℚ) (23577827766058,23606926282924)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32412020600737,32587331219553)⟩,⟨powerIntervalFromScaled (262613816892487543/200000000000000000:ℚ) (14869630203864,14878115720112), powerIntervalFromScaled (676863280789067129/500000000000000000:ℚ) (15545000666224,15554865085937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (34291530917306,34485923457122), powerIntervalFromScaled (241700176271/137053184000:ℚ) (34444944247098,34640915767770)⟩,⟨powerIntervalFromScaled (302988960945387543/200000000000000000:ℚ) (18313433794355,18329374320775), powerIntervalFromScaled (779542508199917129/500000000000000000:ℚ) (19095815000029,19113586312841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36770218891219,36990502796973), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36929532376207,37151507472510)⟩,⟨powerIntervalFromScaled (352562720423647543/200000000000000000:ℚ) (22836492647827,22863625889663), powerIntervalFromScaled (905072093436917129/500000000000000000:ℚ) (23735064512597,23764584219395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32412020600737,32587331219553), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202)⟩,⟨powerIntervalFromScaled (131907085603805571/100000000000000000:ℚ) (14968734213228,14977419349964), powerIntervalFromScaled (1359920865062450069/1000000000000000000:ℚ) (15648718140805,15658798112473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241700176271/137053184000:ℚ) (34444944247098,34640915767770), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34598728321604,34796285817066)⟩,⟨powerIntervalFromScaled (152236322067415571/100000000000000000:ℚ) (18444206033553,18460449270696), powerIntervalFromScaled (1566719179148850069/1000000000000000000:ℚ) (19232166900912,19250262061919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36929532376207,37151507472510), powerIntervalFromScaled (375062099153/205579776000:ℚ) (37089218744156,37312892186679)⟩,⟨powerIntervalFromScaled (177082203358505571/100000000000000000:ℚ) (22987767554567,23015299043635), powerIntervalFromScaled (1818379816110150069/1000000000000000000:ℚ) (23892524828492,23922467829185)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32691488183636,32869604852386)⟩,⟨powerIntervalFromScaled (662531041140301263/500000000000000000:ℚ) (15067869666181,15076755432618), powerIntervalFromScaled (170763097902894777/125000000000000000:ℚ) (15752477124162,15762773725214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34598728321604,34796285817066), powerIntervalFromScaled (728066956183/411159552000:ℚ) (34752883277217,34952033751696)⟩,⟨powerIntervalFromScaled (764887854620301263/500000000000000000:ℚ) (18575164741392,18591712460141), powerIntervalFromScaled (196793459144269777/125000000000000000:ℚ) (19368720934711,19387141820516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (37089218744156,37312892186679), powerIntervalFromScaled (250535803997/137053184000:ℚ) (37249278127934,37474657082421)⟩,⟨powerIntervalFromScaled (889412375747901263/500000000000000000:ℚ) (23139246913255,23167178625982), powerIntervalFromScaled (228326250778332277/125000000000000000:ℚ) (24050206807878,24080575197761)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32691488183636,32869604852386), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741)⟩,⟨powerIntervalFromScaled (1331042739267790071/1000000000000000000:ℚ) (15167034577293,15176121973282), powerIntervalFromScaled (1372278290444161651/1000000000000000000:ℚ) (15856275572230,15866789870464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728066956183/411159552000:ℚ) (34752883277217,34952033751696), powerIntervalFromScaled (60795847489/34263296000:ℚ) (34907409250102,35108159718106)⟩,⟨powerIntervalFromScaled (1537182248625890071/1000000000000000000:ℚ) (18706308068031,18723162031211), powerIntervalFromScaled (1581970475080661651/1000000000000000000:ℚ) (19505475207763,19524223686768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (37249278127934,37474657082421), powerIntervalFromScaled (188272656419/102789888000:ℚ) (37409710660194,37636802302451)⟩,⟨powerIntervalFromScaled (1786821733697590071/1000000000000000000:ℚ) (23290928871109,23319262775404), powerIntervalFromScaled (1834834733515161651/1000000000000000000:ℚ) (24208108552606,24238904418310)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32972254947761,33153201857703)⟩,⟨powerIntervalFromScaled (1337012803191346597/1000000000000000000:ℚ) (15266226970496,15275516986537), powerIntervalFromScaled (1378441361230662883/1000000000000000000:ℚ) (15960111450266,15970844503861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (34907409250102,35108159718106), powerIntervalFromScaled (731033383553/411159552000:ℚ) (35062306376194,35264663862499)⟩,⟨powerIntervalFromScaled (1544582817139446597/1000000000000000000:ℚ) (18837634172106,18854796134488), powerIntervalFromScaled (1589587561710262883/1000000000000000000:ℚ) (19642427834828,19661505767238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (37409710660194,37636802302451), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37570516473377,37799327989256)⟩,⟨powerIntervalFromScaled (1794812958148646597/1000000000000000000:ℚ) (23442811583047,23471549638303), powerIntervalFromScaled (1843053974385962883/1000000000000000000:ℚ) (24366228172186,24397453591681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32972254947761,33153201857703), powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515)⟩,⟨powerIntervalFromScaled (671486125177718967/500000000000000000:ℚ) (15365444878982,15374938496239), powerIntervalFromScaled (692296985104029837/500000000000000000:ℚ) (16063982732758,16074935590287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (731033383553/411159552000:ℚ) (35062306376194,35264663862499), powerIntervalFromScaled (366258298619/205579776000:ℚ) (35217574791204,35421546330836)⟩,⟨powerIntervalFromScaled (775988696599368967/500000000000000000:ℚ) (18969141220629,18986612928934), powerIntervalFromScaled (798599454970079837/500000000000000000:ℚ) (19779576938985,19798986176815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37570516473377,37799327989256), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37731695699706,37962234285096)⟩,⟨powerIntervalFromScaled (901399201458518967/500000000000000000:ℚ) (23594893211606,23624037368705), powerIntervalFromScaled (925633852683079837/500000000000000000:ℚ) (24524563783697,24556220826300)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33254321810796,33438123222225)⟩,⟨powerIntervalFromScaled (1348921057176629183/1000000000000000000:ℚ) (15464686345135,15474384535452), powerIntervalFromScaled (695368046060365059/500000000000000000:ℚ) (16167887403340,16179061103786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (35217574791204,35421546330836), powerIntervalFromScaled (244666603641/137053184000:ℚ) (35373214630617,35578807268841)⟩,⟨powerIntervalFromScaled (1559365955329529183/1000000000000000000:ℚ) (19100827388918,19118610581826), powerIntervalFromScaled (802402248391165059/500000000000000000:ℚ) (19916920651561,19936663038635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37731695699706,37962234285096), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37893248471195,38125521332002)⟩,⟨powerIntervalFromScaled (1810778046179729183/1000000000000000000:ℚ) (23747171926870,23776724128191), powerIntervalFromScaled (929737951549215059/500000000000000000:ℚ) (24683113511718,24715204238092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33254321810796,33438123222225), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683)⟩,⟨powerIntervalFromScaled (1354859200181893181/1000000000000000000:ℚ) (15563949420430,15573853146343), powerIntervalFromScaled (1396867701830830489/1000000000000000000:ℚ) (16271823454705,16283219027469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244666603641/137053184000:ℚ) (35373214630617,35578807268841), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35529226029693,35736446821998)⟩,⟨powerIntervalFromScaled (1566748482163993181/1000000000000000000:ℚ) (19232690860500,19250787268652), powerIntervalFromScaled (1612404299362330489/1000000000000000000:ℚ) (20054457112034,20074534483996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37893248471195,38125521332002), powerIntervalFromScaled (23719483763/12848736000:ℚ) (38055174919644,38289189271784)⟩,⟨powerIntervalFromScaled (1818751866221793181/1000000000000000000:ℚ) (23899645906405,23929608085828), powerIntervalFromScaled (1867678544340930489/1000000000000000000:ℚ) (24841875488270,24874401950432)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33537689687482,33724369929548)⟩,⟨powerIntervalFromScaled (68039332800399779/50000000000000000:ℚ) (15663232165354,15673342380107), powerIntervalFromScaled (350747193579382311/250000000000000000:ℚ) (16375788888526,16387407353447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35529226029693,35736446821998), powerIntervalFromScaled (736966238293/411159552000:ℚ) (35685609123467,35894465135553)⟩,⟨powerIntervalFromScaled (78706247621989779/50000000000000000:ℚ) (19364729827018,19383141173027), powerIntervalFromScaled (404999573729507311/250000000000000000:ℚ) (20192184467953,20212598652266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (38055174919644,38289189271784), powerIntervalFromScaled (253502231367/137053184000:ℚ) (38217475176641,38453238246023)⟩,⟨powerIntervalFromScaled (91335992071744779/50000000000000000:ℚ) (24052313335173,24082687418087), powerIntervalFromScaled (468968901491257311/250000000000000000:ℚ) (25000847852726,25033812094051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33537689687482,33724369929548), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287)⟩,⟨powerIntervalFromScaled (1366703401400918233/1000000000000000000:ℚ) (15762532649332,15772850296894), powerIntervalFromScaled (35227482116902941/25000000000000000:ℚ) (16479781715381,16491624082743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736966238293/411159552000:ℚ) (35685609123467,35894465135553), powerIntervalFromScaled (123074908663/68526592000:ℚ) (35842364046753,36052862354515)⟩,⟨powerIntervalFromScaled (1581495344999418233/1000000000000000000:ℚ) (19496942488161,19515670486613), powerIntervalFromScaled (40689661519972941/25000000000000000:ℚ) (20330100874856,20350853690809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (38217475176641,38453238246023), powerIntervalFromScaled (380994953893/205579776000:ℚ) (38380149373564,38617668396078)⟩,⟨powerIntervalFromScaled (1834681950316818233/1000000000000000000:ℚ) (24205172405476,24235960308784), powerIntervalFromScaled (47101676623880441/25000000000000000:ℚ) (25160028751760,25193432806984)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33822359489639,34011942960170)⟩,⟨powerIntervalFromScaled (85788088325889469/62500000000000000:ℚ) (15861848950635,15872374965709), powerIntervalFromScaled (56607968324650771/40000000000000000:ℚ) (16583799954658,16595867225209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (35842364046753,36052862354515), powerIntervalFromScaled (739932665663/411159552000:ℚ) (35999490934141,36211638623656)⟩,⟨powerIntervalFromScaled (99303727424339469/62500000000000000:ℚ) (19629327051578,19648373409042), powerIntervalFromScaled (65406750978594771/40000000000000000:ℚ) (20468204496187,20489297754898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (38380149373564,38617668396078), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38543197641582,38782479863086)⟩,⟨powerIntervalFromScaled (115164885716908219/62500000000000000:ℚ) (24358221316885,24389424949008), powerIntervalFromScaled (75690115936314771/40000000000000000:ℚ) (25319416339271,25353262234498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33822359489639,34011942960170), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279)⟩,⟨powerIntervalFromScaled (1378504668408528271/1000000000000000000:ℚ) (15961179156306,15971914464349), powerIntervalFromScaled (710644259980906199/500000000000000000:ℚ) (16687841634494,16700134799455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739932665663/411159552000:ℚ) (35999490934141,36211638623656), powerIntervalFromScaled (185353969837/102789888000:ℚ) (36156989920001,36370794087515)⟩,⟨powerIntervalFromScaled (1596217812858728271/1000000000000000000:ℚ) (19761881732788,19781248147817), powerIntervalFromScaled (821372606742706199/500000000000000000:ℚ) (20606493503219,20627929007643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38543197641582,38782479863086), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38706620111654,38947672787959)⟩,⟨powerIntervalFromScaled (1850588483602828271/1000000000000000000:ℚ) (24511458276167,24543079537054), powerIntervalFromScaled (950216541764906199/500000000000000000:ℚ) (25479008776315,25513298529019)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34108332126189,34300843291504)⟩,⟨powerIntervalFromScaled (346097286012649597/250000000000000000:ℚ) (16060521362084,16071466879319), powerIntervalFromScaled (713683597824770263/500000000000000000:ℚ) (16791904791689,16804424832771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (36156989920001,36370794087515), powerIntervalFromScaled (14566648883/8061952000:ℚ) (36314861138480,36530328890394)⟩,⟨powerIntervalFromScaled (400892461589674597/250000000000000000:ℚ) (19894604755116,19914292918258), powerIntervalFromScaled (825157877769270263/500000000000000000:ℚ) (20744966074973,20766745619904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38706620111654,38947672787959), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38870416914529,39113247311390)⟩,⟨powerIntervalFromScaled (464633216380999597/250000000000000000:ℚ) (24664881497227,24696922278359), powerIntervalFromScaled (954303798819070263/500000000000000000:ℚ) (25638804231049,25673539850081)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34108332126189,34300843291504), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543)⟩,⟨powerIntervalFromScaled (27805256346242743/20000000000000000:ℚ) (16159873672322,16171030305756), powerIntervalFromScaled (716717605363816839/500000000000000000:ℚ) (16895987471625,16908735361041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14566648883/8061952000:ℚ) (36314861138480,36530328890394), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36473104723507,36690243176363)⟩,⟨powerIntervalFromScaled (32218314370824743/20000000000000000:ℚ) (20027494349595,20047505943398), powerIntervalFromScaled (828940189204816839/500000000000000000:ℚ) (20883620398137,20905745770213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38870416914529,39113247311390), powerIntervalFromScaled (383961381263/205579776000:ℚ) (39034588180751,39279203573850)⟩,⟨powerIntervalFromScaled (37329425922922743/20000000000000000:ℚ) (24818489201032,24850951385426), powerIntervalFromScaled (958388209079166839/500000000000000000:ℚ) (25798800878652,25833984364242)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543), powerIntervalFromScaled (289849574893/164463820800:ℚ) (34395608503173,34591071897906)⟩,⟨powerIntervalFromScaled (1396125665468968679/1000000000000000000:ℚ) (16259234199914,16270602847349), powerIntervalFromScaled (359873135213930017/250000000000000000:ℚ) (17000087728209,17013064428688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36473104723507,36690243176363), powerIntervalFromScaled (745865520403/411159552000:ℚ) (36631720808792,36850537089257)⟩,⟨powerIntervalFromScaled (1618255408758568679/1000000000000000000:ℚ) (20160548754904,20180885453921), powerIntervalFromScaled (416359764997705017/250000000000000000:ℚ) (21022454666997,21044927644705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (39034588180751,39279203573850), powerIntervalFromScaled (256468658737/137053184000:ℚ) (39199134040655,39445541715589)⟩,⟨powerIntervalFromScaled (1874403754482968679/1000000000000000000:ℚ) (24972279615555,25005165077775), powerIntervalFromScaled (481234880656005017/250000000000000000:ℚ) (25958996901274,25994630245039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (34395608503173,34591071897906), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913)⟩,⟨powerIntervalFromScaled (1401977665900456541/1000000000000000000:ℚ) (16358601066224,16370182616274), powerIntervalFromScaled (180692395225344879/125000000000000000:ℚ) (17104203623777,17117410088578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745865520403/411159552000:ℚ) (36631720808792,36850537089257), powerIntervalFromScaled (31139530587/17131648000:ℚ) (36790709527826,37011210772683)⟩,⟨powerIntervalFromScaled (1625588896462356541/1000000000000000000:ℚ) (20293766217292,20314429688086), powerIntervalFromScaled (209123972284969879/125000000000000000:ℚ) (21161467083359,21184289437041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (39199134040655,39445541715589), powerIntervalFromScaled (96361148737/51394944000:ℚ) (39364054624371,39612261876639)⟩,⟨powerIntervalFromScaled (1882330219648656541/1000000000000000000:ℚ) (25126250975712,25159561581870), powerIntervalFromScaled (241637111084419879/125000000000000000:ℚ) (26119390487961,26155475672907)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34684189523774,34882629750695)⟩,⟨powerIntervalFromScaled (1407818796088263287/1000000000000000000:ℚ) (16457972401009,16469767733117), powerIntervalFromScaled (1451575049447253797/1000000000000000000:ℚ) (17208333229045,17221770401971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (36790709527826,37011210772683), powerIntervalFromScaled (748831947773/411159552000:ℚ) (36950071013882,37172264370013)⟩,⟨powerIntervalFromScaled (1632916161202463287/1000000000000000000:ℚ) (20427144990494,20448136891648), powerIntervalFromScaled (1680538511379053797/1000000000000000000:ℚ) (21300655856476,21323829348332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (39364054624371,39612261876639), powerIntervalFromScaled (772372403581/411159552000:ℚ) (39529350061823,39779364196815)⟩,⟨powerIntervalFromScaled (1890250670856963287/1000000000000000000:ℚ) (25280401523293,25314139131059), powerIntervalFromScaled (1941248494059253797/1000000000000000000:ℚ) (26279979834616,26316518835145)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34684189523774,34882629750695), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34828969556898,35028907447196)⟩,⟨powerIntervalFromScaled (1413649033615122763/1000000000000000000:ℚ) (16557346342341,16569356326791), powerIntervalFromScaled (182200022471941801/125000000000000000:ℚ) (17312474623022,17326143438435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748831947773/411159552000:ℚ) (36950071013882,37172264370013), powerIntervalFromScaled (375157580729/205579776000:ℚ) (37109805400018,37333698024390)⟩,⟨powerIntervalFromScaled (1640237182625922763/1000000000000000000:ℚ) (20560683335657,20582005317777), powerIntervalFromScaled (211009904686866801/125000000000000000:ℚ) (21440019202975,21463545587070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (39529350061823,39779364196815), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39695020482730,39946848815710)⟩,⟨powerIntervalFromScaled (1898165087420022763/1000000000000000000:ℚ) (25434729506901,25468895965509), powerIntervalFromScaled (243674289578366801/125000000000000000:ℚ) (26440763143908,26477757925822)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34828969556898,35028907447196), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34974076088334,35175517818173)⟩,⟨powerIntervalFromScaled (1419468356165127341/1000000000000000000:ℚ) (16656721036556,16668946534488), powerIntervalFromScaled (182951816110106947/125000000000000000:ℚ) (17416625892944,17430527275778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (37109805400018,37333698024390), powerIntervalFromScaled (250599458381/137053184000:ℚ) (37269912819074,37495511878728)⟩,⟨powerIntervalFromScaled (1647551940477127341/1000000000000000000:ℚ) (20694379521285,20716033227009), powerIntervalFromScaled (211951741867044447/125000000000000000:ℚ) (21579555346780,21603436369049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39695020482730,39946848815710), powerIntervalFromScaled (775338830951/411159552000:ℚ) (39861066016607,40114715872705)⟩,⟨powerIntervalFromScaled (1906073448748327341/1000000000000000000:ℚ) (25589233181903,25623830332154), powerIntervalFromScaled (244691791791756947/125000000000000000:ℚ) (26601738625232,26639191145738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34974076088334,35175517818173), powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195)⟩,⟨powerIntervalFromScaled (1425276741521498077/1000000000000000000:ℚ) (16756094638159,16768536501589), powerIntervalFromScaled (73480903648153557/50000000000000000:ℚ) (17520785134213,17534919999987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250599458381/137053184000:ℚ) (37269912819074,37495511878728), powerIntervalFromScaled (188320397207/102789888000:ℚ) (37430393403676,37657706075712)⟩,⟨powerIntervalFromScaled (1654860414595498077/1000000000000000000:ℚ) (20828231823144,20850218887147), powerIntervalFromScaled (85157129105738557/50000000000000000:ℚ) (21719262519058,21743499917309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (39861066016607,40114715872705), powerIntervalFromScaled (194205511159/102789888000:ℚ) (40027486792765,40282965506961)⟩,⟨powerIntervalFromScaled (1913975734348798077/1000000000000000000:ℚ) (25743910810349,25778940484623), powerIntervalFromScaled (98283426261983557/50000000000000000:ℚ) (26762904494649,26800816702364)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195), powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35265269094376,35469737065646)⟩,⟨powerIntervalFromScaled (715537083783511509/500000000000000000:ℚ) (16855465309782,16868124381611), powerIntervalFromScaled (737805394163508497/500000000000000000:ℚ) (17624950450317,17639319705151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (37430393403676,37657706075712), powerIntervalFromScaled (754764802513/411159552000:ℚ) (37591247286236,37820280757800)⟩,⟨powerIntervalFromScaled (831081292458111509/500000000000000000:ℚ) (20962238524217,20984560573217), powerIntervalFromScaled (855332578771208497/500000000000000000:ℚ) (21859138958135,21883734462056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (40027486792765,40282965506961), powerIntervalFromScaled (259435086107/137053184000:ℚ) (40194282940314,40451597857425)⟩,⟨powerIntervalFromScaled (960935961912561509/500000000000000000:ℚ) (25898760660940,25934224683197), powerIntervalFromScaled (986898433752458497/500000000000000000:ℚ) (26924258974819,26962632809775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35265269094376,35469737065646), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35411355792662,35617346182725)⟩,⟨powerIntervalFromScaled (1436860612281889053/1000000000000000000:ℚ) (16954831222087,16967708336123), powerIntervalFromScaled (1481592651382060011/1000000000000000000:ℚ) (17729119952774,17743724493404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (754764802513/411159552000:ℚ) (37591247286236,37820280757800), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37752474598951,37983236067221)⟩,⟨powerIntervalFromScaled (1669458431467889053/1000000000000000000:ℚ) (21096397914607,21119056567373), powerIntervalFromScaled (1718181639831660011/1000000000000000000:ℚ) (21999182909429,22024138240593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (40194282940314,40451597857425), powerIntervalFromScaled (22934955059/12092928000:ℚ) (40361454588160,40620613062829)⟩,⟨powerIntervalFromScaled (1929761996875689053/1000000000000000000:ℚ) (26053781008942,26089681194732), powerIntervalFromScaled (1981919339392460011/1000000000000000000:ℚ) (27085800294949,27124637688599)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35411355792662,35617346182725), powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35557769436623,35765288455446)⟩,⟨powerIntervalFromScaled (1442636053744158527/1000000000000000000:ℚ) (17054190553732,17067286534698), powerIntervalFromScaled (74378181932065433/50000000000000000:ℚ) (17833291761066,17848132474855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37752474598951,37983236067221), powerIntervalFromScaled (757731229883/411159552000:ℚ) (37914075473808,38146572145980)⟩,⟨powerIntervalFromScaled (1676747934373058527/1000000000000000000:ℚ) (21230708291499,21253705158856), powerIntervalFromScaled (86284600384735433/50000000000000000:ℚ) (22139392625395,22164709497267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (40361454588160,40620613062829), powerIntervalFromScaled (781271685691/411159552000:ℚ) (40529001865010,40790011261692)⟩,⟨powerIntervalFromScaled (1937645933293958527/1000000000000000000:ℚ) (26208970136153,26245308292620), powerIntervalFromScaled (99501795963295433/50000000000000000:ℚ) (27247526690743,27286829565964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35557769436623,35765288455446), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639)⟩,⟨powerIntervalFromScaled (144840047012812663/100000000000000000:ℚ) (17153541491280,17166857154836), powerIntervalFromScaled (1493523726720247009/1000000000000000000:ℚ) (17937464002566,17952541767522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757731229883/411159552000:ℚ) (37914075473808,38146572145980), powerIntervalFromScaled (47450902723/25697472000:ℚ) (38076050042577,38310289135855)⟩,⟨powerIntervalFromScaled (168403107384662663/100000000000000000:ℚ) (21365167959074,21388504643910), powerIntervalFromScaled (1733196239941847009/1000000000000000000:ℚ) (22279766365445,22305446483382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (40529001865010,40790011261692), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40696924899367,40959792592319)⟩,⟨powerIntervalFromScaled (194552371296682663/100000000000000000:ℚ) (26364326330831,26401104256723), powerIntervalFromScaled (1998146585588247009/1000000000000000000:ℚ) (27409436404331,27449206675434)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35998973155744,36211115404842)⟩,⟨powerIntervalFromScaled (361297338475024851/250000000000000000:ℚ) (17098174902789,17111368038364), powerIntervalFromScaled (757183569062798209/500000000000000000:ℚ) (18303262903664,18319179942859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (38076050042577,38310289135855), powerIntervalFromScaled (381090435469/205579776000:ℚ) (38401120787892,38638866414945)⟩,⟨powerIntervalFromScaled (420585836097874851/250000000000000000:ℚ) (21333985798224,21357243568020), powerIntervalFromScaled (878571119567948209/500000000000000000:ℚ) (22729553253766,22756405837418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40696924899367,40959792592319), powerIntervalFromScaled (392860663373/205579776000:ℚ) (41033898753629,41300505201021)⟩,⟨powerIntervalFromScaled (486107707517624851/250000000000000000:ℚ) (26342756604285,26379473393287), powerIntervalFromScaled (1011653058871748209/500000000000000000:ℚ) (27913593360810,27954827814118)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35998973155744,36211115404842), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318)⟩,⟨powerIntervalFromScaled (728287598898756227/500000000000000000:ℚ) (17294744416479,17308373730541), powerIntervalFromScaled (190787418503216503/125000000000000000:ℚ) (18513710635786,18530115306225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (38401120787892,38638866414945), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38727687884867,38968969034242)⟩,⟨powerIntervalFromScaled (848394980506156227/500000000000000000:ℚ) (21601359930027,21625296487473), powerIntervalFromScaled (221524514664766503/125000000000000000:ℚ) (23013754699479,23041354747183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (41033898753629,41300505201021), powerIntervalFromScaled (197171938529/102789888000:ℚ) (41372377175000,41642751991138)⟩,⟨powerIntervalFromScaled (980033878793006227/500000000000000000:ℚ) (26651901593801,26689497041684), powerIntervalFromScaled (254946801625966503/125000000000000000:ℚ) (28241113585923,28283306281441)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36591828759640,36810222765146)⟩,⟨powerIntervalFromScaled (1467916466347186627/1000000000000000000:ℚ) (17491243129177,17505311682817), powerIntervalFromScaled (1538187638760548127/1000000000000000000:ℚ) (18724132214744,18741027903174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38727687884867,38968969034242), powerIntervalFromScaled (22591580167/12092928000:ℚ) (39055752380126,39300598119941)⟩,⟨powerIntervalFromScaled (1711210681362686627/1000000000000000000:ℚ) (21869293490891,21893915042351), powerIntervalFromScaled (1787225174240048127/1000000000000000000:ℚ) (23298589317475,23326943571650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (41372377175000,41642751991138), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41712361184371,41986534061507)⟩,⟨powerIntervalFromScaled (1975679610375986627/1000000000000000000:ℚ) (26961676360214,27000157443960), powerIntervalFromScaled (2055818768396648127/1000000000000000000:ℚ) (28569344273257,28612502785505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36591828759640,36810222765146), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517)⟩,⟨powerIntervalFromScaled (369803247484779879/250000000000000000:ℚ) (17687656947839,17702167730750), powerIntervalFromScaled (1550031827505863867/1000000000000000000:ℚ) (18934512982071,18951903000717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (39055752380126,39300598119941), powerIntervalFromScaled (96385019131/51394944000:ℚ) (39385315316970,39633754794703)⟩,⟨powerIntervalFromScaled (431401337996929879/250000000000000000:ℚ) (22137773273725,22163085962661), powerIntervalFromScaled (1802229244424463867/1000000000000000000:ℚ) (23584043471544,23613158609779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41712361184371,41986534061507), powerIntervalFromScaled (99327576107/51394944000:ℚ) (42053851799487,42331852507623)⟩,⟨powerIntervalFromScaled (497816558103054879/250000000000000000:ℚ) (27272067545982,27311441175965), powerIntervalFromScaled (2072039015716463867/1000000000000000000:ℚ) (28898271623740,28942403458691)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517), powerIntervalFromScaled (751057854043/411159552000:ℚ) (37189929674110,37414675868761)⟩,⟨powerIntervalFromScaled (1490464600407263511/1000000000000000000:ℚ) (17883971898875,17898927829603), powerIntervalFromScaled (1561831732989871391/1000000000000000000:ℚ) (19144838398337,19162725985135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (39385315316970,39633754794703), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39716377735404,39968440177688)⟩,⟨powerIntervalFromScaled (1739973820815763511/1000000000000000000:ℚ) (22406786176061,22432796083139), powerIntervalFromScaled (1817208163882571391/1000000000000000000:ℚ) (23870103629468,23899986264614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (42053851799487,42331852507623), powerIntervalFromScaled (398793518113/205579776000:ℚ) (42396850034972,42678708421659)⟩,⟨powerIntervalFromScaled (2006827469067463511/1000000000000000000:ℚ) (27583061890660,27623334910758), powerIntervalFromScaled (2088234988279671391/1000000000000000000:ℚ) (29227881934984,29272994530154)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (37189929674110,37414675868761), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360)⟩,⟨powerIntervalFromScaled (750835565502950849/500000000000000000:ℚ) (18080174126319,18095578052521), powerIntervalFromScaled (1573587175466469141/1000000000000000000:ℚ) (19355094041339,19373482360178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39716377735404,39968440177688), powerIntervalFromScaled (194253251947/102789888000:ℚ) (40048940672156,40304655384568)⟩,⟨powerIntervalFromScaled (877157968567650849/500000000000000000:ℚ) (22676319198180,22703032341387), powerIntervalFromScaled (1832161770087269141/1000000000000000000:ℚ) (24156756361152,24187413041413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (42396850034972,42678708421659), powerIntervalFromScaled (66712788633/34263296000:ℚ) (42741356902348,43027102892493)⟩,⟨powerIntervalFromScaled (1011181583546050849/500000000000000000:ℚ) (27894646229307,27935825417011), powerIntervalFromScaled (2104406520879769141/1000000000000000000:ℚ) (29558161599720,29604262324257)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37793282925772,38024482274967)⟩,⟨powerIntervalFromScaled (302566483277337951/200000000000000000:ℚ) (18276249890063,18292104588765), powerIntervalFromScaled (1585297976691788829/1000000000000000000:ℚ) (19565265604387,19584157745344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (40048940672156,40304655384568), powerIntervalFromScaled (389989717579/205579776000:ℚ) (40383005160699,40642401527562)⟩,⟨powerIntervalFromScaled (353726310314497951/200000000000000000:ℚ) (22946359441311,22973781776064), powerIntervalFromScaled (1847089901951288829/1000000000000000000:ℚ) (24443988336897,24475425545926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (42741356902348,43027102892493), powerIntervalFromScaled (401759945483/205579776000:ℚ) (43087373410058,43377037005726)⟩,⟨powerIntervalFromScaled (407574634918337951/200000000000000000:ℚ) (28206807490943,28248899557467), powerIntervalFromScaled (2120553449767688829/1000000000000000000:ℚ) (29889097104287,29936193259063)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37793282925772,38024482274967), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (761974146288487231/500000000000000000:ℚ) (18472185564155,18488493742006), powerIntervalFromScaled (1596963959900207491/1000000000000000000:ℚ) (19775338894624,19794737874212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (40383005160699,40642401527562), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (891460258034837231/500000000000000000:ℚ) (23216894105874,23245031525137), powerIntervalFromScaled (1861992399802407491/1000000000000000000:ℚ) (24731786325655,24764010482645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (43087373410058,43377037005726), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1026678670502787231/500000000000000000:ℚ) (28519532697054,28562544287451), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T5Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T5Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T5Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T5Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T5Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T5Pack4Fast.wy smallRowParametersB8T5Pack4Fast.wz smallRowParametersB8T5Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5184621273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4191797273129/8000000000000:ℚ)):ℝ)*|v|^p+(((56221/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5538670273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3836094273129/8000000000000:ℚ)):ℝ)*|v|^p+(((22659/100000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T4Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T5Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
