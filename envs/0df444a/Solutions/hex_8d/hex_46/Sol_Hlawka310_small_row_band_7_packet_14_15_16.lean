-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_14_15_16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:34:28.732063+00:00
-- url     : https://prove2.me/submissions/92648b0a-6974-407e-a00b-95c39a99f1ec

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

def smallRowParametersB7T14Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6240889273129/8000000000000:ℚ),(5457209273129/8000000000000:ℚ),(-52329/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (409375663/1284873600:ℚ) (826247808011,835752538124)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35516299658941299/40000000000000000:ℚ) (8405703038502,8407815794677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35516299658941299/40000000000000000:ℚ) (8405703038502,8407815794677)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (826247808011,835752538124), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1163307079643,1174843928333)⟩,⟨powerIntervalFromScaled (379810428192670029/500000000000000000:ℚ) (6692253773386,6696144347972), powerIntervalFromScaled (26845668312777361/31250000000000000:ℚ) (8009780283812,8012352896905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164)⟩,⟨powerIntervalFromScaled (347986377901120029/500000000000000000:ℚ) (5889170130228,5893683969445), powerIntervalFromScaled (12541722822358993/15625000000000000:ℚ) (7253457754671,7256828917616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059)⟩,⟨powerIntervalFromScaled (368237801406370029/500000000000000000:ℚ) (6396479627990,6400616909864), powerIntervalFromScaled (26312973698158611/31250000000000000:ℚ) (7778665959111,7781494017371)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1163307079643,1174843928333), powerIntervalFromScaled (41097605717/102789888000:ℚ) (1355402118128,1367884721350)⟩,⟨powerIntervalFromScaled (803353667562936277/1000000000000000000:ℚ) (7262481191860,7265843477030), powerIntervalFromScaled (853103619980325311/1000000000000000000:ℚ) (7928761827868,7931425100464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2021928448834,2036809179168)⟩,⟨powerIntervalFromScaled (736461221781136277/1000000000000000000:ℚ) (6396297166897,6400434594952), powerIntervalFromScaled (789722362497025311/1000000000000000000:ℚ) (7083169464665,7086705101335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059), powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192)⟩,⟨powerIntervalFromScaled (776854635078736277/1000000000000000000:ℚ) (6915205475290,6918897542922), powerIntervalFromScaled (830070209555225311/1000000000000000000:ℚ) (7617992745889,7620992560566)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (41097605717/102789888000:ℚ) (1355402118128,1367884721350), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1563478928915,1576844465563)⟩,⟨powerIntervalFromScaled (202579473925606503/250000000000000000:ℚ) (7354635582341,7357906276267), powerIntervalFromScaled (429616797710764671/500000000000000000:ℚ) (8012125986023,8014695956578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2021928448834,2036809179168), powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977)⟩,⟨powerIntervalFromScaled (185085141490256503/250000000000000000:ℚ) (6445576280144,6449673954909), powerIntervalFromScaled (396290481175464671/500000000000000000:ℚ) (7120655363320,7124155297178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479)⟩,⟨powerIntervalFromScaled (195055605227706503/250000000000000000:ℚ) (6959042652179,6962694455715), powerIntervalFromScaled (416422147588114671/500000000000000000:ℚ) (7655212989664,7658173448863)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1563478928915,1576844465563), powerIntervalFromScaled (90542764111/205579776000:ℚ) (1673570164915,1687350060472)⟩,⟨powerIntervalFromScaled (12886386029531567/15625000000000000:ℚ) (7546486558323,7549561242582), powerIntervalFromScaled (425101541804629009/500000000000000000:ℚ) (7889412179032,7892119052829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2386197299757,2401933105127)⟩,⟨powerIntervalFromScaled (23539700044516259/31250000000000000:ℚ) (6610681747420,6614642285615), powerIntervalFromScaled (390218261625129009/500000000000000000:ℚ) (6961832493296,6965481720847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1992405576831,2007204454926)⟩,⟨powerIntervalFromScaled (1548326692274649/1953125000000000:ℚ) (7122785590016,7126283486395), powerIntervalFromScaled (410106384401929009/500000000000000000:ℚ) (7486198363792,7489335411350)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (90542764111/205579776000:ℚ) (1673570164915,1687350060472), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1787727198093,1801901547452)⟩,⟨powerIntervalFromScaled (51569670824019529/62500000000000000:ℚ) (7551647132974,7554716446605), powerIntervalFromScaled (212595518247067929/250000000000000000:ℚ) (7891838620534,7894542813916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2386197299757,2401933105127), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921)⟩,⟨powerIntervalFromScaled (47013579346088279/62500000000000000:ℚ) (6597184734070,6601156708694), powerIntervalFromScaled (194779839876017929/250000000000000000:ℚ) (6944674902344,6948339946647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1992405576831,2007204454926), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438)⟩,⟨powerIntervalFromScaled (49448611442857029/62500000000000000:ℚ) (7102247144631,7105764646830), powerIntervalFromScaled (204624632949167929/250000000000000000:ℚ) (7463353113027,7466513609103)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1787727198093,1801901547452), powerIntervalFromScaled (96107799229/205579776000:ℚ) (1905972243700,1920519801726)⟩,⟨powerIntervalFromScaled (412253358838470643/500000000000000000:ℚ) (7543519430893,7546597200742), powerIntervalFromScaled (424785061023157543/500000000000000000:ℚ) (7880833422915,7883549764747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2647273275569,2663461892369)⟩,⟨powerIntervalFromScaled (375106254306320643/500000000000000000:ℚ) (6571515639000,6575509253595), powerIntervalFromScaled (388426341461557543/500000000000000000:ℚ) (6915180090180,6918872181013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2264541891490,2280022667830)⟩,⟨powerIntervalFromScaled (394278215533270643/500000000000000000:ℚ) (7067898097042,7071448196534), powerIntervalFromScaled (407865565404157543/500000000000000000:ℚ) (7426519100549,7429717190280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (96107799229/205579776000:ℚ) (1905972243700,1920519801726), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2028326980188,2043225188019)⟩,⟨powerIntervalFromScaled (82290704598021571/100000000000000000:ℚ) (7522148868777,7525248812537), powerIntervalFromScaled (847769883469279289/1000000000000000000:ℚ) (7856450243559,7859193422388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2647273275569,2663461892369), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963)⟩,⟨powerIntervalFromScaled (74725908158581571/100000000000000000:ℚ) (6533757323254,6537782505845), powerIntervalFromScaled (773639780282379289/1000000000000000000:ℚ) (6873440560323,6877170615009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2264541891490,2280022667830), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798)⟩,⟨powerIntervalFromScaled (78488132310231571/100000000000000000:ℚ) (7019829647074,7023424958161), powerIntervalFromScaled (811912918690279289/1000000000000000000:ℚ) (7375793311903,7379042741014)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2028326980188,2043225188019), powerIntervalFromScaled (101672834347/205579776000:ℚ) (2154812577182,2170037587306)⟩,⟨powerIntervalFromScaled (820318323333878597/1000000000000000000:ℚ) (7487605784987,7490741384659), powerIntervalFromScaled (844984257956081651/1000000000000000000:ℚ) (7818767586759,7821552025193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2923080813315,2939619324979)⟩,⟨powerIntervalFromScaled (743360149566578597/1000000000000000000:ℚ) (6484016374385,6488082661246), powerIntervalFromScaled (769484163391881651/1000000000000000000:ℚ) (6819572411636,6823350919699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2555629080978,2571672858344)⟩,⟨powerIntervalFromScaled (780154796230078597/1000000000000000000:ℚ) (6958161548215,6961814164979), powerIntervalFromScaled (807046502624081651/1000000000000000000:ℚ) (7311301109874,7314615082664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (101672834347/205579776000:ℚ) (2154812577182,2170037587306), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2285449721256,2300976421443)⟩,⟨powerIntervalFromScaled (816743386303798763/1000000000000000000:ℚ) (7439985517835,7443169893983), powerIntervalFromScaled (841216409510064339/1000000000000000000:ℚ) (7767888905993,7770728635917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2923080813315,2939619324979), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976)⟩,⟨powerIntervalFromScaled (738519085850498763/1000000000000000000:ℚ) (6422423252567,6426539672901), powerIntervalFromScaled (764389585896764339/1000000000000000000:ℚ) (6753715503642,6757552412455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2555629080978,2571672858344), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913)⟩,⟨powerIntervalFromScaled (774379424256798763/1000000000000000000:ℚ) (6883042374216,6886763728022), powerIntervalFromScaled (801134759130464339/1000000000000000000:ℚ) (7233196508647,7236587546611)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2285449721256,2300976421443), powerIntervalFromScaled (404486717/755808000:ℚ) (2559259122744,2575308920913)⟩,⟨powerIntervalFromScaled (798260493364324383/1000000000000000000:ℚ) (7195318098580,7198746072651), powerIntervalFromScaled (422114510661135033/500000000000000000:ℚ) (7808560946712,7811356515501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976), powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693)⟩,⟨powerIntervalFromScaled (717638245886324383/1000000000000000000:ℚ) (6158892384027,6163213556111), powerIntervalFromScaled (383059650266485033/500000000000000000:ℚ) (6776052680302,6779869884498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815)⟩,⟨powerIntervalFromScaled (751306744074124383/1000000000000000000:ℚ) (6585522391385,6589504215718), powerIntervalFromScaled (400970044843985033/500000000000000000:ℚ) (7243820775189,7247201401627)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2559259122744,2575308920913), powerIntervalFromScaled (57792711071/102789888000:ℚ) (2849911877963,2866369702281)⟩,⟨powerIntervalFromScaled (196342606083948149/250000000000000000:ℚ) (7026220858887,7029810185969), powerIntervalFromScaled (830717552506111463/1000000000000000000:ℚ) (7626673105152,7629663764956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693), powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403)⟩,⟨powerIntervalFromScaled (175633143205898149/250000000000000000:ℚ) (5970433285844,5974890921156), powerIntervalFromScaled (750175718065911463/1000000000000000000:ℚ) (6571044865393,6575038875515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3367485522166,3384340565593)⟩,⟨powerIntervalFromScaled (183393334501148149/250000000000000000:ℚ) (6359690082766,6363856686504), powerIntervalFromScaled (783822800275411463/1000000000000000000:ℚ) (7006003940825,7009612167941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (57792711071/102789888000:ℚ) (2849911877963,2866369702281), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3157558305357,3174299728794)⟩,⟨powerIntervalFromScaled (384292445685466077/500000000000000000:ℚ) (6807932998533,6811721895371), powerIntervalFromScaled (813367431801392897/1000000000000000000:ℚ) (7395103905706,7398333849899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665)⟩,⟨powerIntervalFromScaled (341858746591916077/500000000000000000:ℚ) (5738296717967,5742910588274), powerIntervalFromScaled (730575195570392897/1000000000000000000:ℚ) (6321755550936,6325952066856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3367485522166,3384340565593), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3726346679999,3743258742041)⟩,⟨powerIntervalFromScaled (355844495023116077/500000000000000000:ℚ) (6084448742252,6088824829785), powerIntervalFromScaled (761610067381092897/1000000000000000000:ℚ) (6717870152671,6721738458881)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3157558305357,3174299728794), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3824404798729,3841304182768)⟩,⟨powerIntervalFromScaled (713733068281858733/1000000000000000000:ℚ) (6109994288797,6114351679560), powerIntervalFromScaled (799815538582415971/1000000000000000000:ℚ) (7215803417865,7219211451927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856)⟩,⟨powerIntervalFromScaled (625378560573058733/1000000000000000000:ℚ) (5037321445564,5042322254525), powerIntervalFromScaled (714958559848715971/1000000000000000000:ℚ) (6125325856749,6129671952146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3726346679999,3743258742041), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553)⟩,⟨powerIntervalFromScaled (645865725103358733/1000000000000000000:ℚ) (5280197677039,5285079462457), powerIntervalFromScaled (742936701118215971/1000000000000000000:ℚ) (6478621418605,6482692130590)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3824404798729,3841304182768), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280)⟩,⟨powerIntervalFromScaled (576978279994270289/1000000000000000000:ℚ) (4478109428146,4483318431845), powerIntervalFromScaled (372624760063662769/500000000000000000:ℚ) (6508105201136,6512151650425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (328417361984562769/500000000000000000:ℚ) (5411709714513,5416520258870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (338671616031012769/500000000000000000:ℚ) (5660313673615,5664977008246)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9321641268000,9324645474647)⟩,⟨powerIntervalFromScaled (1952254525353/10000000000000:ℚ) (919590984033,922772062218), powerIntervalFromScaled (161642064486101851/250000000000000000:ℚ) (5288590014054,5293467393554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809)⟩,⟨powerIntervalFromScaled (1030443187191/10000000000000:ℚ) (361573361247,363314550821), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373)⟩,⟨powerIntervalFromScaled (387518324627/10000000000000:ℚ) (86643437502,87240848062), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9321641268000,9324645474647), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14449394352153,14473923679638)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (223055311990679971/500000000000000000:ℚ) (3075355750874,3080607749187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (176871749264979971/500000000000000000:ℚ) (2191345223816,2196164300039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251656720045235033/500000000000000000:ℚ) (3668064192964,3673391443143)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14449394352153,14473923679638), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17468818282591,17513782376730)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14993376088057299/40000000000000000:ℚ) (2384800698565,2389752637839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17553893919481299/40000000000000000:ℚ) (3002485921366,3007717841764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569)⟩,⟨powerIntervalFromScaled (147518178328718643/1000000000000000000:ℚ) (610695967895,613171593906), powerIntervalFromScaled (26449617807413299/40000000000000000:ℚ) (5464818309408,5469598767852)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17468818282591,17513782376730), powerIntervalFromScaled (69242860141/51394944000:ℚ) (19094860277954,19151863197402)⟩,⟨powerIntervalFromScaled (11907497066419933/100000000000000000:ℚ) (446612943010,448626501649), powerIntervalFromScaled (382726459271955381/1000000000000000000:ℚ) (2458505594008,2463502069700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119)⟩,⟨powerIntervalFromScaled (18262542514959933/100000000000000000:ℚ) (834193651738,837197386302), powerIntervalFromScaled (438606877543655381/1000000000000000000:ℚ) (3000082810030,3005314025031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667)⟩,⟨powerIntervalFromScaled (40333403994599933/100000000000000000:ℚ) (2654260972423,2659360446670), powerIntervalFromScaled (694854625398455381/1000000000000000000:ℚ) (5875353790479,5879877024800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (69242860141/51394944000:ℚ) (19094860277954,19151863197402), powerIntervalFromScaled (720253777/513949440:ℚ) (20799187472710,20869498881302)⟩,⟨powerIntervalFromScaled (11109145673922453/62500000000000000:ℚ) (801838039645,804771336167), powerIntervalFromScaled (115253357330378077/250000000000000000:ℚ) (3226583246937,3231869003482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895)⟩,⟨powerIntervalFromScaled (14575073982897453/62500000000000000:ℚ) (1192236553115,1195911342068), powerIntervalFromScaled (126940239820203077/250000000000000000:ℚ) (3715509986077,3720836944956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974)⟩,⟨powerIntervalFromScaled (30463001742172453/62500000000000000:ℚ) (3499970783048,3505291838206), powerIntervalFromScaled (200015882722178077/250000000000000000:ℚ) (7219072031711,7222476876385)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20799187472710,20869498881302), powerIntervalFromScaled (146833272959/102789888000:ℚ) (21680873122496,21758327472782)⟩,⟨powerIntervalFromScaled (292228504746892673/1000000000000000000:ℚ) (1657722306359,1662038917153), powerIntervalFromScaled (445828295761058421/1000000000000000000:ℚ) (3072512970733,3077764233008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621)⟩,⟨powerIntervalFromScaled (338602456945792673/1000000000000000000:ℚ) (2055689107162,2060400379398), powerIntervalFromScaled (487630808444958421/1000000000000000000:ℚ) (3502307974626,3507629194740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25180573788751,25287963198791)⟩,⟨powerIntervalFromScaled (628467255951292673/1000000000000000000:ℚ) (5073706647721,5078690684978), powerIntervalFromScaled (798791868361958421/1000000000000000000:ℚ) (7202316077105,7205737248950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (146833272959/102789888000:ℚ) (21680873122496,21758327472782), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22582326074308,22667255735764)⟩,⟨powerIntervalFromScaled (64353099056555993/200000000000000000:ℚ) (1908091224686,1912670435449), powerIntervalFromScaled (480662598802072461/1000000000000000000:ℚ) (3429438119478,3434753126973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052)⟩,⟨powerIntervalFromScaled (72645262751095993/200000000000000000:ℚ) (2277686946510,2282568253079), powerIntervalFromScaled (517265936030872461/1000000000000000000:ℚ) (3817550506589,3822873882946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25180573788751,25287963198791), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627)⟩,⟨powerIntervalFromScaled (134347112381655993/200000000000000000:ℚ) (5591988112357,5596693509288), powerIntervalFromScaled (847842652588372461/1000000000000000000:ℚ) (7857435396402,7860177493055)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22582326074308,22667255735764), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23503609517117,23596351707533)⟩,⟨powerIntervalFromScaled (350580247713488219/1000000000000000000:ℚ) (2162778640864,2167576052581), powerIntervalFromScaled (102960793648001847/200000000000000000:ℚ) (3791036469671,3796361160739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432)⟩,⟨powerIntervalFromScaled (386877826278988219/1000000000000000000:ℚ) (2497558677821,2502577448517), powerIntervalFromScaled (109190534705981847/200000000000000000:ℚ) (4130743875408,4136032044058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383)⟩,⟨powerIntervalFromScaled (714578061207588219/1000000000000000000:ℚ) (6120564313848,6124913923208), powerIntervalFromScaled (179300900125001847/200000000000000000:ℚ) (8524859987446,8526829008856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23503609517117,23596351707533), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24444785671813,24545682395476)⟩,⟨powerIntervalFromScaled (378661705639933433/1000000000000000000:ℚ) (2420455971506,2425429861257), powerIntervalFromScaled (548239903297180667/1000000000000000000:ℚ) (4156048581854,4161332369508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432), powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009)⟩,⟨powerIntervalFromScaled (409544731918333433/1000000000000000000:ℚ) (2714178266969,2719305014934), powerIntervalFromScaled (573677247550480667/1000000000000000000:ℚ) (4440731856945,4445951306420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297)⟩,⟨powerIntervalFromScaled (756984609375033433/1000000000000000000:ℚ) (6658352695231,6662272522057), powerIntervalFromScaled (944765884579280667/1000000000000000000:ℚ) (9203496835345,9204602312081)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24444785671813,24545682395476), powerIntervalFromScaled (313144168831/205579776000:ℚ) (24922852703372,25027956424606)⟩,⟨powerIntervalFromScaled (219865982093109271/500000000000000000:ℚ) (3011331444282,3016565937184), powerIntervalFromScaled (2078994771731373/3906250000000000:ℚ) (3979872008855,3985181594873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619)⟩,⟨powerIntervalFromScaled (232473971876059271/500000000000000000:ℚ) (3266889446905,3272182449081), powerIntervalFromScaled (17334614405141609/31250000000000000:ℚ) (4227867636862,4233137780873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28926552901299,29068490122615)⟩,⟨powerIntervalFromScaled (416339100011109271/500000000000000000:ℚ) (7652982860611,7655945685256), powerIntervalFromScaled (29258625980129109/31250000000000000:ℚ) (9082930307882,9084194643554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (313144168831/205579776000:ℚ) (24922852703372,25027956424606), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25405915823312,25515313811060)⟩,⟨powerIntervalFromScaled (56725743174852359/125000000000000000:ℚ) (3153158782958,3158429460950), powerIntervalFromScaled (273900050275483289/500000000000000000:ℚ) (4151179050749,4156463698826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713)⟩,⟨powerIntervalFromScaled (59511669146702359/125000000000000000:ℚ) (3381918523776,3387228275752), powerIntervalFromScaled (283634053358133289/500000000000000000:ℚ) (4368444124036,4373682480811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28926552901299,29068490122615), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487)⟩,⟨powerIntervalFromScaled (106771995648939859/125000000000000000:ℚ) (7943325251087,7945972315105), powerIntervalFromScaled (479728729996833289/500000000000000000:ℚ) (9413316204747,9414139797498)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25405915823312,25515313811060), powerIntervalFromScaled (318709203949/205579776000:ℚ) (25893982551004,26007762655953)⟩,⟨powerIntervalFromScaled (467692140998239121/1000000000000000000:ℚ) (3295094995439,3300392639389), powerIntervalFromScaled (17599783786837339/31250000000000000:ℚ) (4322677602408,4327927036837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404)⟩,⟨powerIntervalFromScaled (486987420561339121/1000000000000000000:ℚ) (3495559532615,3500880270278), powerIntervalFromScaled (9055926459748357/15625000000000000:ℚ) (4507630210752,4512830645203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30048406261026,30201143335697)⟩,⟨powerIntervalFromScaled (875560836273339121/1000000000000000000:ℚ) (8235503666944,8237817485715), powerIntervalFromScaled (30704098411037339/31250000000000000:ℚ) (9745840282316,9746203357619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (318709203949/205579776000:ℚ) (25893982551004,26007762655953), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26387060351051,26505311002101)⟩,⟨powerIntervalFromScaled (96277860466010717/200000000000000000:ℚ) (3437015003867,3442330760915), powerIntervalFromScaled (9037503639039631/15625000000000000:ℚ) (4494240618445,4499444974375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741)⟩,⟨powerIntervalFromScaled (99525751174890717/200000000000000000:ℚ) (3607701268697,3613027604288), powerIntervalFromScaled (9244370307227131/15625000000000000:ℚ) (4645308836232,4650465640805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30048406261026,30201143335697), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560)⟩,⟨powerIntervalFromScaled (179366334666450717/200000000000000000:ℚ) (8529405134007,8531368624893), powerIntervalFromScaled (31421745163888637/31250000000000000:ℚ) (10080269705647,10080386494733)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26387060351051,26505311002101), powerIntervalFromScaled (324274239067/205579776000:ℚ) (26885156634154,27007966834944)⟩,⟨powerIntervalFromScaled (247448101607093219/500000000000000000:ℚ) (3578798277547,3584123659258), powerIntervalFromScaled (593420209960564937/1000000000000000000:ℚ) (4665745132275,4670894953236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741), powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356)⟩,⟨powerIntervalFromScaled (254007996441793219/500000000000000000:ℚ) (3718236491182,3723563406576), powerIntervalFromScaled (603447830201764937/1000000000000000000:ℚ) (4781366650309,4786474538175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31193308176776,31357267921970)⟩,⟨powerIntervalFromScaled (458993679071943219/500000000000000000:ℚ) (8824919570585,8826516051622), powerIntervalFromScaled (1028350318663164937/1000000000000000000:ℚ) (10416225970141,10416841544129)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (324274239067/205579776000:ℚ) (26885156634154,27007966834944), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27388278757969,27515738083448)⟩,⟨powerIntervalFromScaled (508211639184729311/1000000000000000000:ℚ) (3720328528021,3725655408087), powerIntervalFromScaled (608251690568250761/1000000000000000000:ℚ) (4837072007949,4842158243056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100)⟩,⟨powerIntervalFromScaled (518147788385029311/1000000000000000000:ℚ) (3827061739843,3832384579547), powerIntervalFromScaled (615002215133450761/1000000000000000000:ℚ) (4915693854180,4920747952209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31193308176776,31357267921970), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423)⟩,⟨powerIntervalFromScaled (939026793446929311/1000000000000000000:ℚ) (9121939627632,9123152816094), powerIntervalFromScaled (1051093362965750761/1000000000000000000:ℚ) (10753961882052,10755094736332)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27388278757969,27515738083448), powerIntervalFromScaled (656896030811/411159552000:ℚ) (27641726795111,27771544451148)⟩,⟨powerIntervalFromScaled (540016162170877449/1000000000000000000:ℚ) (4065293447435,4070591903843), powerIntervalFromScaled (597184559090257823/1000000000000000000:ℚ) (4709044514196,4714179111527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27692131115646,27822419074927)⟩,⟨powerIntervalFromScaled (546704556856677449/1000000000000000000:ℚ) (4139056937230,4144343691312), powerIntervalFromScaled (602272021468157823/1000000000000000000:ℚ) (4767763063409,4772876096807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32067150943476,32239808354458)⟩,⟨powerIntervalFromScaled (978630637634977449/1000000000000000000:ℚ) (9689373071836,9689815520701), powerIntervalFromScaled (1044010949421257823/1000000000000000000:ℚ) (10648424433534,10649393968644)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (656896030811/411159552000:ℚ) (27641726795111,27771544451148), powerIntervalFromScaled (65967854837/41115955200:ℚ) (27896434027935,28028632620980)⟩,⟨powerIntervalFromScaled (34167451905122761/62500000000000000:ℚ) (4138776834961,4144063637099), powerIntervalFromScaled (302152775608550909/500000000000000000:ℚ) (4791297812416,4796401908474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27692131115646,27822419074927), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659)⟩,⟨powerIntervalFromScaled (34482478908466511/62500000000000000:ℚ) (4194640170587,4199916848138), powerIntervalFromScaled (303856792092500909/500000000000000000:ℚ) (4830822031953,4835910742850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32067150943476,32239808354458), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016)⟩,⟨powerIntervalFromScaled (61826352832404011/62500000000000000:ℚ) (9842938410780,9843163895470), powerIntervalFromScaled (527567984610350909/500000000000000000:ℚ) (10814348671458,10815575651376)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (27896434027935,28028632620980), powerIntervalFromScaled (662461065929/411159552000:ℚ) (28152401361596,28287003568568)⟩,⟨powerIntervalFromScaled (27664696821540891/50000000000000000:ℚ) (4212136275136,4217409559691), powerIntervalFromScaled (122275704090408001/200000000000000000:ℚ) (4873439776067,4878511373624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659), powerIntervalFromScaled (649651937/403097600:ℚ) (28169363876626,28304125750519)⟩,⟨powerIntervalFromScaled (27833516318345891/50000000000000000:ℚ) (4249738035773,4255003673031), powerIntervalFromScaled (122618147729428001/200000000000000000:ℚ) (4893390749056,4898454149671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32656950530310,32835541264737)⟩,⟨powerIntervalFromScaled (49989158035075891/50000000000000000:ℚ) (9996832505845,9996837088653), powerIntervalFromScaled (213246458013788001/200000000000000000:ℚ) (10980646228814,10982134940326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (662461065929/411159552000:ℚ) (28152401361596,28287003568568), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (279930068079687231/500000000000000000:ℚ) (4285358603886,4290616552736), powerIntervalFromScaled (309201655487114031/500000000000000000:ℚ) (4955456844972,4960493995260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28169363876626,28304125750519), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (280778193831187231/500000000000000000:ℚ) (4304338783206,4309592460180), powerIntervalFromScaled (309201655487114031/500000000000000000:ℚ) (4955456844972,4960493995260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32656950530310,32835541264737), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (505157526515387231/500000000000000000:ℚ) (10150822608626,10151042815501), powerIntervalFromScaled (538649885149614031/500000000000000000:ℚ) (11147304255797,11149058933713)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T14Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T14Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (51813019/171316480:ℚ) (737555434563,746428597321)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (737555434563,746428597321), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1330293338382,1342659861980)⟩,⟨powerIntervalFromScaled (24335894799334953/62500000000000000:ℚ) (2521137158292,2526168960756), powerIntervalFromScaled (649164596075455381/1000000000000000000:ℚ) (5319641876583,5324502786833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026), powerIntervalFromScaled (649651937/2141456000:ℚ) (742502720449,751412358050)⟩,⟨powerIntervalFromScaled (28031191698897453/62500000000000000:ℚ) (3099438283286,3104696364685), powerIntervalFromScaled (692242700302755381/1000000000000000000:ℚ) (5843119081846,5847664052881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831), powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571)⟩,⟨powerIntervalFromScaled (23318269264391203/62500000000000000:ℚ) (2368626676355,2373568404604), powerIntervalFromScaled (641342025051355381/1000000000000000000:ℚ) (5226259168097,5231168809077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1330293338382,1342659861980), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119)⟩,⟨powerIntervalFromScaled (507982239420618643/1000000000000000000:ℚ) (3717875604513,3723202525828), powerIntervalFromScaled (29832273227609299/40000000000000000:ℚ) (6515216099614,6519256668288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (742502720449,751412358050), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (580733346755918643/1000000000000000000:ℚ) (4520747979329,4525944516112), powerIntervalFromScaled (32183435699341299/40000000000000000:ℚ) (7278759946445,7282106174662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (480070865045818643/1000000000000000000:ℚ) (3423272378477,3428586758143), powerIntervalFromScaled (29183843575889299/40000000000000000:ℚ) (6309382752721,6313588953768)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2582092869866,2598179999107)⟩,⟨powerIntervalFromScaled (308643624653970029/500000000000000000:ℚ) (4942397574438,4947440341911), powerIntervalFromScaled (5704436066868559/7812500000000000:ℚ) (6316606642779,6320807193397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164)⟩,⟨powerIntervalFromScaled (347986377901120029/500000000000000000:ℚ) (5889170130228,5893683969445), powerIntervalFromScaled (12541722822358993/15625000000000000:ℚ) (7253457754671,7256828917616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382)⟩,⟨powerIntervalFromScaled (291154066740220029/500000000000000000:ℚ) (4538667481692,4543858605119), powerIntervalFromScaled (10973732130140243/15625000000000000:ℚ) (5967780229268,5972239724886)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2582092869866,2598179999107), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2834537755914,2850977536896)⟩,⟨powerIntervalFromScaled (655044386008336277/1000000000000000000:ℚ) (5390174958160,5394997487544), powerIntervalFromScaled (711225040958025311/1000000000000000000:ℚ) (6078655314481,6083035620670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2021928448834,2036809179168)⟩,⟨powerIntervalFromScaled (736461221781136277/1000000000000000000:ℚ) (6396297166897,6400434594952), powerIntervalFromScaled (789722362497025311/1000000000000000000:ℚ) (7083169464665,7086705101335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162)⟩,⟨powerIntervalFromScaled (616211500181736277/1000000000000000000:ℚ) (4929820303297,4934868433453), powerIntervalFromScaled (676291929600525311/1000000000000000000:ℚ) (5647484356901,5652155680853)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2834537755914,2850977536896), powerIntervalFromScaled (117713675351/205579776000:ℚ) (2965551280024,2982132754676)⟩,⟨powerIntervalFromScaled (167447266697781503/250000000000000000:ℚ) (5568332699613,5573052378583), powerIntervalFromScaled (698949275031229533/1000000000000000000:ℚ) (5925999773407,5930488339778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2021928448834,2036809179168), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2139727092427,2154914959800)⟩,⟨powerIntervalFromScaled (188127711569681503/250000000000000000:ℚ) (6600946359689,6604915150983), powerIntervalFromScaled (780210205739229533/1000000000000000000:ℚ) (6958883494130,6962535444576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880)⟩,⟨powerIntervalFromScaled (157237138917681503/250000000000000000:ℚ) (5079383851104,5084365237356), powerIntervalFromScaled (660150734841029533/1000000000000000000:ℚ) (5451667213960,5456455192290)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (117713675351/205579776000:ℚ) (2965551280024,2982132754676), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3099774866525,3116473946271)⟩,⟨powerIntervalFromScaled (669383509088855743/1000000000000000000:ℚ) (5563408011832,5568130645843), powerIntervalFromScaled (349109339615964671/500000000000000000:ℚ) (5916953118167,5921447923183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2139727092427,2154914959800), powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977)⟩,⟨powerIntervalFromScaled (753369127418255743/1000000000000000000:ℚ) (6611947472845,6615906936507), powerIntervalFromScaled (390400548995814671/500000000000000000:ℚ) (6966583863045,6970228699723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271)⟩,⟨powerIntervalFromScaled (626481265388855743/1000000000000000000:ℚ) (5050301957782,5055296826870), powerIntervalFromScaled (328702883572464671/500000000000000000:ℚ) (5418584099313,5423390791658)⟩⟩])))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3099774866525,3116473946271), powerIntervalFromScaled (4901722849/8223191040:ℚ) (3237220270443,3254012129225)⟩,⟨powerIntervalFromScaled (20876953094210009/31250000000000000:ℚ) (5547376519027,5552108728981), powerIntervalFromScaled (348286744924129009/500000000000000000:ℚ) (5896597413500,5901106182790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2386197299757,2401933105127)⟩,⟨powerIntervalFromScaled (23539700044516259/31250000000000000:ℚ) (6610681747420,6614642285615), powerIntervalFromScaled (390218261625129009/500000000000000000:ℚ) (6961832493296,6965481720847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467)⟩,⟨powerIntervalFromScaled (19470131562203759/31250000000000000:ℚ) (5009877386158,5014890594072), powerIntervalFromScaled (326845733654029009/500000000000000000:ℚ) (5373919599488,5378751093298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (4901722849/8223191040:ℚ) (3237220270443,3254012129225), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3377899054593,3394758138755)⟩,⟨powerIntervalFromScaled (41614317128375779/62500000000000000:ℚ) (5520305377269,5525053605181), powerIntervalFromScaled (173504265608867929/250000000000000000:ℚ) (5865011031583,5869541268230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2386197299757,2401933105127), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921)⟩,⟨powerIntervalFromScaled (47013579346088279/62500000000000000:ℚ) (6597184734070,6601156708694), powerIntervalFromScaled (194779839876017929/250000000000000000:ℚ) (6944674902344,6948339946647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256)⟩,⟨powerIntervalFromScaled (38665014075244529/62500000000000000:ℚ) (4958230426264,4963266377138), powerIntervalFromScaled (162252742711717929/250000000000000000:ℚ) (5317802943367,5322664836266)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3377899054593,3394758138755), powerIntervalFromScaled (42457489033/68526592000:ℚ) (3521822596419,3538722634270)⟩,⟨powerIntervalFromScaled (331343217211270643/500000000000000000:ℚ) (5482284556198,5487054956581), powerIntervalFromScaled (345276468198157543/500000000000000000:ℚ) (5822294922971,5826853799649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2647273275569,2663461892369)⟩,⟨powerIntervalFromScaled (375106254306320643/500000000000000000:ℚ) (6571515639000,6575509253595), powerIntervalFromScaled (388426341461557543/500000000000000000:ℚ) (6915180090180,6918872181013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4016022258369,4032863848028)⟩,⟨powerIntervalFromScaled (306636156523370643/500000000000000000:ℚ) (4895507983350,4900570507176), powerIntervalFromScaled (321683800520907543/500000000000000000:ℚ) (5250389598423,5255286876716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (42457489033/68526592000:ℚ) (3521822596419,3538722634270), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3669002094468,3685916105544)⟩,⟨powerIntervalFromScaled (65863795422771571/100000000000000000:ℚ) (5433426903018,5438225235308), powerIntervalFromScaled (686184848197379289/1000000000000000000:ℚ) (5768572698310,5773166950527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2647273275569,2663461892369), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963)⟩,⟨powerIntervalFromScaled (74725908158581571/100000000000000000:ℚ) (6533757323254,6537782505845), powerIntervalFromScaled (773639780282379289/1000000000000000000:ℚ) (6873440560323,6877170615009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4016022258369,4032863848028), powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300)⟩,⟨powerIntervalFromScaled (60694365285211571/100000000000000000:ℚ) (4821883899422,4826976130636), powerIntervalFromScaled (636764882002379289/1000000000000000000:ℚ) (5171861587615,5176798505753)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3669002094468,3685916105544), powerIntervalFromScaled (132201862973/205579776000:ℚ) (3819448574514,3836348878554)⟩,⟨powerIntervalFromScaled (653687194209078597/1000000000000000000:ℚ) (5373868282616,5378699804614), powerIntervalFromScaled (680916746528081651/1000000000000000000:ℚ) (5703990783410,5708626603878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2923080813315,2939619324979)⟩,⟨powerIntervalFromScaled (743360149566578597/1000000000000000000:ℚ) (6484016374385,6488082661246), powerIntervalFromScaled (769484163391881651/1000000000000000000:ℚ) (6819572411636,6823350919699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4360010779934,4376644681824)⟩,⟨powerIntervalFromScaled (599657613882078597/1000000000000000000:ℚ) (4737559383637,4742683640571), powerIntervalFromScaled (629206553684981651/1000000000000000000:ℚ) (5082427908556,5087407869587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (132201862973/205579776000:ℚ) (3819448574514,3836348878554), powerIntervalFromScaled (263954041/403097600:ℚ) (3973172895365,3990031121017)⟩,⟨powerIntervalFromScaled (647837916346398763/1000000000000000000:ℚ) (5303767796671,5308637159046), powerIntervalFromScaled (674752809776864339/1000000000000000000:ℚ) (5628718651144,5633401585300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2923080813315,2939619324979), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976)⟩,⟨powerIntervalFromScaled (738519085850498763/1000000000000000000:ℚ) (6422423252567,6426539672901), powerIntervalFromScaled (764389585896764339/1000000000000000000:ℚ) (6753715503642,6757552412455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4360010779934,4376644681824), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322)⟩,⟨powerIntervalFromScaled (591417769815898763/1000000000000000000:ℚ) (4642763559628,4647921224891), powerIntervalFromScaled (620696589234864339/1000000000000000000:ℚ) (4982325062749,4987350499788)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (3973172895365,3990031121017), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4290497692678,4307183925112)⟩,⟨powerIntervalFromScaled (625072992944424383/1000000000000000000:ℚ) (5033726315163,5038728760703), powerIntervalFromScaled (337728351955685033/500000000000000000:ℚ) (5637298429557,5641976066676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976), powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693)⟩,⟨powerIntervalFromScaled (717638245886324383/1000000000000000000:ℚ) (6158892384027,6163213556111), powerIntervalFromScaled (383059650266485033/500000000000000000:ℚ) (6776052680302,6779869884498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (563705114257224383/1000000000000000000:ℚ) (4328419878039,4333667960875), powerIntervalFromScaled (309499226370135033/500000000000000000:ℚ) (4962425165618,4967459298245)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4290497692678,4307183925112), powerIntervalFromScaled (72137676329/102789888000:ℚ) (4621060220199,4637452887437)⟩,⟨powerIntervalFromScaled (152065526455048149/250000000000000000:ℚ) (4837193003736,4842279190798), powerIntervalFromScaled (657593695512711463/1000000000000000000:ℚ) (5420847037973,5425652459537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693), powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403)⟩,⟨powerIntervalFromScaled (175633143205898149/250000000000000000:ℚ) (5970433285844,5974890921156), powerIntervalFromScaled (750175718065911463/1000000000000000000:ℚ) (6571044865393,6575038875515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (6394618467/8565824000:ℚ) (5287363513797,5302842336181)⟩,⟨powerIntervalFromScaled (135430790236448149/250000000000000000:ℚ) (4084079429405,4089375087885), powerIntervalFromScaled (596162582883611463/1000000000000000000:ℚ) (4697276770414,4702415562381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (72137676329/102789888000:ℚ) (4621060220199,4637452887437), powerIntervalFromScaled (12425395711/17131648000:ℚ) (4964941865730,4980914155496)⟩,⟨powerIntervalFromScaled (293961724350366077/500000000000000000:ℚ) (4602745846477,4607916777752), powerIntervalFromScaled (636252597577792897/1000000000000000000:ℚ) (5165784465753,5170724379978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665)⟩,⟨powerIntervalFromScaled (341858746591916077/500000000000000000:ℚ) (5738296717967,5742910588274), powerIntervalFromScaled (730575195570392897/1000000000000000000:ℚ) (6321755550936,6325952066856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/8565824000:ℚ) (5287363513797,5302842336181), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5685515932733,5700261635007)⟩,⟨powerIntervalFromScaled (257994350374816077/500000000000000000:ℚ) (3803788109673,3809112201821), powerIntervalFromScaled (569622268217992897/1000000000000000000:ℚ) (4394952857208,4400184479901)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (4964941865730,4980914155496), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5692977165982,5707707882370)⟩,⟨powerIntervalFromScaled (527092698321658733/1000000000000000000:ℚ) (3923957792605,3929273230677), powerIntervalFromScaled (619077182545115971/1000000000000000000:ℚ) (4963347218517,4968380950784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856)⟩,⟨powerIntervalFromScaled (625378560573058733/1000000000000000000:ℚ) (5037321445564,5042322254525), powerIntervalFromScaled (714958559848715971/1000000000000000000:ℚ) (6125325856749,6129671952146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5685515932733,5700261635007), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6528986649036,6541767604579)⟩,⟨powerIntervalFromScaled (443686726100758733/1000000000000000000:ℚ) (3050976404340,3056221966551), powerIntervalFromScaled (547019775844815971/1000000000000000000:ℚ) (4142543667027,4147829820606)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5692977165982,5707707882370), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (383043137958770289/1000000000000000000:ℚ) (2461477833879,2466476037792), powerIntervalFromScaled (279196141701012769/500000000000000000:ℚ) (4268955460436,4274217003196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (328417361984562769/500000000000000000:ℚ) (5411709714513,5416520258870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6528986649036,6541767604579), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (237395667548312769/500000000000000000:ℚ) (3368416039555,3373724122489)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (796751069/755808000:ℚ) (11212881686148,11218798593432)⟩,⟨powerIntervalFromScaled (7262675821/1250000000000:ℚ) (5418235928,5477522757), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809)⟩,⟨powerIntervalFromScaled (1030443187191/10000000000000:ℚ) (361573361247,363314550821), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11212881686148,11218798593432), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (210807755996935033/500000000000000000:ℚ) (2831829353300,2837004121622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (176871749264979971/500000000000000000:ℚ) (2191345223816,2196164300039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (336660527465435033/500000000000000000:ℚ) (5611279691885,5615973334296)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17350522305777,17394637227784)⟩,⟨powerIntervalFromScaled (37374160278980219/250000000000000000:ℚ) (622697694345,625204365178), powerIntervalFromScaled (14516795492273299/40000000000000000:ℚ) (2274880491624,2279759850971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (649651937/513949440:ℚ) (16627231323102,16666236574386)⟩,⟨powerIntervalFromScaled (17629412466030219/250000000000000000:ℚ) (207758835824,208926766348), powerIntervalFromScaled (11603192878681299/40000000000000000:ℚ) (1639946731171,1644242706022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267)⟩,⟨powerIntervalFromScaled (99854841522380219/250000000000000000:ℚ) (2616711846693,2621793233629), powerIntervalFromScaled (25475816162205299/40000000000000000:ℚ) (5173410303396,5178346456349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17350522305777,17394637227784), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18752087942307,18806497660749)⟩,⟨powerIntervalFromScaled (200685459310218643/1000000000000000000:ℚ) (957402739087,960658600031), powerIntervalFromScaled (26953467935483373/62500000000000000:ℚ) (2926911426921,2932119818892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16627231323102,16666236574386), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586)⟩,⟨powerIntervalFromScaled (128356361042718643/1000000000000000000:ℚ) (498367642099,500535114531), powerIntervalFromScaled (22874806521964623/62500000000000000:ℚ) (2303111316055,2308010035588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267), powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353)⟩,⟨powerIntervalFromScaled (472619098356418643/1000000000000000000:ℚ) (3345926985828,3351232114852), powerIntervalFromScaled (45532780720508373/62500000000000000:ℚ) (6295849920186,6300066674233)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18752087942307,18806497660749), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19474926161635,19534837805054)⟩,⟨powerIntervalFromScaled (295423334161508547/1000000000000000000:ℚ) (1684263894351,1688610804605), powerIntervalFromScaled (421023920037155381/1000000000000000000:ℚ) (2826026630583,2831199198823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18868338828291,18923624794384)⟩,⟨powerIntervalFromScaled (230646822675308547/1000000000000000000:ℚ) (1173207645989,1176851182220), powerIntervalFromScaled (359902618970155381/1000000000000000000:ℚ) (2247304744723,2252164703368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647)⟩,⟨powerIntervalFromScaled (590370910402408547/1000000000000000000:ℚ) (4630763238505,4635924934492), powerIntervalFromScaled (730325650196455381/1000000000000000000:ℚ) (6318601362441,6322800350712)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19474926161635,19534837805054), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20212526433158,20278180792257)⟩,⟨powerIntervalFromScaled (31968575856859933/100000000000000000:ℚ) (1890101706819,1894663715731), powerIntervalFromScaled (112483225294549547/250000000000000000:ℚ) (3113923982471,3119185592273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18868338828291,18923624794384), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119)⟩,⟨powerIntervalFromScaled (25902702523419933/100000000000000000:ℚ) (1389943630318,1393918286614), powerIntervalFromScaled (98295389991099547/250000000000000000:ℚ) (2557229491257,2562280624468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134)⟩,⟨powerIntervalFromScaled (62651843992789933/100000000000000000:ℚ) (5050739742216,5055734410132), powerIntervalFromScaled (192881451541474547/250000000000000000:ℚ) (6846020972264,6849775766920)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20212526433158,20278180792257), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20586875817269,20655492857310)⟩,⟨powerIntervalFromScaled (73690516160338869/200000000000000000:ℚ) (2325720155872,2330634018496), powerIntervalFromScaled (109903206730578077/250000000000000000:ℚ) (3010139679465,3015373827967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119), powerIntervalFromScaled (70812061133/51394944000:ℚ) (20046356034149,20110705569940)⟩,⟨powerIntervalFromScaled (62428163644978869/200000000000000000:ℚ) (1825292172585,1829790136166), powerIntervalFromScaled (96283524546328077/250000000000000000:ℚ) (2481131289260,2486140790268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167)⟩,⟨powerIntervalFromScaled (137484700424018869/200000000000000000:ℚ) (5783790688380,5788374992860), powerIntervalFromScaled (191862124452003077/250000000000000000:ℚ) (6793233459929,6797035435744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20586875817269,20655492857310), powerIntervalFromScaled (144578614439/102789888000:ℚ) (20964931812907,21036572958663)⟩,⟨powerIntervalFromScaled (190117973394694659/500000000000000000:ℚ) (2435170017190,2440152743036), powerIntervalFromScaled (28293970356995201/62500000000000000:ℚ) (3141975253618,3147243419191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (20046356034149,20110705569940), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763)⟩,⟨powerIntervalFromScaled (163091984238694659/500000000000000000:ℚ) (1946488465103,1951103573027), powerIntervalFromScaled (25034751863870201/62500000000000000:ℚ) (2627597207969,2632683918154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785)⟩,⟨powerIntervalFromScaled (352685577100294659/500000000000000000:ℚ) (6005706424482,6010139164806), powerIntervalFromScaled (49177930332757701/62500000000000000:ℚ) (7045525279791,7049096481406)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (20964931812907,21036572958663), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21346699708032,21421426788355)⟩,⟨powerIntervalFromScaled (195864570862841761/500000000000000000:ℚ) (2543441603804,2548485439967), powerIntervalFromScaled (3724055107392459/8000000000000000:ℚ) (3272628215477,3277922190540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20853108496908,20923851833259)⟩,⟨powerIntervalFromScaled (169997332485041761/500000000000000000:ℚ) (2068048067383,2072769685402), powerIntervalFromScaled (3325995143315659/8000000000000000:ℚ) (2774456973361,2779609227245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625)⟩,⟨powerIntervalFromScaled (361546103093691761/500000000000000000:ℚ) (6227388720598,6231658214694), powerIntervalFromScaled (6448183692408459/8000000000000000:ℚ) (7297759385978,7301086807074)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21346699708032,21421426788355), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21732184754080,21810059999582)⟩,⟨powerIntervalFromScaled (25183142111909953/62500000000000000:ℚ) (2650380291092,2655477931846), powerIntervalFromScaled (478020845271712161/1000000000000000000:ℚ) (3401938695790,3407250778953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20853108496908,20923851833259), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895)⟩,⟨powerIntervalFromScaled (22098197042384953/62500000000000000:ℚ) (2189785764902,2194603672432), powerIntervalFromScaled (430712263403012161/1000000000000000000:ℚ) (2921527155057,2926733763817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253)⟩,⟨powerIntervalFromScaled (46286553785034953/62500000000000000:ℚ) (6448683533154,6452778683008), powerIntervalFromScaled (824974757938812161/1000000000000000000:ℚ) (7549775756627,7552847018395)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21732184754080,21810059999582), powerIntervalFromScaled (296401322689/205579776000:ℚ) (22121392166511,22202478207279)⟩,⟨powerIntervalFromScaled (82767497978759519/200000000000000000:ℚ) (2755838204883,2760982784852), powerIntervalFromScaled (490243369210758421/1000000000000000000:ℚ) (3529753048867,3535076037553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21677049095386,21754472100802)⟩,⟨powerIntervalFromScaled (73382342791139519/200000000000000000:ℚ) (2311525610326,2316430003017), powerIntervalFromScaled (445442758563058421/1000000000000000000:ℚ) (3068632312880,3073882564248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865)⟩,⟨powerIntervalFromScaled (151569471570699519/200000000000000000:ℚ) (6669441314895,6673351601081), powerIntervalFromScaled (843700347969358421/1000000000000000000:ℚ) (7801418697495,7804222043449)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (22121392166511,22202478207279), powerIntervalFromScaled (39681156221/27410636800:ℚ) (22317393380248,22400108429148)⟩,⟨powerIntervalFromScaled (13708976351102469/31250000000000000:ℚ) (3000885866998,3006117318034), powerIntervalFromScaled (120578654563753379/250000000000000000:ℚ) (3446670326654,3451987003845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21677049095386,21754472100802), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21885726032515,21964864091921)⟩,⟨powerIntervalFromScaled (3080101063459211/7812500000000000:ℚ) (2567415182887,2572471637576), powerIntervalFromScaled (109697546133078379/250000000000000000:ℚ) (3001914610528,3007146363479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988)⟩,⟨powerIntervalFromScaled (24659882632008719/31250000000000000:ℚ) (7075229231030,7078772393484), powerIntervalFromScaled (209761905309753379/250000000000000000:ℚ) (7738650494957,7741521781447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (39681156221/27410636800:ℚ) (22317393380248,22400108429148), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22514327125350,22598686988686)⟩,⟨powerIntervalFromScaled (444049095500692673/1000000000000000000:ℚ) (3054617190454,3059863731683), powerIntervalFromScaled (488073625924859491/1000000000000000000:ℚ) (3506955035143,3512276576537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21885726032515,21964864091921), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621)⟩,⟨powerIntervalFromScaled (400882360727392673/1000000000000000000:ℚ) (2630724977591,2635813205258), powerIntervalFromScaled (445840187018359491/1000000000000000000:ℚ) (3072632687800,3077883981149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965)⟩,⟨powerIntervalFromScaled (797711636314092673/1000000000000000000:ℚ) (7188092142449,7191527130020), powerIntervalFromScaled (848098997152759491/1000000000000000000:ℚ) (7860906115392,7863644398089)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22514327125350,22598686988686), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22712194043871,22798214577250)⟩,⟨powerIntervalFromScaled (449336633638086591/1000000000000000000:ℚ) (3107897439120,3113157592861), powerIntervalFromScaled (493758482950672461/1000000000000000000:ℚ) (3566785929238,3572110815296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621), powerIntervalFromScaled (148770293573/102789888000:ℚ) (22306315725607,22388938491823)⟩,⟨powerIntervalFromScaled (407452051825386591/1000000000000000000:ℚ) (2693942144457,2699059897441), powerIntervalFromScaled (452830874407972461/1000000000000000000:ℚ) (3143266505779,3148534964375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860)⟩,⟨powerIntervalFromScaled (806248711798686591/1000000000000000000:ℚ) (7300745441747,7304069900507), powerIntervalFromScaled (857092578811672461/1000000000000000000:ℚ) (7982978134049,7985580870403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22712194043871,22798214577250), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22910994775712,22998691883911)⟩,⟨powerIntervalFromScaled (90909927631909831/200000000000000000:ℚ) (3160710272981,3165982614959), powerIntervalFromScaled (19974758085218803/40000000000000000:ℚ) (3626146004275,3631472773274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (22306315725607,22388938491823), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22518230090831,22602622633330)⟩,⟨powerIntervalFromScaled (82792361266629831/200000000000000000:ℚ) (2757047638495,2762192722461), powerIntervalFromScaled (18390481082894803/40000000000000000:ℚ) (3213796681378,3219079987522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025)⟩,⟨powerIntervalFromScaled (162945452525449831/200000000000000000:ℚ) (7413171866036,7416383513149), powerIntervalFromScaled (34641125653674803/40000000000000000:ℚ) (8104848661061,8107313383216)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22910994775712,22998691883911), powerIntervalFromScaled (604876135063/411159552000:ℚ) (23110729958644,23200119595469)⟩,⟨powerIntervalFromScaled (229843945842004003/500000000000000000:ℚ) (3213039684204,3218322842972), powerIntervalFromScaled (504904798535145943/1000000000000000000:ℚ) (3685018577836,3690345825299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22518230090831,22602622633330), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22731225203158,22817405885858)⟩,⟨powerIntervalFromScaled (210205711597954003/500000000000000000:ℚ) (2820022816682,2825193090443), powerIntervalFromScaled (466633427574045943/1000000000000000000:ℚ) (3284204211534,3289500104770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26778297853763,26900126231123)⟩,⟨powerIntervalFromScaled (411573541408054003/500000000000000000:ℚ) (7525354383320,7528451006655), powerIntervalFromScaled (874905462100545943/1000000000000000000:ℚ) (8226500034257,8228824348670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (23110729958644,23200119595469), powerIntervalFromScaled (607290833/411159552:ℚ) (23311400228317,23402498396471)⟩,⟨powerIntervalFromScaled (92950235779515993/200000000000000000:ℚ) (3264869988976,3270162645326), powerIntervalFromScaled (102073157893054961/200000000000000000:ℚ) (3743387282153,3748713660256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22731225203158,22817405885858), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052)⟩,⟨powerIntervalFromScaled (85360140669795993/200000000000000000:ℚ) (2882849423049,2888042798363), powerIntervalFromScaled (94688972124674961/200000000000000000:ℚ) (3354470459858,3359776736745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26778297853763,26900126231123), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143)⟩,⟨powerIntervalFromScaled (166301593681895993/200000000000000000:ℚ) (7637276187387,7640255645114), powerIntervalFromScaled (176744864126494961/200000000000000000:ℚ) (8347914814220,8350096401283)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23311400228317,23402498396471), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23513006218280,23605828969226)⟩,⟨powerIntervalFromScaled (469739286514550807/1000000000000000000:ℚ) (3316185819803,3321486706163), powerIntervalFromScaled (103150338881861847/200000000000000000:ℚ) (3801236056917,3806560273888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052), powerIntervalFromScaled (151368901321/102789888000:ℚ) (23160460855765,23250273155516)⟩,⟨powerIntervalFromScaled (433129449679150807/1000000000000000000:ℚ) (2945509574729,2950724016070), powerIntervalFromScaled (96039222607661847/200000000000000000:ℚ) (3424577144122,3429891657986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423)⟩,⟨powerIntervalFromScaled (839809717440450807/1000000000000000000:ℚ) (7748920692891,7751780913078), powerIntervalFromScaled (178496899725801847/200000000000000000:ℚ) (8469075779578,8471112393229)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23513006218280,23605828969226), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23715548559994,23810111993823)⟩,⟨powerIntervalFromScaled (474652003239680573/1000000000000000000:ℚ) (3366972118241,3372280018061), powerIntervalFromScaled (521062285002301883/1000000000000000000:ℚ) (3858549142473,3863869961983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (23160460855765,23250273155516), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23376702982244,23468358880836)⟩,⟨powerIntervalFromScaled (439397466988180573/1000000000000000000:ℚ) (3007985748885,3013219273202), powerIntervalFromScaled (486886973703601883/1000000000000000000:ℚ) (3494506324487,3499826985155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668)⟩,⟨powerIntervalFromScaled (848052129893880573/1000000000000000000:ℚ) (7860271530671,7863010510875), powerIntervalFromScaled (901185779886801883/1000000000000000000:ℚ) (8589965922470,8591855389799)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23715548559994,23810111993823), powerIntervalFromScaled (614534926811/411159552000:ℚ) (23919027882847,24015348148145)⟩,⟨powerIntervalFromScaled (95897823946345191/200000000000000000:ℚ) (3417214128024,3422527875152), powerIntervalFromScaled (526297334986934173/1000000000000000000:ℚ) (3915311073390,3920627313928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23376702982244,23468358880836), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23594029028265,23687547133602)⟩,⟨powerIntervalFromScaled (89120912391345191/200000000000000000:ℚ) (3070260770461,3075511446905), powerIntervalFromScaled (493517233532634173/1000000000000000000:ℚ) (3564240392453,3569565165965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970)⟩,⟨powerIntervalFromScaled (171247001534005191/200000000000000000:ℚ) (7971312543257,7973928350110), powerIntervalFromScaled (909827950269434173/1000000000000000000:ℚ) (8710568444228,8712308665083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (23919027882847,24015348148145), powerIntervalFromScaled (51412468729/34263296000:ℚ) (24123444814171,24221538107887)⟩,⟨powerIntervalFromScaled (484250428567388219/1000000000000000000:ℚ) (3466897388570,3472215866615), powerIntervalFromScaled (531456620174268387/1000000000000000000:ℚ) (3971506672360,3976817206600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23594029028265,23687547133602), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432)⟩,⟨powerIntervalFromScaled (451750543109188219/1000000000000000000:ℚ) (3132317800664,3137583750305), powerIntervalFromScaled (500086685428768387/1000000000000000000:ℚ) (3633762060437,3639088968753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826)⟩,⟨powerIntervalFromScaled (864358154548988219/1000000000000000000:ℚ) (8082027780569,8084518549357), powerIntervalFromScaled (918410797668168387/1000000000000000000:ℚ) (8830866751211,8832455697794)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (24123444814171,24221538107887), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24328799979255,24428682546569)⟩,⟨powerIntervalFromScaled (488935724207152663/1000000000000000000:ℚ) (3516007728841,3521329870526), powerIntervalFromScaled (536539918406480667/1000000000000000000:ℚ) (4027121044418,4032424798581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432), powerIntervalFromScaled (51322503023/34263296000:ℚ) (24031936020452,24129234604995)⟩,⟨powerIntervalFromScaled (457835220780152663/1000000000000000000:ℚ) (3194140326158,3199419721683), powerIntervalFromScaled (506595124249080667/1000000000000000000:ℚ) (3703054351973,3708381472652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157)⟩,⟨powerIntervalFromScaled (872421376156652663/1000000000000000000:ℚ) (8192401495788,8194765430032), powerIntervalFromScaled (926934111965280667/1000000000000000000:ℚ) (8950844450824,8952280167288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24328799979255,24428682546569), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24535094001358,24636782135554)⟩,⟨powerIntervalFromScaled (19741792118429123/40000000000000000:ℚ) (3564531261521,3569856048027), powerIntervalFromScaled (541547009520094017/1000000000000000000:ℚ) (4082139571473,4087435524669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (24031936020452,24129234604995), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033)⟩,⟨powerIntervalFromScaled (18554336283217123/40000000000000000:ℚ) (3255712148879,3261003214273), powerIntervalFromScaled (513042346767994017/1000000000000000000:ℚ) (3772100592448,3777426058324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325)⟩,⟨powerIntervalFromScaled (35216979197209123/40000000000000000:ℚ) (8302418141397,8304653512424), powerIntervalFromScaled (935397684997194017/1000000000000000000:ℚ) (9070485347695,9071765949729)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (221/256:ℚ) (7257917582584,7268595638701)⟩ ![
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24535094001358,24636782135554), powerIntervalFromScaled (1245972739181/822319104000:ℚ) (24638593278010,24741190320624)⟩,⟨powerIntervalFromScaled (506147138555126931/1000000000000000000:ℚ) (3698271639851,3703598806561), powerIntervalFromScaled (268006476483464189/500000000000000000:ℚ) (4021344395205,4026648905595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033), powerIntervalFromScaled (103294657983/68526592000:ℚ) (24363217379700,24463400618418)⟩,⟨powerIntervalFromScaled (477889591466026931/1000000000000000000:ℚ) (3400574227013,3405886156721), powerIntervalFromScaled (254116991373164189/500000000000000000:ℚ) (3720567470308,3725894346230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325), powerIntervalFromScaled (333424429757/205579776000:ℚ) (28558602522737,28697041269329)⟩,⟨powerIntervalFromScaled (896436950687426931/1000000000000000000:ℚ) (8523921665831,8525891828552), powerIntervalFromScaled (465799023918714189/500000000000000000:ℚ) (9016711771373,9018062374825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7257917582584,7268595638701), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (1245972739181/822319104000:ℚ) (24638593278010,24741190320624), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24742327501728,24845837544061)⟩,⟨powerIntervalFromScaled (25421369531002717/50000000000000000:ℚ) (3722635978472,3727962817598), powerIntervalFromScaled (67303205816960613/125000000000000000:ℚ) (4047814002970,4053114949922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103294657983/68526592000:ℚ) (24363217379700,24463400618418), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24474188087769,24575342307385)⟩,⟨powerIntervalFromScaled (24044490039452717/50000000000000000:ℚ) (3431806446052,3437121690438), powerIntervalFromScaled (63922015358510613/125000000000000000:ℚ) (3754217705338,3759543776658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333424429757/205579776000:ℚ) (28558602522737,28697041269329), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154)⟩,⟨powerIntervalFromScaled (45021415754637717/50000000000000000:ℚ) (8579420719061,8581323120303), powerIntervalFromScaled (116968660218123113/125000000000000000:ℚ) (9075466344031,9076740438543)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (223/256:ℚ) (7401870405790,7412092458746)⟩ ![
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24742327501728,24845837544061), powerIntervalFromScaled (250160427011/164463820800:ℚ) (24846296749856,24950723889184)⟩,⟨powerIntervalFromScaled (255344247846236163/500000000000000000:ℚ) (3746845507909,3752171792976), powerIntervalFromScaled (540819144498076241/1000000000000000000:ℚ) (4074127081184,4079424237546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24474188087769,24575342307385), powerIntervalFromScaled (311183277823/205579776000:ℚ) (24585430751482,24687560679215)⟩,⟨powerIntervalFromScaled (241937277148286163/500000000000000000:ℚ) (3462967000701,3468285142215), powerIntervalFromScaled (514502823501176241/1000000000000000000:ℚ) (3787797310137,3793122143466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154), powerIntervalFromScaled (111574577877/68526592000:ℚ) (28800649205482,28941386869008)⟩,⟨powerIntervalFromScaled (452202282091686163/500000000000000000:ℚ) (8634822439765,8636656680846), powerIntervalFromScaled (939885442480476241/1000000000000000000:ℚ) (9134127163331,9135324322588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7401870405790,7412092458746), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (250160427011/164463820800:ℚ) (24846296749856,24950723889184), powerIntervalFromScaled (39163026031/25697472000:ℚ) (24950501099614,25055849439182)⟩,⟨powerIntervalFromScaled (512930428913833433/1000000000000000000:ℚ) (3770898585095,3776224095518), powerIntervalFromScaled (54319342012766749/100000000000000000:ℚ) (4100281912456,4105575057351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311183277823/205579776000:ℚ) (24585430751482,24687560679215), powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009)⟩,⟨powerIntervalFromScaled (486843829076433433/1000000000000000000:ℚ) (3494053974006,3499374601463), powerIntervalFromScaled (51761406001036749/100000000000000000:ℚ) (3821304311629,3826627480276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111574577877/68526592000:ℚ) (28800649205482,28941386869008), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945)⟩,⟨powerIntervalFromScaled (908365674476433433/1000000000000000000:ℚ) (8690124949584,8691890640200), powerIntervalFromScaled (94400650480396749/100000000000000000:ℚ) (9192692283238,9193812089649)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (225/256:ℚ) (7547354774177,7557102966478)⟩ ![
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (24950501099614,25055849439182), powerIntervalFromScaled (418543843643/274106368000:ℚ) (25054940628096,25161214277111)⟩,⟨powerIntervalFromScaled (257576582767321209/500000000000000000:ℚ) (3794793583377,3800118104421), powerIntervalFromScaled (17048388962929109/31250000000000000:ℚ) (4126276795664,4131565714446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009), powerIntervalFromScaled (312482581697/205579776000:ℚ) (24808732332212,24912827887689)⟩,⟨powerIntervalFromScaled (244898801160221209/500000000000000000:ℚ) (3525065466455,3530388175006), powerIntervalFromScaled (16272181495985359/31250000000000000:ℚ) (3854736753859,3860057837810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945), powerIntervalFromScaled (67204607501/41115955200:ℚ) (29043797671688,29186854244861)⟩,⟨powerIntervalFromScaled (456155811298121209/500000000000000000:ℚ) (8745326381748,8747023139942), powerIntervalFromScaled (29628513862147859/31250000000000000:ℚ) (9251159769255,9252201813925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7547354774177,7557102966478), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (418543843643/274106368000:ℚ) (25054940628096,25161214277111), powerIntervalFromScaled (629023114433/411159552000:ℚ) (25159615412276,25266818485897)⟩,⟨powerIntervalFromScaled (129339170228141179/250000000000000000:ℚ) (3818528892373,3823852215107), powerIntervalFromScaled (547884198060533887/1000000000000000000:ℚ) (4152110045824,4157394530037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312482581697/205579776000:ℚ) (24808732332212,24912827887689), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24920791442003,25025876932000)⟩,⟨powerIntervalFromScaled (123183962831041179/250000000000000000:ℚ) (3555999595740,3561323986851), powerIntervalFromScaled (523790042670833887/1000000000000000000:ℚ) (3888092697769,3893411283664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67204607501/41115955200:ℚ) (29043797671688,29186854244861), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498)⟩,⟨powerIntervalFromScaled (229060596317941179/250000000000000000:ℚ) (8800424880949,8802052333085), powerIntervalFromScaled (952203233820633887/1000000000000000000:ℚ) (9309527698330,9310491581033)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (227/256:ℚ) (7694373151181,7703629461244)⟩ ![
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (25159615412276,25266818485897), powerIntervalFromScaled (1260460926803/822319104000:ℚ) (25264525529004,25372662148333)⟩,⟨powerIntervalFromScaled (129885237628143841/250000000000000000:ℚ) (3842102917842,3847424839097), powerIntervalFromScaled (27510032374317827/50000000000000000:ℚ) (4177779993956,4183059841288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24920791442003,25025876932000), powerIntervalFromScaled (104593961857/68526592000:ℚ) (25033122892982,25139203074513)⟩,⟨powerIntervalFromScaled (123914638371318841/250000000000000000:ℚ) (3586854496520,3592180177948), powerIntervalFromScaled (26342737005217827/50000000000000000:ℚ) (3921370220979,3926685902086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498), powerIntervalFromScaled (337322341379/205579776000:ℚ) (29288048647245,29433444179441)⟩,⟨powerIntervalFromScaled (230039484834243841/250000000000000000:ℚ) (8855418603262,8856976383997), powerIntervalFromScaled (47813942529857827/50000000000000000:ℚ) (9367794158758,9368679487909)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7694373151181,7703629461244), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1260460926803/822319104000:ℚ) (25264525529004,25372662148333), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25369671055008,25478745347085)⟩,⟨powerIntervalFromScaled (260852974952659271/500000000000000000:ℚ) (3865514081547,3870834403872), powerIntervalFromScaled (552497768822969811/1000000000000000000:ℚ) (4203284986959,4208560001201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104593961857/68526592000:ℚ) (25033122892982,25139203074513), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619)⟩,⟨powerIntervalFromScaled (249282843151559271/500000000000000000:ℚ) (3617628320198,3622954905966), powerIntervalFromScaled (529903875976369811/1000000000000000000:ℚ) (3954567417564,3959879793757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337322341379/205579776000:ℚ) (29288048647245,29433444179441), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123)⟩,⟨powerIntervalFromScaled (462029130864709271/500000000000000000:ℚ) (8910305716038,8911793468294), powerIntervalFromScaled (960339269126769811/1000000000000000000:ℚ) (9425957250084,9426763642715)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (229/256:ℚ) (7842927982345,7851674225489)⟩ ![
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25369671055008,25478745347085), powerIntervalFromScaled (1265290322677/822319104000:ℚ) (25475052066893,25585068164687)⟩,⟨powerIntervalFromScaled (523851654766630959/1000000000000000000:ℚ) (3888760821124,3894079352741), powerIntervalFromScaled (277387767956833289/500000000000000000:ℚ) (4228623387475,4233893378476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619), powerIntervalFromScaled (63016237889/41115955200:ℚ) (25258603202225,25366687067537)⟩,⟨powerIntervalFromScaled (501457227377830959/1000000000000000000:ℚ) (3648319234702,3653646345075), powerIntervalFromScaled (266468713099333289/500000000000000000:ℚ) (3987682397846,3992991075578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123), powerIntervalFromScaled (6639640103/4030976000:ℚ) (29533402855719,29681157452823)⟩,⟨powerIntervalFromScaled (927943329489330959/1000000000000000000:ℚ) (8965084397806,8966501772743), powerIntervalFromScaled (482192232363633289/500000000000000000:ℚ) (9484015083007,9484742164736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7842927982345,7851674225489), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (1265290322677/822319104000:ℚ) (25475052066893,25585068164687), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25580668641143,25691630683545)⟩,⟨powerIntervalFromScaled (262989020438100697/500000000000000000:ℚ) (3911841589955,3917158144717), powerIntervalFromScaled (111406784542687339/200000000000000000:ℚ) (4253793573777,4259058357402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63016237889/41115955200:ℚ) (25258603202225,25366687067537), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25371752251938,25480845124308)⟩,⟨powerIntervalFromScaled (252166577204700697/500000000000000000:ℚ) (3678925424267,3684252685728), powerIntervalFromScaled (107191073357947339/200000000000000000:ℚ) (4020713288186,4026017880468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6639640103/4030976000:ℚ) (29533402855719,29681157452823), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665)⟩,⟨powerIntervalFromScaled (465906559879400697/500000000000000000:ℚ) (9019752838181,9021099495169), powerIntervalFromScaled (193682882565087339/200000000000000000:ℚ) (9541965779287,9542613184295)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (231/256:ℚ) (7993021695606,8001239525025)⟩ ![
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25580668641143,25691630683545), powerIntervalFromScaled (423373239517/274106368000:ℚ) (25686520854121,25798432985936)⟩,⟨powerIntervalFromScaled (21123403364670231/40000000000000000:ℚ) (3934754857046,3940069254389), powerIntervalFromScaled (559272903287175457/1000000000000000000:ℚ) (4278793939640,4284053337723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25371752251938,25480845124308), powerIntervalFromScaled (316380493319/205579776000:ℚ) (25485174025739,25595280691801)⟩,⟨powerIntervalFromScaled (20287737807850231/40000000000000000:ℚ) (3709445089224,3714772134447), powerIntervalFromScaled (538957673873675457/1000000000000000000:ℚ) (4053658230792,4058958357163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665), powerIntervalFromScaled (339920949127/205579776000:ℚ) (29779861018367,29929994842623)⟩,⟨powerIntervalFromScaled (37426704391226231/40000000000000000:ℚ) (9074309237771,9075584844359), powerIntervalFromScaled (972429088955875457/1000000000000000000:ℚ) (9599807471657,9600374842656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7993021695606,8001239525025), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (423373239517/274106368000:ℚ) (25686520854121,25798432985936), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25792608782071,25905475154006)⟩,⟨powerIntervalFromScaled (66271595059214859/125000000000000000:ℚ) (3957499106909,3962811171813), powerIntervalFromScaled (280746225904403493/500000000000000000:ℚ) (4303622894227,4308876734527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (316380493319/205579776000:ℚ) (25485174025739,25595280691801), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713)⟩,⟨powerIntervalFromScaled (63754759704439859/125000000000000000:ℚ) (3739876445809,3745202913634), powerIntervalFromScaled (270972161839753493/500000000000000000:ℚ) (4086515383514,4091810670022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (29779861018367,29929994842623), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516)⟩,⟨powerIntervalFromScaled (117438347112289859/125000000000000000:ℚ) (9128751808087,9129956039980), powerIntervalFromScaled (488214234379903493/500000000000000000:ℚ) (9657538303727,9658025291937)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (233/256:ℚ) (8144656701574,8152327609301)⟩ ![
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25792608782071,25905475154006), powerIntervalFromScaled (50997964577/32892764160:ℚ) (25898932501114,26012757269777)⟩,⟨powerIntervalFromScaled (532241046033835531/1000000000000000000:ℚ) (3980072839442,3985382402382), powerIntervalFromScaled (17615391955037339/31250000000000000:ℚ) (4328278861979,4333526978139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713), powerIntervalFromScaled (105893265731/68526592000:ℚ) (25712836126704,25824984769564)⟩,⟨powerIntervalFromScaled (512867029721035531/1000000000000000000:ℚ) (3770217725947,3775543261358), powerIntervalFromScaled (8514301445935857/15625000000000000:ℚ) (4119282919661,4124572998832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516), powerIntervalFromScaled (341220253001/205579776000:ℚ) (30027423854150,30179957124013)⟩,⟨powerIntervalFromScaled (943330598553835531/1000000000000000000:ℚ) (9183078771449,9184211312474), powerIntervalFromScaled (30637891499524839/31250000000000000:ℚ) (9715156429905,9715562695024)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8144656701574,8152327609301), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (50997964577/32892764160:ℚ) (25898932501114,26012757269777), powerIntervalFromScaled (12523174631/8061952000:ℚ) (26005492087253,26120279415142)⟩,⟨powerIntervalFromScaled (534289916984432367/1000000000000000000:ℚ) (4002474569818,4007781466719), powerIntervalFromScaled (282936574967200797/500000000000000000:ℚ) (4352760282502,4358002513998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105893265731/68526592000:ℚ) (25712836126704,25824984769564), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25827076644015,25940253484705)⟩,⟨powerIntervalFromScaled (515680279543432367/1000000000000000000:ℚ) (3800467177078,3805791431170), powerIntervalFromScaled (273935278445350797/500000000000000000:ℚ) (4151959027817,4157243538631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (30027423854150,30179957124013), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632)⟩,⟨powerIntervalFromScaled (947139052288032367/1000000000000000000:ℚ) (9237288360906,9238348902988), powerIntervalFromScaled (492190621241700797/500000000000000000:ℚ) (9772660015306,9772985225482)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (26005492087253,26120279415142), powerIntervalFromScaled (320548302059/205579776000:ℚ) (26219319164232,26336044121586)⟩,⟨powerIntervalFromScaled (527649767392339121/1000000000000000000:ℚ) (3930017499638,3935332358900), powerIntervalFromScaled (57883449339666107/100000000000000000:ℚ) (4499170685540,4504373604279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25827076644015,25940253484705), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404)⟩,⟨powerIntervalFromScaled (509808223068539121/1000000000000000000:ℚ) (3737414592241,3742741120138), powerIntervalFromScaled (56239255907846107/100000000000000000:ℚ) (4313704841542,4318956365843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556)⟩,⟨powerIntervalFromScaled (942262533519139121/1000000000000000000:ℚ) (9167893999406,9169046625423), powerIntervalFromScaled (100093122199366107/100000000000000000:ℚ) (10013586781255,10013606483923)⟩⟩])

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (26219319164232,26336044121586), powerIntervalFromScaled (128702260411/82231910400:ℚ) (26434090618649,26552769925946)⟩,⟨powerIntervalFromScaled (531564017686931053/1000000000000000000:ℚ) (3972679141572,3977989544446), powerIntervalFromScaled (18223316415094887/31250000000000000:ℚ) (4548212104135,4553400302398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26286770702966,26404108569192)⟩,⟨powerIntervalFromScaled (515269809908531053/1000000000000000000:ℚ) (3796048855158,3801373318196), powerIntervalFromScaled (17758749675238637/31250000000000000:ℚ) (4379832101653,4385067593941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30651168586267,30809789293425)⟩,⟨powerIntervalFromScaled (949716194972431053/1000000000000000000:ℚ) (9274028501502,9275039985298), powerIntervalFromScaled (15763250969233381/15625000000000000:ℚ) (10129329571197,10129518197563)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (26434090618649,26552769925946), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26649807054253,26770457478816)⟩,⟨powerIntervalFromScaled (107080021818910717/200000000000000000:ℚ) (4014629628780,4019935003116), powerIntervalFromScaled (3671121567038921/6250000000000000:ℚ) (4596525702933,4601698651122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26286770702966,26404108569192), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741)⟩,⟨powerIntervalFromScaled (104133623505250717/200000000000000000:ℚ) (3854285910190,3859607025053), powerIntervalFromScaled (1794075843183523/3125000000000000:ℚ) (4445561460093,4450779585380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30651168586267,30809789293425), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995)⟩,⟨powerIntervalFromScaled (191421581171270717/200000000000000000:ℚ) (9379660655601,9380529922307), powerIntervalFromScaled (1588598717725199/1562500000000000:ℚ) (10244582518465,10244941260884)⟩⟩])

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26649807054253,26770457478816), powerIntervalFromScaled (648340697929/411159552000:ℚ) (26866469072916,26989107428794)⟩,⟨powerIntervalFromScaled (539157856276604927/1000000000000000000:ℚ) (4055857888273,4061157702635), powerIntervalFromScaled (591534269345564937/1000000000000000000:ℚ) (4644099618542,4649256832265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26750840472430,26872416890028)⟩,⟨powerIntervalFromScaled (526002975625804927/1000000000000000000:ℚ) (3912112498641,3917429029027), powerIntervalFromScaled (579865215468964937/1000000000000000000:ℚ) (4510879077871,4516078552128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31155146108491,31318728586654)⟩,⟨powerIntervalFromScaled (964437491563504927/1000000000000000000:ℚ) (9484776886180,9485502923814), powerIntervalFromScaled (1024496385131564937/1000000000000000000:ℚ) (10359331450322,10359861434373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (648340697929/411159552000:ℚ) (26866469072916,26989107428794), powerIntervalFromScaled (325377697933/205579776000:ℚ) (27084077274647,27208720422490)⟩,⟨powerIntervalFromScaled (271418537700343219/500000000000000000:ℚ) (4096353080777,4101646843697), powerIntervalFromScaled (595610382383137711/1000000000000000000:ℚ) (4690922216838,4696063256172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26750840472430,26872416890028), powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356)⟩,⟨powerIntervalFromScaled (265637107676043219/500000000000000000:ℚ) (3969515591165,3974826347343), powerIntervalFromScaled (585562643869737711/1000000000000000000:ℚ) (4575771338761,4580950928474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31155146108491,31318728586654), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437)⟩,⟨powerIntervalFromScaled (485852389479093219/500000000000000000:ℚ) (9589363780072,9589945639074), powerIntervalFromScaled (1032227492177837711/1000000000000000000:ℚ) (10473562354946,10474264639880)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (27084077274647,27208720422490), powerIntervalFromScaled (217723364601/137053184000:ℚ) (27302632257599,27429297104542)⟩,⟨powerIntervalFromScaled (273218792057920109/500000000000000000:ℚ) (4136104597833,4141391857059), powerIntervalFromScaled (599607592677650761/1000000000000000000:ℚ) (4736982090174,4742106558920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27219291955567,27345184916376)⟩,⟨powerIntervalFromScaled (268240834633420109/500000000000000000:ℚ) (4026482382790,4031786221150), powerIntervalFromScaled (591196373861050761/1000000000000000000:ℚ) (4640224844661,4645383366385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31663557977098,31832184326045)⟩,⟨powerIntervalFromScaled (489454798175720109/500000000000000000:ℚ) (9693408084076,9693844876838), powerIntervalFromScaled (1039896314827950761/1000000000000000000:ℚ) (10587261379107,10588136958306)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (217723364601/137053184000:ℚ) (27302632257599,27429297104542), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27522134618091,27650838117632)⟩,⟨powerIntervalFromScaled (549959201529229311/1000000000000000000:ℚ) (4175102059050,4180382400795), powerIntervalFromScaled (301762852319762467/500000000000000000:ℚ) (4782268054730,4787375599662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27219291955567,27345184916376), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100)⟩,⟨powerIntervalFromScaled (541625171326029311/1000000000000000000:ℚ) (4083000288201,4088296110796), powerIntervalFromScaled (298383112893162467/500000000000000000:ℚ) (4704226411176,4709362731078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31663557977098,31832184326045), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856)⟩,⟨powerIntervalFromScaled (986051773479129311/1000000000000000000:ℚ) (9796896702682,9797187603080), powerIntervalFromScaled (523751334480962467/500000000000000000:ℚ) (10700414825930,10701464627360)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27522134618091,27650838117632), powerIntervalFromScaled (657999489677/411159552000:ℚ) (27742584950610,27873344102496)⟩,⟨powerIntervalFromScaled (553401748183077449/1000000000000000000:ℚ) (4213335309509,4218608357682), powerIntervalFromScaled (607364524225057823/1000000000000000000:ℚ) (4826769147987,4831859458095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27692131115646,27822419074927)⟩,⟨powerIntervalFromScaled (546704556856677449/1000000000000000000:ℚ) (4139056937230,4144343691312), powerIntervalFromScaled (602272021468157823/1000000000000000000:ℚ) (4767763063409,4772876096807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32176409818920,32350162579948)⟩,⟨powerIntervalFromScaled (993131141477777449/1000000000000000000:ℚ) (9899816695839,9899960938760), powerIntervalFromScaled (1055046371970257823/1000000000000000000:ℚ) (10813009152731,10814234039407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (657999489677/411159552000:ℚ) (27742584950610,27873344102496), powerIntervalFromScaled (110069031269/68526592000:ℚ) (27963983847833,28096815697935)⟩,⟨powerIntervalFromScaled (34797815376991511/62500000000000000:ℚ) (4250794417295,4256059832739), powerIntervalFromScaled (305561929456300909/500000000000000000:ℚ) (4870474626339,4875547432068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27692131115646,27822419074927), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659)⟩,⟨powerIntervalFromScaled (34482478908466511/62500000000000000:ℚ) (4194640170587,4199916848138), powerIntervalFromScaled (303856792092500909/500000000000000000:ℚ) (4830822031953,4835910742850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32176409818920,32350162579948), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106)⟩,⟨powerIntervalFromScaled (62509220803929011/62500000000000000:ℚ) (10002152157699,10002155276836), powerIntervalFromScaled (531263621364850909/500000000000000000:ℚ) (10925030968937,10926431739381)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (27963983847833,28096815697935), powerIntervalFromScaled (662828885551/411159552000:ℚ) (28186331900630,28321253540834)⟩,⟨powerIntervalFromScaled (28002445921030891/50000000000000000:ℚ) (4287469671172,4292727150885), powerIntervalFromScaled (122960703535728001/200000000000000000:ℚ) (4913373962824,4918429035308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659), powerIntervalFromScaled (649651937/403097600:ℚ) (28169363876626,28304125750519)⟩,⟨powerIntervalFromScaled (27833516318345891/50000000000000000:ℚ) (4249738035773,4255003673031), powerIntervalFromScaled (122618147729428001/200000000000000000:ℚ) (4893390749056,4898454149671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32693707226182,32872669379845)⟩,⟨powerIntervalFromScaled (50355039075345891/50000000000000000:ℚ) (10103748684522,10103899810227), powerIntervalFromScaled (213989020315948001/200000000000000000:ℚ) (11036467034069,11038044422779)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (662828885551/411159552000:ℚ) (28186331900630,28321253540834), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (281626595031387231/500000000000000000:ℚ) (4323351578371,4328600854733), powerIntervalFromScaled (309201655487114031/500000000000000000:ℚ) (4955456844972,4960493995260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28169363876626,28304125750519), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (280778193831187231/500000000000000000:ℚ) (4304338783206,4309592460180), powerIntervalFromScaled (309201655487114031/500000000000000000:ℚ) (4955456844972,4960493995260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32693707226182,32872669379845), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (506995361308987231/500000000000000000:ℚ) (10204738092653,10205037809862), powerIntervalFromScaled (538649885149614031/500000000000000000:ℚ) (11147304255797,11149058933713)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T14Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T14Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T14Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T14Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T14Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T14Pack4Fast.wy smallRowParametersB7T14Pack4Fast.wz smallRowParametersB7T14Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T15Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(6964262273129/8000000000000:ℚ),(4608430273129/8000000000000:ℚ),(-39759/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (409375663/1284873600:ℚ) (826247808011,835752538124)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35516299658941299/40000000000000000:ℚ) (8405703038502,8407815794677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35516299658941299/40000000000000000:ℚ) (8405703038502,8407815794677)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129), powerIntervalFromScaled (7463809213/25697472000:ℚ) (675293981669,683694644415)⟩,⟨powerIntervalFromScaled (404367892388570029/500000000000000000:ℚ) (7333668080230,7336959760977), powerIntervalFromScaled (14062875101240243/15625000000000000:ℚ) (8573793725662,8575703020867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (826247808011,835752538124), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1163307079643,1174843928333)⟩,⟨powerIntervalFromScaled (379810428192670029/500000000000000000:ℚ) (6692253773386,6696144347972), powerIntervalFromScaled (26845668312777361/31250000000000000:ℚ) (8009780283812,8012352896905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059)⟩,⟨powerIntervalFromScaled (368237801406370029/500000000000000000:ℚ) (6396479627990,6400616909864), powerIntervalFromScaled (26312973698158611/31250000000000000:ℚ) (7778665959111,7781494017371)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (675293981669,683694644415), powerIntervalFromScaled (16410832111/51394944000:ℚ) (830191433280,839723187311)⟩,⟨powerIntervalFromScaled (856169820966836277/1000000000000000000:ℚ) (7970426024795,7973042823923), powerIntervalFromScaled (901904929777725311/1000000000000000000:ℚ) (8599981497616,8601858663307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1163307079643,1174843928333), powerIntervalFromScaled (41097605717/102789888000:ℚ) (1355402118128,1367884721350)⟩,⟨powerIntervalFromScaled (803353667562936277/1000000000000000000:ℚ) (7262481191860,7265843477030), powerIntervalFromScaled (853103619980325311/1000000000000000000:ℚ) (7928761827868,7931425100464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059), powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192)⟩,⟨powerIntervalFromScaled (776854635078736277/1000000000000000000:ℚ) (6915205475290,6918897542922), powerIntervalFromScaled (830070209555225311/1000000000000000000:ℚ) (7617992745889,7620992560566)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (830191433280,839723187311), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787)⟩,⟨powerIntervalFromScaled (216671454670006503/250000000000000000:ℚ) (8113841592604,8116296025143), powerIntervalFromScaled (455877331953164671/500000000000000000:ℚ) (8737528184325,8739234711085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41097605717/102789888000:ℚ) (1355402118128,1367884721350), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1563478928915,1576844465563)⟩,⟨powerIntervalFromScaled (202579473925606503/250000000000000000:ℚ) (7354635582341,7357906276267), powerIntervalFromScaled (429616797710764671/500000000000000000:ℚ) (8012125986023,8014695956578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479)⟩,⟨powerIntervalFromScaled (195055605227706503/250000000000000000:ℚ) (6959042652179,6962694455715), powerIntervalFromScaled (416422147588114671/500000000000000000:ℚ) (7655212989664,7658173448863)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210)⟩,⟨powerIntervalFromScaled (6820592204814221/7812500000000000:ℚ) (8200831437006,8203185595374), powerIntervalFromScaled (229371477143342929/250000000000000000:ℚ) (8817878378748,8819483772747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1563478928915,1576844465563), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1787727198093,1801901547452)⟩,⟨powerIntervalFromScaled (12707399331125317/15625000000000000:ℚ) (7393857114808,7397088319250), powerIntervalFromScaled (215347799147067929/250000000000000000:ℚ) (8041533499803,8044070257343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438)⟩,⟨powerIntervalFromScaled (3044283621458673/3906250000000000:ℚ) (6947503885223,6951166325839), powerIntervalFromScaled (207850220445717929/250000000000000000:ℚ) (7635839395195,7638820372129)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1294342391441,1306538898220)⟩,⟨powerIntervalFromScaled (442952404013770643/500000000000000000:ℚ) (8378021367367,8380167166756), powerIntervalFromScaled (454541961502507543/500000000000000000:ℚ) (8700164602183,8701917793459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1787727198093,1801901547452), powerIntervalFromScaled (96107799229/205579776000:ℚ) (1905972243700,1920519801726)⟩,⟨powerIntervalFromScaled (412253358838470643/500000000000000000:ℚ) (7543519430893,7546597200742), powerIntervalFromScaled (424785061023157543/500000000000000000:ℚ) (7880833422915,7883549764747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2264541891490,2280022667830)⟩,⟨powerIntervalFromScaled (394278215533270643/500000000000000000:ℚ) (7067898097042,7071448196534), powerIntervalFromScaled (407865565404157543/500000000000000000:ℚ) (7426519100549,7429717190280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1294342391441,1306538898220), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356)⟩,⟨powerIntervalFromScaled (88589898044651571/100000000000000000:ℚ) (8377940858893,8380086754191), powerIntervalFromScaled (908932868695179289/1000000000000000000:ℚ) (8698052866721,8699808688493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96107799229/205579776000:ℚ) (1905972243700,1920519801726), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2028326980188,2043225188019)⟩,⟨powerIntervalFromScaled (82290704598021571/100000000000000000:ℚ) (7522148868777,7525248812537), powerIntervalFromScaled (847769883469279289/1000000000000000000:ℚ) (7856450243559,7859193422388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2264541891490,2280022667830), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798)⟩,⟨powerIntervalFromScaled (78488132310231571/100000000000000000:ℚ) (7019829647074,7023424958161), powerIntervalFromScaled (811912918690279289/1000000000000000000:ℚ) (7375793311903,7379042741014)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1511450321429,1524607758727)⟩,⟨powerIntervalFromScaled (884861306191778597/1000000000000000000:ℚ) (8363609201873,8365772152555), powerIntervalFromScaled (907754998343581651/1000000000000000000:ℚ) (8681591816983,8683368118149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2028326980188,2043225188019), powerIntervalFromScaled (101672834347/205579776000:ℚ) (2154812577182,2170037587306)⟩,⟨powerIntervalFromScaled (820318323333878597/1000000000000000000:ℚ) (7487605784987,7490741384659), powerIntervalFromScaled (844984257956081651/1000000000000000000:ℚ) (7818767586759,7821552025193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2555629080978,2571672858344)⟩,⟨powerIntervalFromScaled (780154796230078597/1000000000000000000:ℚ) (6958161548215,6961814164979), powerIntervalFromScaled (807046502624081651/1000000000000000000:ℚ) (7311301109874,7314615082664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1511450321429,1524607758727), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825)⟩,⟨powerIntervalFromScaled (882793862365598763/1000000000000000000:ℚ) (8335078148372,8337274946699), powerIntervalFromScaled (905552635085364339/1000000000000000000:ℚ) (8650839613454,8652654052894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101672834347/205579776000:ℚ) (2154812577182,2170037587306), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2285449721256,2300976421443)⟩,⟨powerIntervalFromScaled (816743386303798763/1000000000000000000:ℚ) (7439985517835,7443169893983), powerIntervalFromScaled (841216409510064339/1000000000000000000:ℚ) (7767888905993,7770728635917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2555629080978,2571672858344), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913)⟩,⟨powerIntervalFromScaled (774379424256798763/1000000000000000000:ℚ) (6883042374216,6886763728022), powerIntervalFromScaled (801134759130464339/1000000000000000000:ℚ) (7233196508647,7236587546611)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568)⟩,⟨powerIntervalFromScaled (867192411498824383/1000000000000000000:ℚ) (8120770773082,8123217267498), powerIntervalFromScaled (455043828988485033/500000000000000000:ℚ) (8714200898468,8715936586528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2285449721256,2300976421443), powerIntervalFromScaled (404486717/755808000:ℚ) (2559259122744,2575308920913)⟩,⟨powerIntervalFromScaled (798260493364324383/1000000000000000000:ℚ) (7195318098580,7198746072651), powerIntervalFromScaled (422114510661135033/500000000000000000:ℚ) (7808560946712,7811356515501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815)⟩,⟨powerIntervalFromScaled (751306744074124383/1000000000000000000:ℚ) (6585522391385,6589504215718), powerIntervalFromScaled (400970044843985033/500000000000000000:ℚ) (7243820775189,7247201401627)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521)⟩,⟨powerIntervalFromScaled (214250303277948149/250000000000000000:ℚ) (7981735024933,7984339155280), powerIntervalFromScaled (899488739245011463/1000000000000000000:ℚ) (8566345898295,8568264310064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2559259122744,2575308920913), powerIntervalFromScaled (57792711071/102789888000:ℚ) (2849911877963,2866369702281)⟩,⟨powerIntervalFromScaled (196342606083948149/250000000000000000:ℚ) (7026220858887,7029810185969), powerIntervalFromScaled (830717552506111463/1000000000000000000:ℚ) (7626673105152,7629663764956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3367485522166,3384340565593)⟩,⟨powerIntervalFromScaled (183393334501148149/250000000000000000:ℚ) (6359690082766,6363856686504), powerIntervalFromScaled (783822800275411463/1000000000000000000:ℚ) (7006003940825,7009612167941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396)⟩,⟨powerIntervalFromScaled (421363460055366077/500000000000000000:ℚ) (7788273316901,7791090952093), powerIntervalFromScaled (884870022575792897/1000000000000000000:ℚ) (8363729554451,8365892362055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57792711071/102789888000:ℚ) (2849911877963,2866369702281), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3157558305357,3174299728794)⟩,⟨powerIntervalFromScaled (384292445685466077/500000000000000000:ℚ) (6807932998533,6811721895371), powerIntervalFromScaled (813367431801392897/1000000000000000000:ℚ) (7395103905706,7398333849899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3367485522166,3384340565593), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3726346679999,3743258742041)⟩,⟨powerIntervalFromScaled (355844495023116077/500000000000000000:ℚ) (6084448742252,6088824829785), powerIntervalFromScaled (761610067381092897/1000000000000000000:ℚ) (6717870152671,6721738458881)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383)⟩,⟨powerIntervalFromScaled (792316194120358733/1000000000000000000:ℚ) (7117180735442,7120683990670), powerIntervalFromScaled (873863020561515971/1000000000000000000:ℚ) (8212185212613,8214526184656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3157558305357,3174299728794), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3824404798729,3841304182768)⟩,⟨powerIntervalFromScaled (713733068281858733/1000000000000000000:ℚ) (6109994288797,6114351679560), powerIntervalFromScaled (799815538582415971/1000000000000000000:ℚ) (7215803417865,7219211451927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3726346679999,3743258742041), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553)⟩,⟨powerIntervalFromScaled (645865725103358733/1000000000000000000:ℚ) (5280197677039,5285079462457), powerIntervalFromScaled (742936701118215971/1000000000000000000:ℚ) (6478621418605,6482692130590)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (411903806470012769/500000000000000000:ℚ) (7534177498529,7537264972268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3824404798729,3841304182768), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280)⟩,⟨powerIntervalFromScaled (576978279994270289/1000000000000000000:ℚ) (4478109428146,4483318431845), powerIntervalFromScaled (372624760063662769/500000000000000000:ℚ) (6508105201136,6512151650425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (338671616031012769/500000000000000000:ℚ) (5660313673615,5664977008246)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661)⟩,⟨powerIntervalFromScaled (2826364249339/10000000000000:ℚ) (1578839084448,1583061970119), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9321641268000,9324645474647)⟩,⟨powerIntervalFromScaled (1952254525353/10000000000000:ℚ) (919590984033,922772062218), powerIntervalFromScaled (161642064486101851/250000000000000000:ℚ) (5288590014054,5293467393554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373)⟩,⟨powerIntervalFromScaled (387518324627/10000000000000:ℚ) (86643437502,87240848062), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (266938269960929971/500000000000000000:ℚ) (3997951637733,4003259087559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9321641268000,9324645474647), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14449394352153,14473923679638)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (223055311990679971/500000000000000000:ℚ) (3075355750874,3080607749187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251656720045235033/500000000000000000:ℚ) (3668064192964,3673391443143)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16845540032465,16886072419192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12482536257905299/40000000000000000:ℚ) (1824630925798,1829128218949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14449394352153,14473923679638), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17468818282591,17513782376730)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14993376088057299/40000000000000000:ℚ) (2384800698565,2389752637839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569)⟩,⟨powerIntervalFromScaled (147518178328718643/1000000000000000000:ℚ) (610695967895,613171593906), powerIntervalFromScaled (26449617807413299/40000000000000000:ℚ) (5464818309408,5469598767852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16845540032465,16886072419192), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (508302524301455381/1000000000000000000:ℚ) (3721300484631,3726627347704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17468818282591,17513782376730), powerIntervalFromScaled (720253777/513949440:ℚ) (20799187472710,20869498881302)⟩,⟨powerIntervalFromScaled (946383202903703/62500000000000000:ℚ) (21956519948,22151870483), powerIntervalFromScaled (554490027661955381/1000000000000000000:ℚ) (4225444695888,4230715329130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974)⟩,⟨powerIntervalFromScaled (18712575033016203/62500000000000000:ℚ) (1717495945831,1721879940077), powerIntervalFromScaled (893540129229155381/1000000000000000000:ℚ) (8483713220506,8485732149608)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22222468973036,22304394081634)⟩,⟨powerIntervalFromScaled (37554769874935993/200000000000000000:ℚ) (868769858923,871846855458), powerIntervalFromScaled (500434956646258421/1000000000000000000:ℚ) (3637459473592,3642786441210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20799187472710,20869498881302), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22582326074308,22667255735764)⟩,⟨powerIntervalFromScaled (46719386060835993/200000000000000000:ℚ) (1195193326979,1198872932388), powerIntervalFromScaled (536721122059258421/1000000000000000000:ℚ) (4029108021754,4034411513027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627)⟩,⟨powerIntervalFromScaled (113967136301715993/200000000000000000:ℚ) (4397358470084,4402589470204), powerIntervalFromScaled (903901175845558421/1000000000000000000:ℚ) (8627802431269,8629645337486)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22222468973036,22304394081634), powerIntervalFromScaled (25246459837/17131648000:ℚ) (23196951802864,23287074554935)⟩,⟨powerIntervalFromScaled (314594537586288219/1000000000000000000:ℚ) (1846290807101,1850809881125), powerIntervalFromScaled (96775250596041847/200000000000000000:ℚ) (3462984760087,3468302903137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22582326074308,22667255735764), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23503609517117,23596351707533)⟩,⟨powerIntervalFromScaled (350580247713488219/1000000000000000000:ℚ) (2162778640864,2167576052581), powerIntervalFromScaled (102960793648001847/200000000000000000:ℚ) (3791036469671,3796361160739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383)⟩,⟨powerIntervalFromScaled (714578061207588219/1000000000000000000:ℚ) (6120564313848,6124913923208), powerIntervalFromScaled (179300900125001847/200000000000000000:ℚ) (8524859987446,8526829008856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (23196951802864,23287074554935), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144)⟩,⟨powerIntervalFromScaled (347995934214633433/1000000000000000000:ℚ) (2139528258978,2144307634898), powerIntervalFromScaled (522944454063980667/1000000000000000000:ℚ) (3878926770633,3884246084380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23503609517117,23596351707533), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24444785671813,24545682395476)⟩,⟨powerIntervalFromScaled (378661705639933433/1000000000000000000:ℚ) (2420455971506,2425429861257), powerIntervalFromScaled (548239903297180667/1000000000000000000:ℚ) (4156048581854,4161332369508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297)⟩,⟨powerIntervalFromScaled (756984609375033433/1000000000000000000:ℚ) (6658352695231,6662272522057), powerIntervalFromScaled (944765884579280667/1000000000000000000:ℚ) (9203496835345,9204602312081)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25213749928614,25321434466357)⟩,⟨powerIntervalFromScaled (47615341768314859/125000000000000000:ℚ) (2441598057387,2446584602958), powerIntervalFromScaled (17549077054322859/31250000000000000:ℚ) (4304496420298,4309750061285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24444785671813,24545682395476), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25405915823312,25515313811060)⟩,⟨powerIntervalFromScaled (50749905280364859/125000000000000000:ℚ) (2679921667045,2685033058954), powerIntervalFromScaled (9077475003259867/15625000000000000:ℚ) (4523307493367,4528503263219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487)⟩,⟨powerIntervalFromScaled (99868184759864859/125000000000000000:ℚ) (7204339450341,7207758653580), powerIntervalFromScaled (31019242489104109/31250000000000000:ℚ) (9892312619492,9892467607916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25213749928614,25321434466357), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996)⟩,⟨powerIntervalFromScaled (82673208018210717/200000000000000000:ℚ) (2751253146871,2756395809164), powerIntervalFromScaled (9371002320048357/15625000000000000:ℚ) (4738558129695,4743682019943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25405915823312,25515313811060), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26387060351051,26505311002101)⟩,⟨powerIntervalFromScaled (86516525912170717/200000000000000000:ℚ) (2940078817904,2945291510416), powerIntervalFromScaled (19154622368549839/31250000000000000:ℚ) (4891725577200,4896789666465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560)⟩,⟨powerIntervalFromScaled (168090264967190717/200000000000000000:ℚ) (7757570484486,7760421369118), powerIntervalFromScaled (16250680127179607/15625000000000000:ℚ) (10589447757894,10590326686888)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996), powerIntervalFromScaled (161861254817/102789888000:ℚ) (26785992741522,26907891753701)⟩,⟨powerIntervalFromScaled (240905745447093219/500000000000000000:ℚ) (3441419322449,3446735504086), powerIntervalFromScaled (583412701836264937/1000000000000000000:ℚ) (4551249703759,4556436965001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26387060351051,26505311002101), powerIntervalFromScaled (324274239067/205579776000:ℚ) (26885156634154,27007966834944)⟩,⟨powerIntervalFromScaled (247448101607093219/500000000000000000:ℚ) (3578798277547,3584123659258), powerIntervalFromScaled (593420209960564937/1000000000000000000:ℚ) (4665745132275,4670894953236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31193308176776,31357267921970)⟩,⟨powerIntervalFromScaled (458993679071943219/500000000000000000:ℚ) (8824919570585,8826516051622), powerIntervalFromScaled (1028350318663164937/1000000000000000000:ℚ) (10416225970141,10416841544129)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (161861254817/102789888000:ℚ) (26785992741522,26907891753701), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27321482760710,27448322362562)⟩,⟨powerIntervalFromScaled (498295249921529311/1000000000000000000:ℚ) (3614762084397,3620088601984), powerIntervalFromScaled (601510118479650761/1000000000000000000:ℚ) (4758954713798,4764071049001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324274239067/205579776000:ℚ) (26885156634154,27007966834944), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27388278757969,27515738083448)⟩,⟨powerIntervalFromScaled (508211639184729311/1000000000000000000:ℚ) (3720328528021,3725655408087), powerIntervalFromScaled (608251690568250761/1000000000000000000:ℚ) (4837072007949,4842158243056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31193308176776,31357267921970), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423)⟩,⟨powerIntervalFromScaled (939026793446929311/1000000000000000000:ℚ) (9121939627632,9123152816094), powerIntervalFromScaled (1051093362965750761/1000000000000000000:ℚ) (10753961882052,10755094736332)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27321482760710,27448322362562), powerIntervalFromScaled (3231915337/2015488000:ℚ) (27862692147663,27994574706647)⟩,⟨powerIntervalFromScaled (32165926690116511/62500000000000000:ℚ) (3789432174634,3794756936662), powerIntervalFromScaled (619487584640157823/1000000000000000000:ℚ) (4968154563430,4973186204314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27388278757969,27515738083448), powerIntervalFromScaled (65967854837/41115955200:ℚ) (27896434027935,28028632620980)⟩,⟨powerIntervalFromScaled (32583401672985261/62500000000000000:ℚ) (3861493437857,3866814049408), powerIntervalFromScaled (622893376073457823/1000000000000000000:ℚ) (5008105717334,5013119718211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016)⟩,⟨powerIntervalFromScaled (59996806389491511/62500000000000000:ℚ) (9420360542648,9421174553500), powerIntervalFromScaled (1073723794077057823/1000000000000000000:ℚ) (11093369642190,11095037848429)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3231915337/2015488000:ℚ) (27862692147663,27994574706647), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (265444607383037231/500000000000000000:ℚ) (3965314064149,3970625283912), powerIntervalFromScaled (127468798042448001/200000000000000000:ℚ) (5178734139427,5183667656879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (27896434027935,28028632620980), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (267131701396637231/500000000000000000:ℚ) (4002184418499,4007491351093), powerIntervalFromScaled (127468798042448001/200000000000000000:ℚ) (5178734139427,5183667656879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (490376313531987231/500000000000000000:ℚ) (9720080005831,9720479350069), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T15Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T15Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (51813019/171316480:ℚ) (737555434563,746428597321)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2106458581403,2121562803081)⟩,⟨powerIntervalFromScaled (19467751417453703/62500000000000000:ℚ) (1819684264794,1824176531568), powerIntervalFromScaled (585292368397155381/1000000000000000000:ℚ) (4572686368936,4577866934249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (737555434563,746428597321), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1330293338382,1342659861980)⟩,⟨powerIntervalFromScaled (24335894799334953/62500000000000000:ℚ) (2521137158292,2526168960756), powerIntervalFromScaled (649164596075455381/1000000000000000000:ℚ) (5319641876583,5324502786833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831), powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571)⟩,⟨powerIntervalFromScaled (23318269264391203/62500000000000000:ℚ) (2368626676355,2373568404604), powerIntervalFromScaled (641342025051355381/1000000000000000000:ℚ) (5226259168097,5231168809077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2106458581403,2121562803081), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453)⟩,⟨powerIntervalFromScaled (418647902487218643/1000000000000000000:ℚ) (2802758955840,2807922528629), powerIntervalFromScaled (26727612255525299/40000000000000000:ℚ) (5548926923923,5553658210711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1330293338382,1342659861980), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119)⟩,⟨powerIntervalFromScaled (507982239420618643/1000000000000000000:ℚ) (3717875604513,3723202525828), powerIntervalFromScaled (29832273227609299/40000000000000000:ℚ) (6515216099614,6519256668288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (480070865045818643/1000000000000000000:ℚ) (3423272378477,3428586758143), powerIntervalFromScaled (29183843575889299/40000000000000000:ℚ) (6309382752721,6313588953768)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651)⟩,⟨powerIntervalFromScaled (261565795676770029/500000000000000000:ℚ) (3880954694695,3886273850105), powerIntervalFromScaled (20030716081983611/31250000000000000:ℚ) (5221984791852,5226896605935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2582092869866,2598179999107)⟩,⟨powerIntervalFromScaled (308643624653970029/500000000000000000:ℚ) (4942397574438,4947440341911), powerIntervalFromScaled (5704436066868559/7812500000000000:ℚ) (6316606642779,6320807193397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382)⟩,⟨powerIntervalFromScaled (291154066740220029/500000000000000000:ℚ) (4538667481692,4543858605119), powerIntervalFromScaled (10973732130140243/15625000000000000:ℚ) (5967780229268,5972239724886)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152)⟩,⟨powerIntervalFromScaled (558714115882736277/1000000000000000000:ℚ) (4272550215314,4277810978258), powerIntervalFromScaled (617150693007725311/1000000000000000000:ℚ) (4940800447248,4945843898272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2582092869866,2598179999107), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2834537755914,2850977536896)⟩,⟨powerIntervalFromScaled (655044386008336277/1000000000000000000:ℚ) (5390174958160,5394997487544), powerIntervalFromScaled (711225040958025311/1000000000000000000:ℚ) (6078655314481,6083035620670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162)⟩,⟨powerIntervalFromScaled (616211500181736277/1000000000000000000:ℚ) (4929820303297,4934868433453), powerIntervalFromScaled (676291929600525311/1000000000000000000:ℚ) (5647484356901,5652155680853)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3938836160628,3955706188989)⟩,⟨powerIntervalFromScaled (143107930839956503/250000000000000000:ℚ) (4426654496826,4431877762670), powerIntervalFromScaled (602665431058829533/1000000000000000000:ℚ) (4772313277179,4777424595708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2834537755914,2850977536896), powerIntervalFromScaled (117713675351/205579776000:ℚ) (2965551280024,2982132754676)⟩,⟨powerIntervalFromScaled (167447266697781503/250000000000000000:ℚ) (5568332699613,5573052378583), powerIntervalFromScaled (698949275031229533/1000000000000000000:ℚ) (5925999773407,5930488339778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880)⟩,⟨powerIntervalFromScaled (157237138917681503/250000000000000000:ℚ) (5079383851104,5084365237356), powerIntervalFromScaled (660150734841029533/1000000000000000000:ℚ) (5451667213960,5456455192290)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3938836160628,3955706188989), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656)⟩,⟨powerIntervalFromScaled (571039688850355743/1000000000000000000:ℚ) (4410937920573,4416165370653), powerIntervalFromScaled (300445095585764671/500000000000000000:ℚ) (4751791535395,4756910538327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117713675351/205579776000:ℚ) (2965551280024,2982132754676), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3099774866525,3116473946271)⟩,⟨powerIntervalFromScaled (669383509088855743/1000000000000000000:ℚ) (5563408011832,5568130645843), powerIntervalFromScaled (349109339615964671/500000000000000000:ℚ) (5916953118167,5921447923183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271)⟩,⟨powerIntervalFromScaled (626481265388855743/1000000000000000000:ℚ) (5050301957782,5055296826870), powerIntervalFromScaled (328702883572464671/500000000000000000:ℚ) (5418584099313,5423390791658)⟩⟩])))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4230178465527,4246905926625)⟩,⟨powerIntervalFromScaled (17774159977335009/31250000000000000:ℚ) (4385385292131,4390619372046), powerIntervalFromScaled (299120448102679009/500000000000000000:ℚ) (4721217670753,4726347884176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3099774866525,3116473946271), powerIntervalFromScaled (4901722849/8223191040:ℚ) (3237220270443,3254012129225)⟩,⟨powerIntervalFromScaled (20876953094210009/31250000000000000:ℚ) (5547376519027,5552108728981), powerIntervalFromScaled (348286744924129009/500000000000000000:ℚ) (5896597413500,5901106182790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467)⟩,⟨powerIntervalFromScaled (19470131562203759/31250000000000000:ℚ) (5009877386158,5014890594072), powerIntervalFromScaled (326845733654029009/500000000000000000:ℚ) (5373919599488,5378751093298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4230178465527,4246905926625), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994)⟩,⟨powerIntervalFromScaled (35352210326882029/62500000000000000:ℚ) (4350088586435,4355331469837), powerIntervalFromScaled (148680310731767929/250000000000000000:ℚ) (4680695977942,4685840607765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4901722849/8223191040:ℚ) (3237220270443,3254012129225), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3377899054593,3394758138755)⟩,⟨powerIntervalFromScaled (41614317128375779/62500000000000000:ℚ) (5520305377269,5525053605181), powerIntervalFromScaled (173504265608867929/250000000000000000:ℚ) (5865011031583,5869541268230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256)⟩,⟨powerIntervalFromScaled (38665014075244529/62500000000000000:ℚ) (4958230426264,4963266377138), powerIntervalFromScaled (162252742711717929/250000000000000000:ℚ) (5317802943367,5322664836266)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4532805670177,4549287651571)⟩,⟨powerIntervalFromScaled (280814966346220643/500000000000000000:ℚ) (4305162312473,4310415801350), powerIntervalFromScaled (295167551926057543/500000000000000000:ℚ) (4630352955462,4635514788462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3377899054593,3394758138755), powerIntervalFromScaled (42457489033/68526592000:ℚ) (3521822596419,3538722634270)⟩,⟨powerIntervalFromScaled (331343217211270643/500000000000000000:ℚ) (5482284556198,5487054956581), powerIntervalFromScaled (345276468198157543/500000000000000000:ℚ) (5822294922971,5826853799649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4016022258369,4032863848028)⟩,⟨powerIntervalFromScaled (306636156523370643/500000000000000000:ℚ) (4895507983350,4900570507176), powerIntervalFromScaled (321683800520907543/500000000000000000:ℚ) (5250389598423,5255286876716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4532805670177,4549287651571), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819)⟩,⟨powerIntervalFromScaled (55676049450021571/100000000000000000:ℚ) (4250743653461,4256009079572), powerIntervalFromScaled (585086540821579289/1000000000000000000:ℚ) (4570337458560,4575518764680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42457489033/68526592000:ℚ) (3521822596419,3538722634270), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3669002094468,3685916105544)⟩,⟨powerIntervalFromScaled (65863795422771571/100000000000000000:ℚ) (5433426903018,5438225235308), powerIntervalFromScaled (686184848197379289/1000000000000000000:ℚ) (5768572698310,5773166950527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4016022258369,4032863848028), powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300)⟩,⟨powerIntervalFromScaled (60694365285211571/100000000000000000:ℚ) (4821883899422,4826976130636), powerIntervalFromScaled (636764882002379289/1000000000000000000:ℚ) (5171861587615,5176798505753)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4846782350659,4862911786678)⟩,⟨powerIntervalFromScaled (551030903396678597/1000000000000000000:ℚ) (4186992693524,4192270821005), powerIntervalFromScaled (578979820498881651/1000000000000000000:ℚ) (4500820933978,4506023369898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3669002094468,3685916105544), powerIntervalFromScaled (132201862973/205579776000:ℚ) (3819448574514,3836348878554)⟩,⟨powerIntervalFromScaled (653687194209078597/1000000000000000000:ℚ) (5373868282616,5378699804614), powerIntervalFromScaled (680916746528081651/1000000000000000000:ℚ) (5703990783410,5708626603878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4360010779934,4376644681824)⟩,⟨powerIntervalFromScaled (599657613882078597/1000000000000000000:ℚ) (4737559383637,4742683640571), powerIntervalFromScaled (629206553684981651/1000000000000000000:ℚ) (5082427908556,5087407869587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4846782350659,4862911786678), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261)⟩,⟨powerIntervalFromScaled (544445206921998763/1000000000000000000:ℚ) (4114092735483,4119383664679), powerIntervalFromScaled (572019432162364339/1000000000000000000:ℚ) (4421997741340,4427222255385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132201862973/205579776000:ℚ) (3819448574514,3836348878554), powerIntervalFromScaled (263954041/403097600:ℚ) (3973172895365,3990031121017)⟩,⟨powerIntervalFromScaled (647837916346398763/1000000000000000000:ℚ) (5303767796671,5308637159046), powerIntervalFromScaled (674752809776864339/1000000000000000000:ℚ) (5628718651144,5633401585300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4360010779934,4376644681824), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322)⟩,⟨powerIntervalFromScaled (591417769815898763/1000000000000000000:ℚ) (4642763559628,4647921224891), powerIntervalFromScaled (620696589234864339/1000000000000000000:ℚ) (4982325062749,4987350499788)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287)⟩,⟨powerIntervalFromScaled (520335795326924383/1000000000000000000:ℚ) (3850692738720,3856014097217), powerIntervalFromScaled (285984672941485033/500000000000000000:ℚ) (4421432131089,4426656796257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (3973172895365,3990031121017), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4290497692678,4307183925112)⟩,⟨powerIntervalFromScaled (625072992944424383/1000000000000000000:ℚ) (5033726315163,5038728760703), powerIntervalFromScaled (337728351955685033/500000000000000000:ℚ) (5637298429557,5641976066676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (563705114257224383/1000000000000000000:ℚ) (4328419878039,4333667960875), powerIntervalFromScaled (309499226370135033/500000000000000000:ℚ) (4962425165618,4967459298245)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433)⟩,⟨powerIntervalFromScaled (116752665880148149/250000000000000000:ℚ) (3288083461659,3293379984475), powerIntervalFromScaled (564442129132192897/1000000000000000000:ℚ) (4336689467932,4341935584944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4290497692678,4307183925112), powerIntervalFromScaled (12425395711/17131648000:ℚ) (4964941865730,4980914155496)⟩,⟨powerIntervalFromScaled (143478994753573149/250000000000000000:ℚ) (4443431695227,4448650405392), powerIntervalFromScaled (669308850329892897/1000000000000000000:ℚ) (5562501580235,5567224757459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5685515932733,5700261635007)⟩,⟨powerIntervalFromScaled (125495307765798149/250000000000000000:ℚ) (3653889775284,3659216940723), powerIntervalFromScaled (607877737700792897/1000000000000000000:ℚ) (4832728365274,4837816322259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455)⟩,⟨powerIntervalFromScaled (418727196413158733/1000000000000000000:ℚ) (2803534479820,2808698356923), powerIntervalFromScaled (511974078559915971/1000000000000000000:ℚ) (3760632230451,3765958098747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (4964941865730,4980914155496), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5692977165982,5707707882370)⟩,⟨powerIntervalFromScaled (527092698321658733/1000000000000000000:ℚ) (3923957792605,3929273230677), powerIntervalFromScaled (619077182545115971/1000000000000000000:ℚ) (4963347218517,4968380950784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5685515932733,5700261635007), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6528986649036,6541767604579)⟩,⟨powerIntervalFromScaled (443686726100758733/1000000000000000000:ℚ) (3050976404340,3056221966551), powerIntervalFromScaled (547019775844815971/1000000000000000000:ℚ) (4142543667027,4147829820606)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (224881800559562769/500000000000000000:ℚ) (3112212473284,3117473671289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5692977165982,5707707882370), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (383043137958770289/1000000000000000000:ℚ) (2461477833879,2466476037792), powerIntervalFromScaled (279196141701012769/500000000000000000:ℚ) (4268955460436,4274217003196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6528986649036,6541767604579), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (237395667548312769/500000000000000000:ℚ) (3368416039555,3373724122489)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (796751069/755808000:ℚ) (11212881686148,11218798593432)⟩,⟨powerIntervalFromScaled (7262675821/1250000000000:ℚ) (5418235928,5477522757), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609), powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131156898517485033/500000000000000000:ℚ) (1415783255929,1419793958601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11212881686148,11218798593432), powerIntervalFromScaled (9834744761/8565824000:ℚ) (13495434254355,13514089887284)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84401491088135033/500000000000000000:ℚ) (743590931809,746392597445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15584268147494,15616164242109)⟩,⟨powerIntervalFromScaled (973312420697509/31250000000000000:ℚ) (62967661341,63431116491), powerIntervalFromScaled (189505208829385033/500000000000000000:ℚ) (2423712871122,2428688727843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (32103811779670029/500000000000000000:ℚ) (181170436944,182225004904), powerIntervalFromScaled (212656626938464671/500000000000000000:ℚ) (2868184172884,2873372334672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9834744761/8565824000:ℚ) (13495434254355,13514089887284), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171807662890164671/500000000000000000:ℚ) (2100298697480,2105046810597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15584268147494,15616164242109), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (90076031984020029/500000000000000000:ℚ) (817741147578,820709297073), powerIntervalFromScaled (297660434358664671/500000000000000000:ℚ) (4687591667120,4692733879374)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788)⟩,⟨powerIntervalFromScaled (57658591068730219/250000000000000000:ℚ) (1173115073101,1176758456204), powerIntervalFromScaled (17497977200289299/40000000000000000:ℚ) (2988524499137,2993752282400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17350522305777,17394637227784)⟩,⟨powerIntervalFromScaled (37374160278980219/250000000000000000:ℚ) (622697694345,625204365178), powerIntervalFromScaled (14516795492273299/40000000000000000:ℚ) (2274880491624,2279759850971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267)⟩,⟨powerIntervalFromScaled (99854841522380219/250000000000000000:ℚ) (2616711846693,2621793233629), powerIntervalFromScaled (25475816162205299/40000000000000000:ℚ) (5173410303396,5178346456349)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585)⟩,⟨powerIntervalFromScaled (317515290110292849/1000000000000000000:ℚ) (1871384797825,1875928646058), powerIntervalFromScaled (26908935159458373/62500000000000000:ℚ) (2919849734261,2925055784545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17350522305777,17394637227784), powerIntervalFromScaled (134919822691/102789888000:ℚ) (18043968097109,18093113361735)⟩,⟨powerIntervalFromScaled (243522944887192849/1000000000000000000:ℚ) (1270104264076,1273902428162), powerIntervalFromScaled (22494816066645873/62500000000000000:ℚ) (2247436446136,2252296498598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20877116357872,20948052214732)⟩,⟨powerIntervalFromScaled (515456583933392849/1000000000000000000:ℚ) (3798059101915,3803383470809), powerIntervalFromScaled (40338183897877123/62500000000000000:ℚ) (5274767162676,5279651788798)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683)⟩,⟨powerIntervalFromScaled (340134818365418643/1000000000000000000:ℚ) (2069293536386,2074016191053), powerIntervalFromScaled (228760042742797303/500000000000000000:ℚ) (3190929088305,3196207828348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134919822691/102789888000:ℚ) (18043968097109,18093113361735), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18752087942307,18806497660749)⟩,⟨powerIntervalFromScaled (270030038443418643/1000000000000000000:ℚ) (1477032306294,1481125744066), powerIntervalFromScaled (195506114146097303/500000000000000000:ℚ) (2536644578279,2541684777425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20877116357872,20948052214732), powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353)⟩,⟨powerIntervalFromScaled (553344864519718643/1000000000000000000:ℚ) (4212702661281,4217975834238), powerIntervalFromScaled (344140616426297303/500000000000000000:ℚ) (5794336099233,5798913476387)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520)⟩,⟨powerIntervalFromScaled (361429284021308547/1000000000000000000:ℚ) (2261244148552,2266113975023), powerIntervalFromScaled (483198257983755381/1000000000000000000:ℚ) (3455898745890,3461216265953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18752087942307,18806497660749), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19474926161635,19534837805054)⟩,⟨powerIntervalFromScaled (295423334161508547/1000000000000000000:ℚ) (1684263894351,1688610804605), powerIntervalFromScaled (421023920037155381/1000000000000000000:ℚ) (2826026630583,2831199198823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647)⟩,⟨powerIntervalFromScaled (590370910402408547/1000000000000000000:ℚ) (4630763238505,4635924934492), powerIntervalFromScaled (730325650196455381/1000000000000000000:ℚ) (6318601362441,6322800350712)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841)⟩,⟨powerIntervalFromScaled (20285898792306631/50000000000000000:ℚ) (2677209946595,2682320095962), powerIntervalFromScaled (118126094034149547/250000000000000000:ℚ) (3344740594480,3350045561612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19474926161635,19534837805054), powerIntervalFromScaled (281913135067/205579776000:ℚ) (19841878335521,19904631032018)⟩,⟨powerIntervalFromScaled (17201155328911631/50000000000000000:ℚ) (2103940811599,2108691871573), powerIntervalFromScaled (103144481288574547/250000000000000000:ℚ) (2743593760986,2748733195101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22970579447483,23058780624270)⟩,⟨powerIntervalFromScaled (32542789396876631/50000000000000000:ℚ) (5339899125898,5344749150745), powerIntervalFromScaled (181998221094874547/250000000000000000:ℚ) (6289139843007,6293361814028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539)⟩,⟨powerIntervalFromScaled (41584040808509933/100000000000000000:ℚ) (2775344296061,2780496911139), powerIntervalFromScaled (60482651782076453/125000000000000000:ℚ) (3462827534340,3468145663795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281913135067/205579776000:ℚ) (19841878335521,19904631032018), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20212526433158,20278180792257)⟩,⟨powerIntervalFromScaled (35638097595719933/100000000000000000:ℚ) (2215253874983,2220090668344), powerIntervalFromScaled (53279613303551453/125000000000000000:ℚ) (2877287988625,2882479399579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22970579447483,23058780624270), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134)⟩,⟨powerIntervalFromScaled (66925108715339933/100000000000000000:ℚ) (5561800309784,5566523907126), powerIntervalFromScaled (93478726427013953/125000000000000000:ℚ) (6541048511479,6545067622764)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208)⟩,⟨powerIntervalFromScaled (85124630393498869/200000000000000000:ℚ) (2871237613262,2876426869483), powerIntervalFromScaled (123720152103028077/250000000000000000:ℚ) (3578633537441,3583958912750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20212526433158,20278180792257), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20586875817269,20655492857310)⟩,⟨powerIntervalFromScaled (73690516160338869/200000000000000000:ℚ) (2325720155872,2330634018496), powerIntervalFromScaled (109903206730578077/250000000000000000:ℚ) (3010139679465,3015373827967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167)⟩,⟨powerIntervalFromScaled (137484700424018869/200000000000000000:ℚ) (5783790688380,5788374992860), powerIntervalFromScaled (191862124452003077/250000000000000000:ℚ) (6793233459929,6797035435744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937)⟩,⟨powerIntervalFromScaled (217532057558244659/500000000000000000:ℚ) (2964749107162,2969969627632), powerIntervalFromScaled (31597516989957701/62500000000000000:ℚ) (3692009179886,3697336393334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20586875817269,20655492857310), powerIntervalFromScaled (144578614439/102789888000:ℚ) (20964931812907,21036572958663)⟩,⟨powerIntervalFromScaled (190117973394694659/500000000000000000:ℚ) (2435170017190,2440152743036), powerIntervalFromScaled (28293970356995201/62500000000000000:ℚ) (3141975253618,3147243419191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785)⟩,⟨powerIntervalFromScaled (352685577100294659/500000000000000000:ℚ) (6005706424482,6010139164806), powerIntervalFromScaled (49177930332757701/62500000000000000:ℚ) (7045525279791,7049096481406)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715)⟩,⟨powerIntervalFromScaled (222080624184841761/500000000000000000:ℚ) (3055744286666,3060991129700), powerIntervalFromScaled (4127183723680459/8000000000000000:ℚ) (3802811020310,3808135160541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (20964931812907,21036572958663), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21346699708032,21421426788355)⟩,⟨powerIntervalFromScaled (195864570862841761/500000000000000000:ℚ) (2543441603804,2548485439967), powerIntervalFromScaled (3724055107392459/8000000000000000:ℚ) (3272628215477,3277922190540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625)⟩,⟨powerIntervalFromScaled (361546103093691761/500000000000000000:ℚ) (6227388720598,6231658214694), powerIntervalFromScaled (6448183692408459/8000000000000000:ℚ) (7297759385978,7301086807074)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22026348765784,22106647781216)⟩,⟨powerIntervalFromScaled (9329668578925829/20000000000000000:ℚ) (3282662124265,3287957765387), powerIntervalFromScaled (507679623435112161/1000000000000000000:ℚ) (3714640576115,3719967548252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21346699708032,21421426788355), powerIntervalFromScaled (585558551567/411159552000:ℚ) (21538977260388,21615270619453)⟩,⟨powerIntervalFromScaled (8330023174611829/20000000000000000:ℚ) (2781788751603,2786943977649), powerIntervalFromScaled (458541907258812161/1000000000000000000:ℚ) (3201345185240,3206626034435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24947219777180,25052539077898)⟩,⟨powerIntervalFromScaled (15083114910011829/20000000000000000:ℚ) (6622035110673,6625985997961), powerIntervalFromScaled (802268753103312161/1000000000000000000:ℚ) (7248158057295,7251534426823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22026348765784,22106647781216), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811)⟩,⟨powerIntervalFromScaled (29430948722859953/62500000000000000:ℚ) (3328113204175,3333415838181), powerIntervalFromScaled (20498629962511527/40000000000000000:ℚ) (3765909176396,3771234865803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (585558551567/411159552000:ℚ) (21538977260388,21615270619453), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21732184754080,21810059999582)⟩,⟨powerIntervalFromScaled (26384876814134953/62500000000000000:ℚ) (2837154016200,2842330788204), powerIntervalFromScaled (18583803937595527/40000000000000000:ℚ) (3263268367660,3268560748452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24947219777180,25052539077898), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253)⟩,⟨powerIntervalFromScaled (47686392544084953/62500000000000000:ℚ) (6735559030756,6739411877523), powerIntervalFromScaled (32461960444279527/40000000000000000:ℚ) (7370964446912,7374218737065)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22388387209556,22471694280391)⟩,⟨powerIntervalFromScaled (475220029242595197/1000000000000000000:ℚ) (3372859899386,3378168540258), powerIntervalFromScaled (517164976521958421/1000000000000000000:ℚ) (3816462082519,3821785518103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21732184754080,21810059999582), powerIntervalFromScaled (590387947441/411159552000:ℚ) (21926322839922,22005795629417)⟩,⟨powerIntervalFromScaled (427741485054895197/1000000000000000000:ℚ) (2892137069123,2897333690325), powerIntervalFromScaled (470575111424558421/1000000000000000000:ℚ) (3324809145191,3330111301279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25398437312024,25507768490803)⟩,⟨powerIntervalFromScaled (771751353014595197/1000000000000000000:ℚ) (6848944810299,6852696974405), powerIntervalFromScaled (820772397563158421/1000000000000000000:ℚ) (7493661177834,7496790543656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22388387209556,22471694280391), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163)⟩,⟨powerIntervalFromScaled (95891547088279519/200000000000000000:ℚ) (3416887390715,3422201103288), powerIntervalFromScaled (260888521924564069/500000000000000000:ℚ) (3866283614533,3871603880811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (590387947441/411159552000:ℚ) (21926322839922,22005795629417), powerIntervalFromScaled (296401322689/205579776000:ℚ) (22121392166511,22202478207279)⟩,⟨powerIntervalFromScaled (86650259695599519/200000000000000000:ℚ) (2946720149600,2951934978799), powerIntervalFromScaled (238240849730364069/500000000000000000:ℚ) (3385949138740,3391259373806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25398437312024,25507768490803), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865)⟩,⟨powerIntervalFromScaled (156092549137639519/200000000000000000:ℚ) (6962174206642,6965823118563), powerIntervalFromScaled (414969339109664069/500000000000000000:ℚ) (7616229395455,7619231068129)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22753610014521,22839979162657)⟩,⟨powerIntervalFromScaled (15112751811527469/31250000000000000:ℚ) (3460181192553,3465499091631), powerIntervalFromScaled (131575422901478379/250000000000000000:ℚ) (3915358419580,3920674655799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (22121392166511,22202478207279), powerIntervalFromScaled (39681156221/27410636800:ℚ) (22317393380248,22400108429148)⟩,⟨powerIntervalFromScaled (13708976351102469/31250000000000000:ℚ) (3000885866998,3006117318034), powerIntervalFromScaled (120578654563753379/250000000000000000:ℚ) (3446670326654,3451987003845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988)⟩,⟨powerIntervalFromScaled (24659882632008719/31250000000000000:ℚ) (7075229231030,7078772393484), powerIntervalFromScaled (209761905309753379/250000000000000000:ℚ) (7738650494957,7741521781447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22753610014521,22839979162657), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744)⟩,⟨powerIntervalFromScaled (487670758927992673/1000000000000000000:ℚ) (3502727147294,3508048396755), powerIntervalFromScaled (530738662830659491/1000000000000000000:ℚ) (3963671466567,3968982865819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39681156221/27410636800:ℚ) (22317393380248,22400108429148), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22514327125350,22598686988686)⟩,⟨powerIntervalFromScaled (444049095500692673/1000000000000000000:ℚ) (3054617190454,3059863731683), powerIntervalFromScaled (488073625924859491/1000000000000000000:ℚ) (3506955035143,3512276576537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965)⟩,⟨powerIntervalFromScaled (797711636314092673/1000000000000000000:ℚ) (7188092142449,7191527130020), powerIntervalFromScaled (848098997152759491/1000000000000000000:ℚ) (7860906115392,7863644398089)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23122021219983,23211506777643)⟩,⟨powerIntervalFromScaled (491645602673786591/1000000000000000000:ℚ) (3544511420084,3549835231972), powerIntervalFromScaled (535087702989972461/1000000000000000000:ℚ) (4011208041124,4016513849447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22514327125350,22598686988686), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22712194043871,22798214577250)⟩,⟨powerIntervalFromScaled (449336633638086591/1000000000000000000:ℚ) (3107897439120,3113157592861), powerIntervalFromScaled (493758482950672461/1000000000000000000:ℚ) (3566785929238,3572110815296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860)⟩,⟨powerIntervalFromScaled (806248711798686591/1000000000000000000:ℚ) (7300745441747,7304069900507), powerIntervalFromScaled (857092578811672461/1000000000000000000:ℚ) (7982978134049,7985580870403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23122021219983,23211506777643), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933)⟩,⟨powerIntervalFromScaled (99106471154149831/200000000000000000:ℚ) (3585520493869,3590846127478), powerIntervalFromScaled (21573942397306803/40000000000000000:ℚ) (4057953740846,4063253256316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22712194043871,22798214577250), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22910994775712,22998691883911)⟩,⟨powerIntervalFromScaled (90909927631909831/200000000000000000:ℚ) (3160710272981,3165982614959), powerIntervalFromScaled (19974758085218803/40000000000000000:ℚ) (3626146004275,3631472773274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025)⟩,⟨powerIntervalFromScaled (162945452525449831/200000000000000000:ℚ) (7413171866036,7416383513149), powerIntervalFromScaled (34641125653674803/40000000000000000:ℚ) (8104848661061,8107313383216)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23493624840419,23586281448563)⟩,⟨powerIntervalFromScaled (249665393475704003/500000000000000000:ℚ) (3625741164724,3631067925670), powerIntervalFromScaled (543520983844545943/1000000000000000000:ℚ) (4103894470794,4109187042610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22910994775712,22998691883911), powerIntervalFromScaled (604876135063/411159552000:ℚ) (23110729958644,23200119595469)⟩,⟨powerIntervalFromScaled (229843945842004003/500000000000000000:ℚ) (3213039684204,3218322842972), powerIntervalFromScaled (504904798535145943/1000000000000000000:ℚ) (3685018577836,3690345825299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26778297853763,26900126231123)⟩,⟨powerIntervalFromScaled (411573541408054003/500000000000000000:ℚ) (7525354383320,7528451006655), powerIntervalFromScaled (874905462100545943/1000000000000000000:ℚ) (8226500034257,8228824348670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23493624840419,23586281448563), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866)⟩,⟨powerIntervalFromScaled (100608133415015993/200000000000000000:ℚ) (3665160537443,3670487776728), powerIntervalFromScaled (109520945440954961/200000000000000000:ℚ) (4149016439247,4154301466798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (23110729958644,23200119595469), powerIntervalFromScaled (607290833/411159552:ℚ) (23311400228317,23402498396471)⟩,⟨powerIntervalFromScaled (92950235779515993/200000000000000000:ℚ) (3264869988976,3270162645326), powerIntervalFromScaled (102073157893054961/200000000000000000:ℚ) (3743387282153,3748713660256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26778297853763,26900126231123), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143)⟩,⟨powerIntervalFromScaled (166301593681895993/200000000000000000:ℚ) (7637276187387,7640255645114), powerIntervalFromScaled (176744864126494961/200000000000000000:ℚ) (8347914814220,8350096401283)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23868424865806,23964307472566)⟩,⟨powerIntervalFromScaled (506661769089650807/1000000000000000000:ℚ) (3703766021396,3709093134461), powerIntervalFromScaled (110319908948661847/200000000000000000:ℚ) (4193306153687,4198583085616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23311400228317,23402498396471), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23513006218280,23605828969226)⟩,⟨powerIntervalFromScaled (469739286514550807/1000000000000000000:ℚ) (3316185819803,3321486706163), powerIntervalFromScaled (103150338881861847/200000000000000000:ℚ) (3801236056917,3806560273888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423)⟩,⟨powerIntervalFromScaled (839809717440450807/1000000000000000000:ℚ) (7748920692891,7751780913078), powerIntervalFromScaled (178496899725801847/200000000000000000:ℚ) (8469075779578,8471112393229)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23868424865806,23964307472566), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790)⟩,⟨powerIntervalFromScaled (510193867992280573/1000000000000000000:ℚ) (3741545326606,3746871752376), powerIntervalFromScaled (555505193399001883/1000000000000000000:ℚ) (4236750417000,4242018750260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23513006218280,23605828969226), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23715548559994,23810111993823)⟩,⟨powerIntervalFromScaled (474652003239680573/1000000000000000000:ℚ) (3366972118241,3372280018061), powerIntervalFromScaled (521062285002301883/1000000000000000000:ℚ) (3858549142473,3863869961983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668)⟩,⟨powerIntervalFromScaled (848052129893880573/1000000000000000000:ℚ) (7860271530671,7863010510875), powerIntervalFromScaled (901185779886801883/1000000000000000000:ℚ) (8589965922470,8591855389799)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24246425261951,24345589121081)⟩,⟨powerIntervalFromScaled (102727348158585191/200000000000000000:ℚ) (3778486460071,3783811679990), powerIntervalFromScaled (559321432280534173/1000000000000000000:ℚ) (4279336323912,4284595602809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23715548559994,23810111993823), powerIntervalFromScaled (614534926811/411159552000:ℚ) (23919027882847,24015348148145)⟩,⟨powerIntervalFromScaled (95897823946345191/200000000000000000:ℚ) (3417214128024,3422527875152), powerIntervalFromScaled (526297334986934173/1000000000000000000:ℚ) (3915311073390,3920627313928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970)⟩,⟨powerIntervalFromScaled (171247001534005191/200000000000000000:ℚ) (7971312543257,7973928350110), powerIntervalFromScaled (909827950269434173/1000000000000000000:ℚ) (8710568444228,8712308665083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24246425261951,24345589121081), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404)⟩,⟨powerIntervalFromScaled (516990166477788219/1000000000000000000:ℚ) (3814577722292,3819901259353), powerIntervalFromScaled (563048022625968387/1000000000000000000:ℚ) (4321051257599,4326301072826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (23919027882847,24015348148145), powerIntervalFromScaled (51412468729/34263296000:ℚ) (24123444814171,24221538107887)⟩,⟨powerIntervalFromScaled (484250428567388219/1000000000000000000:ℚ) (3466897388570,3472215866615), powerIntervalFromScaled (531456620174268387/1000000000000000000:ℚ) (3971506672360,3976817206600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826)⟩,⟨powerIntervalFromScaled (864358154548988219/1000000000000000000:ℚ) (8082027780569,8084518549357), powerIntervalFromScaled (918410797668168387/1000000000000000000:ℚ) (8830866751211,8832455697794)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24627629970812,24730130640161)⟩,⟨powerIntervalFromScaled (520253925974352663/1000000000000000000:ℚ) (3849807704014,3855129121775), powerIntervalFromScaled (566684727765680667/1000000000000000000:ℚ) (4361882886509,4367122874177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (24123444814171,24221538107887), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24328799979255,24428682546569)⟩,⟨powerIntervalFromScaled (488935724207152663/1000000000000000000:ℚ) (3516007728841,3521329870526), powerIntervalFromScaled (536539918406480667/1000000000000000000:ℚ) (4027121044418,4032424798581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157)⟩,⟨powerIntervalFromScaled (872421376156652663/1000000000000000000:ℚ) (8192401495788,8194765430032), powerIntervalFromScaled (926934111965280667/1000000000000000000:ℚ) (8950844450824,8952280167288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24627629970812,24730130640161), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24819435167929,24923625171197)⟩,⟨powerIntervalFromScaled (20937112084657123/40000000000000000:ℚ) (3884165283153,3889484184751), powerIntervalFromScaled (570231313084394017/1000000000000000000:ℚ) (4401819161358,4407049002013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24328799979255,24428682546569), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24535094001358,24636782135554)⟩,⟨powerIntervalFromScaled (19741792118429123/40000000000000000:ℚ) (3564531261521,3569856048027), powerIntervalFromScaled (541547009520094017/1000000000000000000:ℚ) (4082139571473,4087435524669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325)⟩,⟨powerIntervalFromScaled (35216979197209123/40000000000000000:ℚ) (8302418141397,8304653512424), powerIntervalFromScaled (935397684997194017/1000000000000000000:ℚ) (9070485347695,9071765949729)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24819435167929,24923625171197), powerIntervalFromScaled (313660092673/205579776000:ℚ) (25012042910812,25117936250812)⟩,⟨powerIntervalFromScaled (26325578980597717/50000000000000000:ℚ) (3917639621933,3922955649083), powerIntervalFromScaled (286843772992864189/500000000000000000:ℚ) (4440848312307,4446067729942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24535094001358,24636782135554), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24742327501728,24845837544061)⟩,⟨powerIntervalFromScaled (24903873147742717/50000000000000000:ℚ) (3612454377522,3617780837824), powerIntervalFromScaled (273238837655314189/500000000000000000:ℚ) (4136547907110,4141835090681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154)⟩,⟨powerIntervalFromScaled (44418363754357717/50000000000000000:ℚ) (8412062365402,8414167511913), powerIntervalFromScaled (471900655259964189/500000000000000000:ℚ) (9189773440005,9190897114421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (25012042910812,25117936250812), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771)⟩,⟨powerIntervalFromScaled (529505045009433433/1000000000000000000:ℚ) (3950220164174,3955532996170), powerIntervalFromScaled (577053195856776241/1000000000000000000:ℚ) (4478958846306,4484167607362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24742327501728,24845837544061), powerIntervalFromScaled (39163026031/25697472000:ℚ) (24950501099614,25055849439182)⟩,⟨powerIntervalFromScaled (502533504101033433/1000000000000000000:ℚ) (3659763740767,3665090950960), powerIntervalFromScaled (551331699497876241/1000000000000000000:ℚ) (4190331971663,4195609468514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945)⟩,⟨powerIntervalFromScaled (896249572591933433/1000000000000000000:ℚ) (8521319007667,8523292335306), powerIntervalFromScaled (952144784174176241/1000000000000000000:ℚ) (9308692915956,9309657920273)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771), powerIntervalFromScaled (315890880799/205579776000:ℚ) (25399667977146,25509010149317)⟩,⟨powerIntervalFromScaled (133101996666666179/250000000000000000:ℚ) (3981896632776,3987205985474), powerIntervalFromScaled (18135251063572859/31250000000000000:ℚ) (4516139544601,4521337456965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (24950501099614,25055849439182), powerIntervalFromScaled (629023114433/411159552000:ℚ) (25159615412276,25266818485897)⟩,⟨powerIntervalFromScaled (126728182016091179/250000000000000000:ℚ) (3706446283253,3711773365868), powerIntervalFromScaled (17378402115385359/31250000000000000:ℚ) (4243477947545,4248744891467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498)⟩,⟨powerIntervalFromScaled (226017796281491179/250000000000000000:ℚ) (8630173096432,8632013077346), powerIntervalFromScaled (7503342995722121/7812500000000000:ℚ) (9427228150397,9428032812414)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (25399667977146,25509010149317), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25594686268659,25705774011172)⟩,⟨powerIntervalFromScaled (267610097359759271/500000000000000000:ℚ) (4012659027352,4017964652150), powerIntervalFromScaled (29175591688512827/50000000000000000:ℚ) (4552379460375,4557566372368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (25159615412276,25266818485897), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25369671055008,25478745347085)⟩,⟨powerIntervalFromScaled (255607469116259271/500000000000000000:ℚ) (3752489200365,3757815323682), powerIntervalFromScaled (28040448368077827/50000000000000000:ℚ) (4295972274797,4301227849779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123)⟩,⟨powerIntervalFromScaled (455915963528459271/500000000000000000:ℚ) (8738609844943,8740315017340), powerIntervalFromScaled (48432523383267827/50000000000000000:ℚ) (9545363701544,9546006418916)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25594686268659,25705774011172), powerIntervalFromScaled (12724866757/8223191040:ℚ) (25790509042082,25903356507558)⟩,⟨powerIntervalFromScaled (268970730526400697/500000000000000000:ℚ) (4042497622039,4047799304853), powerIntervalFromScaled (293302185100383289/500000000000000000:ℚ) (4587667916582,4592843715935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25369671055008,25478745347085), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25580668641143,25691630683545)⟩,⟨powerIntervalFromScaled (257719969843850697/500000000000000000:ℚ) (3797879946457,3803204323804), powerIntervalFromScaled (282715893899733289/500000000000000000:ℚ) (4347801646890,4353045086431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665)⟩,⟨powerIntervalFromScaled (459765807205200697/500000000000000000:ℚ) (8846614648235,8848183615940), powerIntervalFromScaled (488406138955733289/500000000000000000:ℚ) (9663084307874,9663563547682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (12724866757/8223191040:ℚ) (25790509042082,25903356507558), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199)⟩,⟨powerIntervalFromScaled (67571447408727359/125000000000000000:ℚ) (4071402963436,4076700523665), powerIntervalFromScaled (589605420313475457/1000000000000000000:ℚ) (4621994503876,4627159116707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25580668641143,25691630683545), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25792608782071,25905475154006)⟩,⟨powerIntervalFromScaled (64948442396989859/125000000000000000:ℚ) (3842606230626,3847928119673), powerIntervalFromScaled (569977120094175457/1000000000000000000:ℚ) (4398953006711,4404183593115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516)⟩,⟨powerIntervalFromScaled (115896258104977359/125000000000000000:ℚ) (8954173080009,8955604512017), powerIntervalFromScaled (984913137045175457/1000000000000000000:ℚ) (9780374885094,9780689183411)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199), powerIntervalFromScaled (320352457051/205579776000:ℚ) (26184569955257,26300979473331)⟩,⟨powerIntervalFromScaled (543110344664332367/1000000000000000000:ℚ) (4099365868713,4104659158194), powerIntervalFromScaled (18516086341143589/31250000000000000:ℚ) (4655349078699,4660502468477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25792608782071,25905475154006), powerIntervalFromScaled (12523174631/8061952000:ℚ) (26005492087253,26120279415142)⟩,⟨powerIntervalFromScaled (523657545080132367/1000000000000000000:ℚ) (3886656012737,3891974714785), powerIntervalFromScaled (4487849664825741/7812500000000000:ℚ) (4449413542758,4454630606433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632)⟩,⟨powerIntervalFromScaled (934747097600132367/1000000000000000000:ℚ) (9061270889664,9062563519688), powerIntervalFromScaled (15514888275729607/15625000000000000:ℚ) (9897220523245,9897368484700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (320352457051/205579776000:ℚ) (26184569955257,26300979473331), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26382809051829,26501020973714)⟩,⟨powerIntervalFromScaled (545557554192739121/1000000000000000000:ℚ) (4126377423850,4131666325811), powerIntervalFromScaled (59533217860946107/100000000000000000:ℚ) (4687721761507,4692863928010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (26005492087253,26120279415142), powerIntervalFromScaled (320548302059/205579776000:ℚ) (26219319164232,26336044121586)⟩,⟨powerIntervalFromScaled (527649767392339121/1000000000000000000:ℚ) (3930017499638,3935332358900), powerIntervalFromScaled (57883449339666107/100000000000000000:ℚ) (4499170685540,4504373604279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556)⟩,⟨powerIntervalFromScaled (942262533519139121/1000000000000000000:ℚ) (9167893999406,9169046625423), powerIntervalFromScaled (100093122199366107/100000000000000000:ℚ) (10013586781255,10013606483923)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26382809051829,26501020973714), powerIntervalFromScaled (322583245177/205579776000:ℚ) (26581854543967,26701883170643)⟩,⟨powerIntervalFromScaled (547913006446631053/1000000000000000000:ℚ) (4152428982012,4157713410020), powerIntervalFromScaled (4672323826193253/7812500000000000:ℚ) (4719102935115,4724233913378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (26219319164232,26336044121586), powerIntervalFromScaled (128702260411/82231910400:ℚ) (26434090618649,26552769925946)⟩,⟨powerIntervalFromScaled (531564017686931053/1000000000000000000:ℚ) (3972679141572,3977989544446), powerIntervalFromScaled (18223316415094887/31250000000000000:ℚ) (4548212104135,4553400302398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30651168586267,30809789293425)⟩,⟨powerIntervalFromScaled (949716194972431053/1000000000000000000:ℚ) (9274028501502,9275039985298), powerIntervalFromScaled (15763250969233381/15625000000000000:ℚ) (10129329571197,10129518197563)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (322583245177/205579776000:ℚ) (26581854543967,26701883170643), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952)⟩,⟨powerIntervalFromScaled (110035300325270717/200000000000000000:ℚ) (4177512162067,4182792058959), powerIntervalFromScaled (3754314752748921/6250000000000000:ℚ) (4749483243163,4754603102427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (26434090618649,26552769925946), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26649807054253,26770457478816)⟩,⟨powerIntervalFromScaled (107080021818910717/200000000000000000:ℚ) (4014629628780,4019935003116), powerIntervalFromScaled (3671121567038921/6250000000000000:ℚ) (4596525702933,4601698651122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30651168586267,30809789293425), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995)⟩,⟨powerIntervalFromScaled (191421581171270717/200000000000000000:ℚ) (9379660655601,9380529922307), powerIntervalFromScaled (1588598717725199/1562500000000000:ℚ) (10244582518465,10244941260884)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952), powerIntervalFromScaled (324814033303/205579776000:ℚ) (26982366613450,27106071700026)⟩,⟨powerIntervalFromScaled (552347841515104927/1000000000000000000:ℚ) (4201618847222,4206894184041), powerIntervalFromScaled (603230696468764937/1000000000000000000:ℚ) (4778853588705,4783962431353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26649807054253,26770457478816), powerIntervalFromScaled (648340697929/411159552000:ℚ) (26866469072916,26989107428794)⟩,⟨powerIntervalFromScaled (539157856276604927/1000000000000000000:ℚ) (4055857888273,4061157702635), powerIntervalFromScaled (591534269345564937/1000000000000000000:ℚ) (4644099618542,4649256832265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31155146108491,31318728586654)⟩,⟨powerIntervalFromScaled (964437491563504927/1000000000000000000:ℚ) (9484776886180,9485502923814), powerIntervalFromScaled (1024496385131564937/1000000000000000000:ℚ) (10359331450322,10359861434373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (324814033303/205579776000:ℚ) (26982366613450,27106071700026), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27183834136655,27309399051810)⟩,⟨powerIntervalFromScaled (277213414727043219/500000000000000000:ℚ) (4224741183794,4230011958710), powerIntervalFromScaled (605678245315137711/1000000000000000000:ℚ) (4807205132923,4812303093403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (648340697929/411159552000:ℚ) (26866469072916,26989107428794), powerIntervalFromScaled (325377697933/205579776000:ℚ) (27084077274647,27208720422490)⟩,⟨powerIntervalFromScaled (271418537700343219/500000000000000000:ℚ) (4096353080777,4101646843697), powerIntervalFromScaled (595610382383137711/1000000000000000000:ℚ) (4690922216838,4696063256172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31155146108491,31318728586654), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437)⟩,⟨powerIntervalFromScaled (485852389479093219/500000000000000000:ℚ) (9589363780072,9589945639074), powerIntervalFromScaled (1032227492177837711/1000000000000000000:ℚ) (10473562354946,10474264639880)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27183834136655,27309399051810), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27589194514553,27718522467144)⟩,⟨powerIntervalFromScaled (538079389434829311/1000000000000000000:ℚ) (4044011858086,4049313332338), powerIntervalFromScaled (628530128937850761/1000000000000000000:ℚ) (5074448156552,5079431848078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (27084077274647,27208720422490), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27522134618091,27650838117632)⟩,⟨powerIntervalFromScaled (528103703234029311/1000000000000000000:ℚ) (3934957520725,3940271898124), powerIntervalFromScaled (621761693986650761/1000000000000000000:ℚ) (4994819484987,4999839403601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856)⟩,⟨powerIntervalFromScaled (960575715469629311/1000000000000000000:ℚ) (9429347701640,9430149476863), powerIntervalFromScaled (1065738658309050761/1000000000000000000:ℚ) (10973231356658,10974708319811)⟩⟩])

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27589194514553,27718522467144), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27997791791631,28130940865056)⟩,⟨powerIntervalFromScaled (33839125151635261/62500000000000000:ℚ) (4080807155944,4086103310796), powerIntervalFromScaled (633124200481057823/1000000000000000000:ℚ) (5128721908945,5133679871133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27522134618091,27650838117632), powerIntervalFromScaled (110069031269/68526592000:ℚ) (27963983847833,28096815697935)⟩,⟨powerIntervalFromScaled (33420000798747761/62500000000000000:ℚ) (4007182140640,4012488454191), powerIntervalFromScaled (629711683768957823/1000000000000000000:ℚ) (5088389484331,5093366646526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106)⟩,⟨powerIntervalFromScaled (60903087879666511/62500000000000000:ℚ) (9628956992960,9629483839500), powerIntervalFromScaled (1081115067586057823/1000000000000000000:ℚ) (11204939043537,11206786544098)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27997791791631,28130940865056), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (272199589581437231/500000000000000000:ℚ) (4113584657006,4118875668903), powerIntervalFromScaled (127468798042448001/200000000000000000:ℚ) (5178734139427,5183667656879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (27963983847833,28096815697935), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (270509192391537231/500000000000000000:ℚ) (4076319866220,4081616695574), powerIntervalFromScaled (127468798042448001/200000000000000000:ℚ) (5178734139427,5183667656879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (494035123934687231/500000000000000000:ℚ) (9826206735206,9826456028208), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T15Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T15Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T15Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T15Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T15Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T15Pack4Fast.wy smallRowParametersB7T15Pack4Fast.wz smallRowParametersB7T15Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T16Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(7273096273129/8000000000000:ℚ),(2828280273129/8000000000000:ℚ),(2197/15625:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (44982853/535364000:ℚ) (45205083422,46338641416)⟩,⟨powerIntervalFromScaled (2260254170987231/500000000000000000:ℚ) (3755159734,3798263654), powerIntervalFromScaled (623782084055258421/1000000000000000000:ℚ) (5018547174121,5023556488551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (2444473/151161600:ℚ) (1244690590,1297101524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (566198641870158421/1000000000000000000:ℚ) (4356418276374,4361659611455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (12240313/401523000:ℚ) (4957913767,5134026998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (566198641870158421/1000000000000000000:ℚ) (4356418276374,4361659611455)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (45205083422,46338641416), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (31295864450978703/62500000000000000:ℚ) (3640633414007,3645960428194), powerIntervalFromScaled (35338801146801299/40000000000000000:ℚ) (8344405966133,8346591713965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2444473/151161600:ℚ) (1244690590,1297101524), powerIntervalFromScaled (559686231/2141456000:ℚ) (536504438018,543752121207)⟩,⟨powerIntervalFromScaled (29329068179166203/62500000000000000:ℚ) (3311296617373,3316596769419), powerIntervalFromScaled (35148467818777299/40000000000000000:ℚ) (8278834006470,8281097115830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4957913767,5134026998), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (28469241144178703/62500000000000000:ℚ) (3170448480308,3175722929577), powerIntervalFromScaled (35133614926069299/40000000000000000:ℚ) (8273723886954,8275992993760)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (257351689/1070728000:ℚ) (446939091095,453356516735)⟩,⟨powerIntervalFromScaled (415884798772570029/500000000000000000:ℚ) (7640786850843,7643762594889), powerIntervalFromScaled (28724214864796111/31250000000000000:ℚ) (8841601374518,8843176706811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (536504438018,543752121207), powerIntervalFromScaled (663312269/2055797760:ℚ) (849274450794,858935757377)⟩,⟨powerIntervalFromScaled (395605836740470029/500000000000000000:ℚ) (7102691573381,7106208652240), powerIntervalFromScaled (13875558172002743/15625000000000000:ℚ) (8407476472958,8409587107714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1045017580248,1055900582966)⟩,⟨powerIntervalFromScaled (385757595461020029/500000000000000000:ℚ) (6845883373068,6849638291477), powerIntervalFromScaled (6831187133287309/7812500000000000:ℚ) (8219447538159,8221780063805)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (446939091095,453356516735), powerIntervalFromScaled (584166857/2141456000:ℚ) (588985376754,596686531154)⟩,⟨powerIntervalFromScaled (880473486582536277/1000000000000000000:ℚ) (8303093248423,8305327824000), powerIntervalFromScaled (924740418835125311/1000000000000000000:ℚ) (8919916327997,8921391768067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (849274450794,858935757377), powerIntervalFromScaled (12105316877/34263296000:ℚ) (1035048052901,1045873219081)⟩,⟨powerIntervalFromScaled (835554817789836277/1000000000000000000:ℚ) (7691635626946,7694557320778), powerIntervalFromScaled (884506882865225311/1000000000000000000:ℚ) (8358715919622,8360884685428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1045017580248,1055900582966), powerIntervalFromScaled (497627963/1284873600:ℚ) (1264552102476,1276604245171)⟩,⟨powerIntervalFromScaled (812481715180836277/1000000000000000000:ℚ) (7383342944417,7386584764433), powerIntervalFromScaled (864932569919825311/1000000000000000000:ℚ) (8089875051989,8092356874781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (584166857/2141456000:ℚ) (588985376754,596686531154), powerIntervalFromScaled (5106487/16730125:ℚ) (752451024177,761433547531)⟩,⟨powerIntervalFromScaled (222964746876406503/250000000000000000:ℚ) (8460406165730,8462453236528), powerIntervalFromScaled (467937634779464671/500000000000000000:ℚ) (9077251396514,9078523157946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12105316877/34263296000:ℚ) (1035048052901,1045873219081), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1240856131800,1252791137073)⟩,⟨powerIntervalFromScaled (210680807137856503/250000000000000000:ℚ) (7788223478597,7791041167903), powerIntervalFromScaled (445634500972114671/500000000000000000:ℚ) (8452231505298,8454288424478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1264552102476,1276604245171), powerIntervalFromScaled (674132563/1606092000:ℚ) (1506902845992,1520041706756)⟩,⟨powerIntervalFromScaled (203999542895781503/250000000000000000:ℚ) (7430070897491,7433265373659), powerIntervalFromScaled (434159298493364671/500000000000000000:ℚ) (8136181429645,8138610238868)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (752451024177,761433547531), powerIntervalFromScaled (144618763/428291200:ℚ) (937774396089,948011304699)⟩,⟨powerIntervalFromScaled (28083205670853759/31250000000000000:ℚ) (8554854563829,8556787023285), powerIntervalFromScaled (235623496765517929/250000000000000000:ℚ) (9171183921396,9172332198896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1240856131800,1252791137073), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1467001233564,1479974363269)⟩,⟨powerIntervalFromScaled (26420821112822509/31250000000000000:ℚ) (7825284009231,7828061331423), powerIntervalFromScaled (223413369074942929/250000000000000000:ℚ) (8485285372171,8487302399672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1506902845992,1520041706756), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1772402832512,1786526229055)⟩,⟨powerIntervalFromScaled (25462846532241259/31250000000000000:ℚ) (7414286115624,7417496632272), powerIntervalFromScaled (216762201220142929/250000000000000000:ℚ) (8118806331155,8121255076920)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (937774396089,948011304699), powerIntervalFromScaled (396278647/1070728000:ℚ) (1145357055698,1156798403077)⟩,⟨powerIntervalFromScaled (450439428770920643/500000000000000000:ℚ) (8585692546904,8587587257873), powerIntervalFromScaled (944589668230379289/1000000000000000000:ℚ) (9200989249981,9202098054068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1467001233564,1479974363269), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1713766671093,1727689427389)⟩,⟨powerIntervalFromScaled (421894877555320643/500000000000000000:ℚ) (7802626421503,7805428453036), powerIntervalFromScaled (891666984482879289/1000000000000000000:ℚ) (8457745556644,8459795834051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1772402832512,1786526229055), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2061364570642,2076351549354)⟩,⟨powerIntervalFromScaled (404461771457070643/500000000000000000:ℚ) (7336155425740,7339444621376), powerIntervalFromScaled (861126824588079289/1000000000000000000:ℚ) (8037928354970,8040469192552)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1145357055698,1156798403077), powerIntervalFromScaled (862020773/2141456000:ℚ) (1375570000843,1388144287349)⟩,⟨powerIntervalFromScaled (898507653329578597/1000000000000000000:ℚ) (8552700152876,8554635243528), powerIntervalFromScaled (942161961658464339/1000000000000000000:ℚ) (9166464569076,9167619083939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1713766671093,1727689427389), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1981419046070,1996186951796)⟩,⟨powerIntervalFromScaled (837703386884878597/1000000000000000000:ℚ) (7720545736005,7723436482669), powerIntervalFromScaled (885321000118964339/1000000000000000000:ℚ) (8369957229388,8372112629978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2061364570642,2076351549354), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2374082667768,2389794379646)⟩,⟨powerIntervalFromScaled (798342644099878597/1000000000000000000:ℚ) (7196399847935,7199826771159), powerIntervalFromScaled (850561210164064339/1000000000000000000:ℚ) (7894267301278,7896968810692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1375570000843,1388144287349), powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221)⟩,⟨powerIntervalFromScaled (891554006933524383/1000000000000000000:ℚ) (8456180136463,8458232299976), powerIntervalFromScaled (467608496681785033/500000000000000000:ℚ) (9067925863355,9069209807740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1981419046070,1996186951796), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2270210292394,2285703606664)⟩,⟨powerIntervalFromScaled (827221024789224383/1000000000000000000:ℚ) (7579824514040,7582864413553), powerIntervalFromScaled (437316044420435033/500000000000000000:ℚ) (8222745308123,8225073995258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2374082667768,2389794379646), powerIntervalFromScaled (882523/1606092:ℚ) (2710835959803,2727116442621)⟩,⟨powerIntervalFromScaled (783079741193524383/1000000000000000000:ℚ) (6996303745717,6999921011251), powerIntervalFromScaled (417682863335535033/500000000000000000:ℚ) (7689092946595,7692017354763)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221), powerIntervalFromScaled (107041121/214145600:ℚ) (2205334416373,2220680301460)⟩,⟨powerIntervalFromScaled (212484841104473149/250000000000000000:ℚ) (7885837540011,7888548360635), powerIntervalFromScaled (935482779778392897/1000000000000000000:ℚ) (9071690788234,9072969815759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2270210292394,2285703606664), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2912153596473,2928680597533)⟩,⟨powerIntervalFromScaled (194784833702648149/250000000000000000:ℚ) (6944935004211,6948599809197), powerIntervalFromScaled (871337590358292897/1000000000000000000:ℚ) (8177538595746,8179919735371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2710835959803,2727116442621), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3457494892801,3474380028875)⟩,⟨powerIntervalFromScaled (181142347919098149/250000000000000000:ℚ) (6245981792944,6250237070750), powerIntervalFromScaled (827275023617392897/1000000000000000000:ℚ) (7580547330415,7583586473392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2205334416373,2220680301460), powerIntervalFromScaled (151167271/267682000:ℚ) (2877452463128,2893941658624)⟩,⟨powerIntervalFromScaled (808469320696258733/1000000000000000000:ℚ) (7330138526323,7333433731361), powerIntervalFromScaled (895037927480815971/1000000000000000000:ℚ) (8504495463647,8506489221536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2912153596473,2928680597533), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3641375992950,3658289479498)⟩,⟨powerIntervalFromScaled (732034538608858733/1000000000000000000:ℚ) (6340211206023,6344393210258), powerIntervalFromScaled (824356009470815971/1000000000000000000:ℚ) (7541505252412,7544585115894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3457494892801,3474380028875), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4303316824062,4319993791810)⟩,⟨powerIntervalFromScaled (665864107377658733/1000000000000000000:ℚ) (5520729690411,5525477668736), powerIntervalFromScaled (769821879838015971/1000000000000000000:ℚ) (6823945146152,6827719743900)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2877452463128,2893941658624), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (419972376843712769/500000000000000000:ℚ) (7750740923016,7753599179822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3641375992950,3658289479498), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280)⟩,⟨powerIntervalFromScaled (576978279994270289/1000000000000000000:ℚ) (4478109428146,4483318431845), powerIntervalFromScaled (381776200352612769/500000000000000000:ℚ) (6742912626581,6746759026794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4303316824062,4319993791810), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (348679158797012769/500000000000000000:ℚ) (5906305220214,5910807342478)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (463306016739329971/500000000000000000:ℚ) (8946301462543,8947743023640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (420735201644829971/500000000000000000:ℚ) (7771315385120,7774151406472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (374159615570329971/500000000000000000:ℚ) (6547302989489,6551316883364)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (89889427/66920500:ℚ) (18970740075755,19026800652632)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (21045449191665299/40000000000000000:ℚ) (3913560366096,3918876765748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19634905138606,19696051474321)⟩,⟨powerIntervalFromScaled (66380455169718643/1000000000000000000:ℚ) (190196105736,191289752772), powerIntervalFromScaled (23722452478421299/40000000000000000:ℚ) (4661623505013,4666774744883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22655953002131,22741500694218)⟩,⟨powerIntervalFromScaled (316303180143318643/1000000000000000000:ℚ) (1860957841229,1865491454943), powerIntervalFromScaled (35904249358009299/40000000000000000:ℚ) (8540168525786,8542118905844)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (89889427/66920500:ℚ) (18970740075755,19026800652632), powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580)⟩,⟨powerIntervalFromScaled (10333394410178703/62500000000000000:ℚ) (721375853323,724125599394), powerIntervalFromScaled (793848323589755381/1000000000000000000:ℚ) (7137294707885,7140778702368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19634905138606,19696051474321), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23664585903836,23758710596347)⟩,⟨powerIntervalFromScaled (14484426052997453/62500000000000000:ℚ) (1181420082388,1185077161022), powerIntervalFromScaled (843411199166455381/1000000000000000000:ℚ) (7797513239353,7800320833948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22655953002131,22741500694218), powerIntervalFromScaled (79676453/50190375:ℚ) (27260870952634,27387148864132)⟩,⟨powerIntervalFromScaled (33365975200028703/62500000000000000:ℚ) (3997722603195,4003030080824), powerIntervalFromScaled (1206255025944955381/1000000000000000000:ℚ) (13146088076469,13151300206427)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580), powerIntervalFromScaled (1646621269/1070728000:ℚ) (25445125504648,25554873937893)⟩,⟨powerIntervalFromScaled (94198866972475993/200000000000000000:ℚ) (3329136992945,3334439774075), powerIntervalFromScaled (825482942272158421/1000000000000000000:ℚ) (7556570543250,7559634728318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23664585903836,23758710596347), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25832139003135,25945361460971)⟩,⟨powerIntervalFromScaled (104027354683355993/200000000000000000:ℚ) (3848541357852,3853862859900), powerIntervalFromScaled (864531694579958421/1000000000000000000:ℚ) (8084398312961,8086886380470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27260870952634,27387148864132), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29736303205442,29886015844036)⟩,⟨powerIntervalFromScaled (175953055659315993/200000000000000000:ℚ) (8293338778903,8295584840044), powerIntervalFromScaled (1258597132886458421/1000000000000000000:ℚ) (13986412822123,13993214549401)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (1646621269/1070728000:ℚ) (25445125504648,25554873937893), powerIntervalFromScaled (429021187/267682000:ℚ) (27832054776474,27963650543563)⟩,⟨powerIntervalFromScaled (572813304393033433/1000000000000000000:ℚ) (4430965763950,4436187867881), powerIntervalFromScaled (190306770368601847/200000000000000000:ℚ) (9299968946652,9300945666020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25832139003135,25945361460971), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28102446386368,28236578647073)⟩,⟨powerIntervalFromScaled (611514654241733433/1000000000000000000:ℚ) (4875025082312,4880096032853), powerIntervalFromScaled (195765332438801847/200000000000000000:ℚ) (9692208423470,9692646898118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29736303205442,29886015844036), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32328113285534,32503389777370)⟩,⟨powerIntervalFromScaled (1001931074472433433/1000000000000000000:ℚ) (10028181356357,10028222252928), powerIntervalFromScaled (281101555044741847/200000000000000000:ℚ) (16430344556575,16442171554639)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27832054776474,27963650543563), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30334759929477,30490285188200)⟩,⟨powerIntervalFromScaled (135039304975410717/200000000000000000:ℚ) (5634126622317,5638806219867), powerIntervalFromScaled (16850867780041117/15625000000000000:ℚ) (11164753686754,11166536421979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28102446386368,28236578647073), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30476188537406,30633095513653)⟩,⟨powerIntervalFromScaled (140447137173290717/200000000000000000:ℚ) (5966747859480,5971208078526), powerIntervalFromScaled (34148017827122859/31250000000000000:ℚ) (11381070881911,11383204705880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32328113285534,32503389777370), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35037065757960,35240095170991)⟩,⟨powerIntervalFromScaled (224960475156610717/200000000000000000:ℚ) (11871502436664,11874454175471), powerIntervalFromScaled (48544891756304109/31250000000000000:ℚ) (19012657920054,19030368987909)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30334759929477,30490285188200), powerIntervalFromScaled (3640559933/2141456000:ℚ) (31629774390458,31798064392775)⟩,⟨powerIntervalFromScaled (853171968717029311/1000000000000000000:ℚ) (7929689814296,7932352055228), powerIntervalFromScaled (1072429965743664937/1000000000000000000:ℚ) (11073875769729,11075512815600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30476188537406,30633095513653), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31702054469944,31871064291320)⟩,⟨powerIntervalFromScaled (867314829509929311/1000000000000000000:ℚ) (8122445487488,8124890062056), powerIntervalFromScaled (1079729955598164937/1000000000000000000:ℚ) (11184004406934,11185818141722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35037065757960,35240095170991), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36435702815767,36653447895380)⟩,⟨powerIntervalFromScaled (1323402551565329311/1000000000000000000:ℚ) (15049219309999,15058136006286), powerIntervalFromScaled (1557968316004164937/1000000000000000000:ℚ) (19093619519613,19111523691293)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/2141456000:ℚ) (31629774390458,31798064392775), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (453798719522787231/500000000000000000:ℚ) (8679390630133,8681169666405), powerIntervalFromScaled (1133592399917457823/1000000000000000000:ℚ) (12007073431084,12010256509272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31702054469944,31871064291320), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (457412723497087231/500000000000000000:ℚ) (8780550715512,8782203224161), powerIntervalFromScaled (1133592399917457823/1000000000000000000:ℚ) (12007073431084,12010256509272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36435702815767,36653447895380), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (694095140788237231/500000000000000000:ℚ) (16135877104542,16147068957938), powerIntervalFromScaled (1629723250196957823/1000000000000000000:ℚ) (20389839058233,20410901393517)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T16Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T16Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (221487453/428291200:ℚ) (2375033565406,2390747178680)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (428014890571058421/1000000000000000000:ℚ) (2894837967536,2900035524550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1485178162647,1498227401991)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (461763727/1070728000:ℚ) (1598580929520,1612082342739)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2375033565406,2390747178680), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3331079680866,3347919433427)⟩,⟨powerIntervalFromScaled (11803022477791203/62500000000000000:ℚ) (876041817484,879133965553), powerIntervalFromScaled (485416782991155381/1000000000000000000:ℚ) (3479102504065,3484421986075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1485178162647,1498227401991), powerIntervalFromScaled (772306339/1511616000:ℚ) (2313123922698,2328710058132)⟩,⟨powerIntervalFromScaled (18173081073384953/62500000000000000:ℚ) (1645644017980,1649946637152), powerIntervalFromScaled (574402323267055381/1000000000000000000:ℚ) (4448933412720,4454150608979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1598580929520,1612082342739), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2530296856659,2546297956463)⟩,⟨powerIntervalFromScaled (16813156708816203/62500000000000000:ℚ) (1468892769625,1472975427959), powerIntervalFromScaled (563062046579755381/1000000000000000000:ℚ) (4321208480742,4326458259194)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3331079680866,3347919433427), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3875190678095,3892078944307)⟩,⟨powerIntervalFromScaled (331805334301818643/1000000000000000000:ℚ) (1995686351060,2000345853029), powerIntervalFromScaled (29554859550389623/62500000000000000:ℚ) (3348602328589,3353907820452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2313123922698,2328710058132), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2802132803391,2818533296532)⟩,⟨powerIntervalFromScaled (439159899079318643/1000000000000000000:ℚ) (3005610268676,3010843102017), powerIntervalFromScaled (35917083038939623/62500000000000000:ℚ) (4452000063524,4457216411661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2530296856659,2546297956463), powerIntervalFromScaled (499341369/856582400:ℚ) (3083684328925,3100370741250)⟩,⟨powerIntervalFromScaled (410976154607518643/1000000000000000000:ℚ) (2728047544631,2733180331259), powerIntervalFromScaled (34559752201683373/62500000000000000:ℚ) (4208378985740,4213653007821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3875190678095,3892078944307), powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300)⟩,⟨powerIntervalFromScaled (89015855637180219/250000000000000000:ℚ) (2212370931622,2217205608515), powerIntervalFromScaled (19652683868757299/40000000000000000:ℚ) (3541052184662,3546375811591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2802132803391,2818533296532), powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518)⟩,⟨powerIntervalFromScaled (117054771006730219/250000000000000000:ℚ) (3300519795882,3305818292430), powerIntervalFromScaled (23944915367573299/40000000000000000:ℚ) (4725622114207,4730750730272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3083684328925,3100370741250), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (108190982939505219/250000000000000000:ℚ) (2941879074568,2947092348413), powerIntervalFromScaled (22818709265437299/40000000000000000:ℚ) (4404485428731,4409714573222)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4775545741582,4791763562454)⟩,⟨powerIntervalFromScaled (198964446486620029/500000000000000000:ℚ) (2602459819801,2607534137942), powerIntervalFromScaled (465085567036837229/1000000000000000000:ℚ) (3268302150894,3273595393916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3631726752939,3648639830096)⟩,⟨powerIntervalFromScaled (256120633104520029/500000000000000000:ℚ) (3763499582466,3768825354886), powerIntervalFromScaled (577271087064837229/1000000000000000000:ℚ) (4481429649974,4486637703901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4025929636009,4042767079984)⟩,⟨powerIntervalFromScaled (236414270610120029/500000000000000000:ℚ) (3348093266016,3353398689076), powerIntervalFromScaled (541822828445537229/1000000000000000000:ℚ) (4085177141066,4090472632185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4775545741582,4791763562454), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5098376091720,5114155448001)⟩,⟨powerIntervalFromScaled (398437123605051899/1000000000000000000:ℚ) (2607316803907,2612393543701), powerIntervalFromScaled (7252056135183993/15625000000000000:ℚ) (3258513559546,3263805115571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3631726752939,3648639830096), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3934251586038,3951123086666)⟩,⟨powerIntervalFromScaled (514740359738551899/1000000000000000000:ℚ) (3790352214002,3795676935456), powerIntervalFromScaled (18078546609877361/31250000000000000:ℚ) (4495526255080,4500730236981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4025929636009,4042767079984), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4370368572964,4386994240502)⟩,⟨powerIntervalFromScaled (471153244354951899/1000000000000000000:ℚ) (3330777957163,3336080973157), powerIntervalFromScaled (16846662600283611/31250000000000000:ℚ) (4055147422018,4060447337344)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5098376091720,5114155448001), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5264085046727,5279602580659)⟩,⟨powerIntervalFromScaled (412181881632036277/1000000000000000000:ℚ) (2739747310227,2744885111519), powerIntervalFromScaled (223012896359691929/500000000000000000:ℚ) (3074501492545,3079753270078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3934251586038,3951123086666), powerIntervalFromScaled (27284947057/41115955200:ℚ) (4090437433023,4107245162789)⟩,⟨powerIntervalFromScaled (529417623419036277/1000000000000000000:ℚ) (3949267471318,3954580402278), powerIntervalFromScaled (281219121643791929/500000000000000000:ℚ) (4314216740950,4319468146749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4370368572964,4386994240502), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4548339541639,4564806369359)⟩,⟨powerIntervalFromScaled (483661502762036277/1000000000000000000:ℚ) (3460739818752,3466057766705), powerIntervalFromScaled (259413272297491929/500000000000000000:ℚ) (3834387559091,3839709962128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5264085046727,5279602580659), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5432666654959,5447893314477)⟩,⟨powerIntervalFromScaled (204792354898585021/500000000000000000:ℚ) (2714565316075,2719692233950), powerIntervalFromScaled (443025823271925311/1000000000000000000:ℚ) (3044339731208,3049583492617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27284947057/41115955200:ℚ) (4090437433023,4107245162789), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4249919725993,4266634125103)⟩,⟨powerIntervalFromScaled (263855314367285021/500000000000000000:ℚ) (3930679718168,3935994513357), powerIntervalFromScaled (560390584642325311/1000000000000000000:ℚ) (4291291205002,4296547831640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4548339541639,4564806369359), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4730161804941,4746433400322)⟩,⟨powerIntervalFromScaled (239865350606335021/500000000000000000:ℚ) (3419729527776,3425043539421), powerIntervalFromScaled (514600373780725311/1000000000000000000:ℚ) (3788846480436,3794171268125)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5432666654959,5447893314477), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5604128403302,5619034648389)⟩,⟨powerIntervalFromScaled (101524719354956503/250000000000000000:ℚ) (2680882468511,2685994299718), powerIntervalFromScaled (439136385126729533/1000000000000000000:ℚ) (3005375181035,3010607945847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4249919725993,4266634125103), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4412708892373,4429299732568)⟩,⟨powerIntervalFromScaled (131268092250481503/250000000000000000:ℚ) (3902005745247,3907323166605), powerIntervalFromScaled (557411078023329533/1000000000000000000:ℚ) (4258001637055,4263265529030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4730161804941,4746433400322), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4915847848191,4931887012614)⟩,⟨powerIntervalFromScaled (118703410249331503/250000000000000000:ℚ) (3368647217786,3373955329955), powerIntervalFromScaled (509386870128529533/1000000000000000000:ℚ) (3732903026688,3738229658578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5604128403302,5619034648389), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5778477691014,5793033498419)⟩,⟨powerIntervalFromScaled (401727553874055743/1000000000000000000:ℚ) (2638831318082,2643923453610), powerIntervalFromScaled (217180483452064671/500000000000000000:ℚ) (2957751987797,2962970318356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4412708892373,4429299732568), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4578815211907,4595251604260)⟩,⟨powerIntervalFromScaled (521505743289955743/1000000000000000000:ℚ) (3863347270624,3868667749572), powerIntervalFromScaled (276751458998514671/500000000000000000:ℚ) (4214460573104,4219733398990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4915847848191,4931887012614), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5105409975572,5121178713964)⟩,⟨powerIntervalFromScaled (468913032319555743/1000000000000000000:ℚ) (3307668183877,3312967784212), powerIntervalFromScaled (251594511207614671/500000000000000000:ℚ) (3666739682870,3672066928493)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5778477691014,5793033498419), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5955721831969,5969896699814)⟩,⟨powerIntervalFromScaled (1548726726389923/3906250000000000:ℚ) (2588572118700,2593639440048), powerIntervalFromScaled (214351603699679009/500000000000000000:ℚ) (2901641181760,2906841079807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4578815211907,4595251604260), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4748248821223,4764499223714)⟩,⟨powerIntervalFromScaled (4039170230982971/7812500000000000:ℚ) (3814832349586,3820155873013), powerIntervalFromScaled (274334727655029009/500000000000000000:ℚ) (4160806354076,4166089293081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5105409975572,5121178713964), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5298860315855,5314319846057)⟩,⟨powerIntervalFromScaled (14438491479110009/31250000000000000:ℚ) (3236999813896,3242287512437), powerIntervalFromScaled (248004989471779009/500000000000000000:ℚ) (3590570146848,3595895957682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5955721831969,5969896699814), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6135868056816,6149631009100)⟩,⟨powerIntervalFromScaled (24396361688719529/62500000000000000:ℚ) (2530293347627,2535330124465), powerIntervalFromScaled (105541726570717929/250000000000000000:ℚ) (2837241170390,2842417975069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4748248821223,4764499223714), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4921019718185,4937051943068)⟩,⟨powerIntervalFromScaled (31974980851419529/62500000000000000:ℚ) (3756615639594,3761941636873), powerIntervalFromScaled (135728551839367929/250000000000000000:ℚ) (4097203388213,4102497017837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5298860315855,5314319846057), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5496210827858,5511321589730)⟩,⟨powerIntervalFromScaled (28385795559782029/62500000000000000:ℚ) (3156882407689,3162153909457), powerIntervalFromScaled (121963264473567929/250000000000000000:ℚ) (3504640084569,3509961467031)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6135868056816,6149631009100), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6504895277005,6517739595586)⟩,⟨powerIntervalFromScaled (182392369145470643/500000000000000000:ℚ) (2291976900629,2296868044568), powerIntervalFromScaled (424780302157679289/1000000000000000000:ℚ) (2862935372279,2868121641760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4921019718185,4937051943068), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5276612697362,5292109456554)⟩,⟨powerIntervalFromScaled (243673876097070643/500000000000000000:ℚ) (3499338515317,3504659525463), powerIntervalFromScaled (546265136020779289/1000000000000000000:ℚ) (4134197920089,4139485503927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5496210827858,5511321589730), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5902659383470,5916950860356)⟩,⟨powerIntervalFromScaled (212431805906970643/500000000000000000:ℚ) (2863755651425,2868942217552), powerIntervalFromScaled (488746025053479289/1000000000000000000:ℚ) (3514015110409,3519337122860)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6504895277005,6517739595586), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347)⟩,⟨powerIntervalFromScaled (308452176229778597/1000000000000000000:ℚ) (1793868192314,1798333909679), powerIntervalFromScaled (211142232873685033/500000000000000000:ℚ) (2838395412882,2843572649944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5276612697362,5292109456554), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083)⟩,⟨powerIntervalFromScaled (433093734156178597/1000000000000000000:ℚ) (2945154768679,2950369096208), powerIntervalFromScaled (272556361855835033/500000000000000000:ℚ) (4121463359602,4126753078847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5902659383470,5916950860356), powerIntervalFromScaled (536919011/642436800:ℚ) (6762867046265,6775011954171)⟩,⟨powerIntervalFromScaled (359820886647378597/1000000000000000000:ℚ) (2246559244796,2251418672175), powerIntervalFromScaled (241254027550435033/500000000000000000:ℚ) (3448689846750,3454006711445)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199940794813062769/500000000000000000:ℚ) (2621136651629,2626220210313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (262431422846062769/500000000000000000:ℚ) (3899731377550,3905048994189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6762867046265,6775011954171), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225701647686862769/500000000000000000:ℚ) (3128801150644,3134066282683)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15167171260344,15196313775481)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3919413775481/10000000000000:ℚ) (2545454902972,2550499811379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14024861822245,14046739977334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1384919988667/5000000000000:ℚ) (1532926569189,1537092292479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2356527034761/5000000000000:ℚ) (3332349489245,3337652729069)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15167171260344,15196313775481), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17624525621307,17670613104091)⟩,⟨powerIntervalFromScaled (3981263093306567/15625000000000000:ℚ) (1356940145983,1360867748136), powerIntervalFromScaled (292227651928485033/500000000000000000:ℚ) (4563136138456,4568319704863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14024861822245,14046739977334), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16587484753566,16626213391765)⟩,⟨powerIntervalFromScaled (4392809192553759/31250000000000000:ℚ) (569135881237,571501315342), powerIntervalFromScaled (240007666312185033/500000000000000000:ℚ) (3422693922025,3428008241965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522), powerIntervalFromScaled (574496653/428291200:ℚ) (18913849248473,18969479158867)⟩,⟨powerIntervalFromScaled (5213125426706567/15625000000000000:ℚ) (2011827122028,2016500803900), powerIntervalFromScaled (357170954667285033/500000000000000000:ℚ) (6117609707431,6121961494562)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17624525621307,17670613104091), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18928063318728,18983800755998)⟩,⟨powerIntervalFromScaled (447214701828636277/1000000000000000000:ℚ) (3086480737482,3091735579686), powerIntervalFromScaled (318886941417064671/500000000000000000:ℚ) (5183837740547,5188768724091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16587484753566,16626213391765), powerIntervalFromScaled (263954041/201548800:ℚ) (17956073467482,18004574186619)⟩,⟨powerIntervalFromScaled (343510615054536277/1000000000000000000:ℚ) (2099363789775,2104111144978), powerIntervalFromScaled (269925612948114671/500000000000000000:ℚ) (4063479727255,4068778447154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18913849248473,18969479158867), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20495112049944,20562999904368)⟩,⟨powerIntervalFromScaled (576147064545236277/1000000000000000000:ℚ) (4468688273137,4473899952424), powerIntervalFromScaled (397846898835564671/500000000000000000:ℚ) (7161546064978,7165006727894)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18928063318728,18983800755998), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19598671227361,19659537383508)⟩,⟨powerIntervalFromScaled (547279000277951899/1000000000000000000:ℚ) (4145411718515,4150697374961), powerIntervalFromScaled (5095780509068559/7812500000000000:ℚ) (5356736211495,5361577104195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (17956073467482,18004574186619), powerIntervalFromScaled (137031258847/102789888000:ℚ) (18662347952043,18716083537647)⟩,⟨powerIntervalFromScaled (450080015153351899/1000000000000000000:ℚ) (3115411446354,3120673412940), powerIntervalFromScaled (17434828767958611/31250000000000000:ℚ) (4263620779371,4268883471322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20495112049944,20562999904368), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21311463997924,21385904920970)⟩,⟨powerIntervalFromScaled (703983873399551899/1000000000000000000:ℚ) (5988459431517,5992904381919), powerIntervalFromScaled (12889010295421493/15625000000000000:ℚ) (7548731687878,7551804036249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19598671227361,19659537383508), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (290796185977370029/500000000000000000:ℚ) (4530520057238,4535713654658), powerIntervalFromScaled (690925484125937229/1000000000000000000:ℚ) (5826884077172,5831439898613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137031258847/102789888000:ℚ) (18662347952043,18716083537647), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (243980022211470029/500000000000000000:ℚ) (3505762891179,3511084351003), powerIntervalFromScaled (600371231970937229/1000000000000000000:ℚ) (4745797648225,4750918871413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21311463997924,21385904920970), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875)⟩,⟨powerIntervalFromScaled (376435824505520029/500000000000000000:ℚ) (6605570284442,6609535158426), powerIntervalFromScaled (878748502184237229/1000000000000000000:ℚ) (8279340592890,8281603107452)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20977736856566,21049480988810)⟩,⟨powerIntervalFromScaled (76835149363645121/125000000000000000:ℚ) (4911945955618,4917001627139), powerIntervalFromScaled (29136170536377299/40000000000000000:ℚ) (6294332173563,6298550108538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20119079209674,20183999007047)⟩,⟨powerIntervalFromScaled (65603284804782621/125000000000000000:ℚ) (3899334484252,3904652134773), powerIntervalFromScaled (25674242609325299/40000000000000000:ℚ) (5232379543014,5237286063580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875), powerIntervalFromScaled (443741869/302323200:ℚ) (22995872041634,23084287403510)⟩,⟨powerIntervalFromScaled (100124511106945121/125000000000000000:ℚ) (7231367607333,7234760435301), powerIntervalFromScaled (37275396195177299/40000000000000000:ℚ) (9020767935050,9022113274392)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20977736856566,21049480988810), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21330413229154,21405008009640)⟩,⟨powerIntervalFromScaled (332855091543660239/500000000000000000:ℚ) (5518865482131,5523614556657), powerIntervalFromScaled (182198926109435657/250000000000000000:ℚ) (6299274106172,6303488193985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20119079209674,20183999007047), powerIntervalFromScaled (286136007379/205579776000:ℚ) (20492498402798,20560365516218)⟩,⟨powerIntervalFromScaled (289922209199060239/500000000000000000:ℚ) (4510642740588,4515842284808), powerIntervalFromScaled (161082863773885657/250000000000000000:ℚ) (5261884175587,5266775508443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22995872041634,23084287403510), powerIntervalFromScaled (76085769667/51394944000:ℚ) (23427783338974,23519876090042)⟩,⟨powerIntervalFromScaled (433761850797060239/500000000000000000:ℚ) (8125303170540,8127744467983), powerIntervalFromScaled (235070628119485657/250000000000000000:ℚ) (9139764850869,9140954587414)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21330413229154,21405008009640), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21686261909432,21763760435964)⟩,⟨powerIntervalFromScaled (170447684398530219/250000000000000000:ℚ) (5714689205169,5719318212338), powerIntervalFromScaled (746144009376972423/1000000000000000000:ℚ) (6519519456320,6523556460725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286136007379/205579776000:ℚ) (20492498402798,20560365516218), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20869622873413,20940498625787)⟩,⟨powerIntervalFromScaled (149499813739630219/250000000000000000:ℚ) (4718432139101,4723563359685), powerIntervalFromScaled (663817828359272423/1000000000000000000:ℚ) (5495963029494,5500725496829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (23427783338974,23519876090042), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23864031053144,23959875681936)⟩,⟨powerIntervalFromScaled (222881937144030219/250000000000000000:ℚ) (8455816312998,8457868914805), powerIntervalFromScaled (965755533974172423/1000000000000000000:ℚ) (9503718572907,9504418621460)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21686261909432,21763760435964), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22045287011908,22125742697406)⟩,⟨powerIntervalFromScaled (697554664447001043/1000000000000000000:ℚ) (5908734690249,5913235145420), powerIntervalFromScaled (47698749414589623/62500000000000000:ℚ) (6738108871929,6741959484683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20869622873413,20940498625787), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21250457918743,21324404037646)⟩,⟨powerIntervalFromScaled (615890760845101043/1000000000000000000:ℚ) (4926072291481,4931122010739), powerIntervalFromScaled (42690382791089623/62500000000000000:ℚ) (5730067311251,5734686474133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23864031053144,23959875681936), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24304621456459,24404292934833)⟩,⟨powerIntervalFromScaled (915331578818201043/1000000000000000000:ℚ) (8787648160693,8789291728636), powerIntervalFromScaled (61939688398508373/62500000000000000:ℚ) (9869307809330,9869495688329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22045287011908,22125742697406), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22407492625233,22490959196088)⟩,⟨powerIntervalFromScaled (712999415500292849/1000000000000000000:ℚ) (6100821694385,6105185816369), powerIntervalFromScaled (779900858397384221/1000000000000000000:ℚ) (6954853223824,6958508892610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21250457918743,21324404037646), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21635008799345,21712087414692)⟩,⟨powerIntervalFromScaled (633516506183792849/1000000000000000000:ℚ) (5133364991235,5138320713598), powerIntervalFromScaled (702013680257784221/1000000000000000000:ℚ) (5963992446963,5968454595591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24304621456459,24404292934833), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24749560777315,24853134557639)⟩,⟨powerIntervalFromScaled (938932859955392849/1000000000000000000:ℚ) (9120606661261,9121821601431), powerIntervalFromScaled (1016118394552484221/1000000000000000000:ℚ) (10235988238902,10236334230771)⟩⟩])

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (77/128:ℚ) (3302418032556,3319244463222)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22407492625233,22490959196088), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22589789394183,22674781652629)⟩,⟨powerIntervalFromScaled (369375691825109141/500000000000000000:ℚ) (6425374552156,6429488589708), powerIntervalFromScaled (388920313740097303/500000000000000000:ℚ) (6928030711836,6931711041055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21635008799345,21712087414692), powerIntervalFromScaled (196391633439/137053184000:ℚ) (21828679311909,21907347599298)⟩,⟨powerIntervalFromScaled (330751500530709141/500000000000000000:ℚ) (5467988441199,5472767080090), powerIntervalFromScaled (350548611073547303/500000000000000000:ℚ) (5952622119541,5957092211187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24749560777315,24853134557639), powerIntervalFromScaled (156719102893/102789888000:ℚ) (24973663216350,25079216591685)⟩,⟨powerIntervalFromScaled (486479099429209141/500000000000000000:ℚ) (9607438875542,9607995649499), powerIntervalFromScaled (509142060692897303/500000000000000000:ℚ) (10267828156770,10268221439028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3302418032556,3319244463222), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22589789394183,22674781652629), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22772882812553,22859414307004)⟩,⟨powerIntervalFromScaled (18658804564868621/25000000000000000:ℚ) (6522176784721,6526211586135), powerIntervalFromScaled (196460262896773109/250000000000000000:ℚ) (7032372398264,7035955957805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (196391633439/137053184000:ℚ) (21828679311909,21907347599298), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22023280739666,22103554381416)⟩,⟨powerIntervalFromScaled (16756029359183621/25000000000000000:ℚ) (5573824262575,5578540638925), powerIntervalFromScaled (177563764757073109/250000000000000000:ℚ) (6066548577110,6070937673391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156719102893/102789888000:ℚ) (24973663216350,25079216591685), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25198855200856,25306407213230)⟩,⟨powerIntervalFromScaled (24618489120286121/25000000000000000:ℚ) (9777857093865,9778174954295), powerIntervalFromScaled (257635085552423109/250000000000000000:ℚ) (10448600294611,10449264772790)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (79/128:ℚ) (3492282158188,3509176028281)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22772882812553,22859414307004), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22956773384307,23044857701908)⟩,⟨powerIntervalFromScaled (753872009722079911/1000000000000000000:ℚ) (6618395906568,6622349890423), powerIntervalFromScaled (396880486673780901/500000000000000000:ℚ) (7136147482553,7139632577802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22023280739666,22103554381416), powerIntervalFromScaled (594004296191/411159552000:ℚ) (22218813730119,22300708458200)⟩,⟨powerIntervalFromScaled (678911802433379911/1000000000000000000:ℚ) (5679472407926,5684123733400), powerIntervalFromScaled (359673024488380901/500000000000000000:ℚ) (6180314991639,6184620118954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25198855200856,25306407213230), powerIntervalFromScaled (158018406767/102789888000:ℚ) (25425137497327,25534707248055)⟩,⟨powerIntervalFromScaled (996469248552379911/1000000000000000000:ℚ) (9948463729019,9948538112484), powerIntervalFromScaled (521372963981130901/500000000000000000:ℚ) (10629608399920,10630548976254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3492282158188,3509176028281), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22956773384307,23044857701908), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23141461611862,23231112378388)⟩,⟨powerIntervalFromScaled (761310567163218643/1000000000000000000:ℚ) (6714011317357,6717882987110), powerIntervalFromScaled (200400017785524357/250000000000000000:ℚ) (7239334504519,7242719530144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (594004296191/411159552000:ℚ) (22218813730119,22300708458200), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22415278928580,22498810524474)⟩,⟨powerIntervalFromScaled (687514601744418643/1000000000000000000:ℚ) (5784910429345,5789493999581), powerIntervalFromScaled (182092471437674357/250000000000000000:ℚ) (6293898214982,6298116487514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158018406767/102789888000:ℚ) (25425137497327,25534707248055), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25652510869634,25764117519152)⟩,⟨powerIntervalFromScaled (1008146978465218643/1000000000000000000:ℚ) (10119062983647,10119236548288), powerIntervalFromScaled (263725146304624357/250000000000000000:ℚ) (10810829687507,10812051168886)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (81/128:ℚ) (3687903999439,3704817819181)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23141461611862,23231112378388), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23326947996091,23418178875850)⟩,⟨powerIntervalFromScaled (768667560534977811/1000000000000000000:ℚ) (6809002736148,6812790679390), powerIntervalFromScaled (809358027116755381/1000000000000000000:ℚ) (7341912320719,7345195759954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22415278928580,22498810524474), powerIntervalFromScaled (119766738413/82231910400:ℚ) (22612676978187,22697861272751)⟩,⟨powerIntervalFromScaled (696049292206777811/1000000000000000000:ℚ) (5890116237652,5894629431800), powerIntervalFromScaled (737326266806855381/1000000000000000000:ℚ) (6407275451584,6411404070871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25652510869634,25764117519152), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25880976079046,25994638846741)⟩,⟨powerIntervalFromScaled (1019772486312177811/1000000000000000000:ℚ) (10289727707388,10290153599255), powerIntervalFromScaled (1067004024205855381/1000000000000000000:ℚ) (10992241648918,10993748747146)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3687903999439,3704817819181), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23326947996091,23418178875850), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23513233036339,23606057732074)⟩,⟨powerIntervalFromScaled (775942698856621219/1000000000000000000:ℚ) (6903350195342,6907053083043), powerIntervalFromScaled (817034527094663409/1000000000000000000:ℚ) (7443860098586,7447040522507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119766738413/82231910400:ℚ) (22612676978187,22697861272751), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22811008519921,22897861393248)⟩,⟨powerIntervalFromScaled (704515597066221219/1000000000000000000:ℚ) (5995068092682,5999508372932), powerIntervalFromScaled (746214893212063409/1000000000000000000:ℚ) (6520424249191,6524460503676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25880976079046,25994638846741), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26110533884249,26226272048297)⟩,⟨powerIntervalFromScaled (1031345507152121219/1000000000000000000:ℚ) (10460510696293,10461193202810), powerIntervalFromScaled (1079055958716963409/1000000000000000000:ℚ) (11173822045649,11175619377716)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (83/128:ℚ) (3889309527995,3906194159403)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23513233036339,23606057732074), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23700317230431,23794749483223)⟩,⟨powerIntervalFromScaled (783135694472183093/1000000000000000000:ℚ) (6997034034929,7000650620674), powerIntervalFromScaled (206157315122324857/250000000000000000:ℚ) (7545157310813,7548233377598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22811008519921,22897861393248), powerIntervalFromScaled (201221029313/137053184000:ℚ) (23010274192622,23098811573904)⟩,⟨powerIntervalFromScaled (712913242830383093/1000000000000000000:ℚ) (6099744594099,6104109505195), powerIntervalFromScaled (188758867389349857/250000000000000000:ℚ) (6633322490015,6637263754588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26110533884249,26226272048297), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26341185041366,26459017938560)⟩,⟨powerIntervalFromScaled (1042865779263183093/1000000000000000000:ℚ) (10631390629264,10632333946463), powerIntervalFromScaled (272764026505749857/250000000000000000:ℚ) (11355548902620,11357640990977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3889309527995,3906194159403), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23700317230431,23794749483223), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23888201074684,23984254663853)⟩,⟨powerIntervalFromScaled (790246262973908547/1000000000000000000:ℚ) (7090034896988,7093564016201), powerIntervalFromScaled (166428384044566369/200000000000000000:ℚ) (7645783730007,7648754184191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (23010274192622,23098811573904), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23210474633003,23300712500395)⟩,⟨powerIntervalFromScaled (721241959193008547/1000000000000000000:ℚ) (6204124672662,6208411841404), powerIntervalFromScaled (152757540775406369/200000000000000000:ℚ) (6745948382357,6749792117883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26341185041366,26459017938560), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26572930303975,26692877329568)⟩,⟨powerIntervalFromScaled (1054333044067408547/1000000000000000000:ℚ) (10802346445103,10803554677945), powerIntervalFromScaled (220600837358866369/200000000000000000:ℚ) (11537400501988,11539791774835)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23888201074684,23984254663853), powerIntervalFromScaled (6043143193/4030976000:ℚ) (24076885063913,24174573806925)⟩,⟨powerIntervalFromScaled (398637061564231099/500000000000000000:ℚ) (7182333720419,7185774289587), powerIntervalFromScaled (209893050661249547/250000000000000000:ℚ) (7745719423563,7748583095281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23210474633003,23300712500395), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23411610475666,23503564856154)⟩,⟨powerIntervalFromScaled (364750739480181099/500000000000000000:ℚ) (6308187581915,6312394716656), powerIntervalFromScaled (193117826891974547/250000000000000000:ℚ) (6858280452621,6862024205459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26572930303975,26692877329568), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26805770423130,26927851030664)⟩,⟨powerIntervalFromScaled (532873523028781099/500000000000000000:ℚ) (10973357336374,10974834499073), powerIntervalFromScaled (278724981254724547/250000000000000000:ℚ) (11719355377150,11722050168724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (24076885063913,24174573806925), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24266369691444,24365707443814)⟩,⟨powerIntervalFromScaled (40210949840301631/50000000000000000:ℚ) (7273911735930,7277262751808), powerIntervalFromScaled (211729951864161393/250000000000000000:ℚ) (7844944748771,7847700552995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23411610475666,23503564856154), powerIntervalFromScaled (814542909/548212736:ℚ) (23613682353119,23707369322382)⟩,⟨powerIntervalFromScaled (36884576899066631/50000000000000000:ℚ) (6411912890316,6416037780436), powerIntervalFromScaled (195271498828361393/250000000000000000:ℚ) (6970297537735,6973938939241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26805770423130,26927851030664), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27039706147377,27163939848527)⟩,⟨powerIntervalFromScaled (53855376636386631/50000000000000000:ℚ) (11144402743537,11146152759892), powerIntervalFromScaled (281685761981986393/250000000000000000:ℚ) (11901392307056,11904394857933)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24266369691444,24365707443814), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24456655449125,24557656104321)⟩,⟨powerIntervalFromScaled (101385076113908061/125000000000000000:ℚ) (7364750461232,7368011000047), powerIntervalFromScaled (106773054704351453/125000000000000000:ℚ) (7943440348137,7946087283901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23613682353119,23707369322382), powerIntervalFromScaled (613321879687/411159552000:ℚ) (23816690895790,23912126578069)⟩,⟨powerIntervalFromScaled (93226484384845561/125000000000000000:ℚ) (6515280473719,6519320989105), powerIntervalFromScaled (98703935626201453/125000000000000000:ℚ) (7081978777917,7085515543945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27039706147377,27163939848527), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27274738222771,27401144587182)⟩,⟨powerIntervalFromScaled (136051781813070561/125000000000000000:ℚ) (11315462349303,11317489053037), powerIntervalFromScaled (142316660740113953/125000000000000000:ℚ) (12083490310711,12086804768112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24456655449125,24557656104321), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24647742827333,24750420316683)⟩,⟨powerIntervalFromScaled (81785868731759933/100000000000000000:ℚ) (7454831696456,7458000913101), powerIntervalFromScaled (861365799360650171/1000000000000000000:ℚ) (8041187144904,8043724294524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (23816690895790,23912126578069), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24020636732043,24117837300006)⟩,⟨powerIntervalFromScaled (75386223198409933/100000000000000000:ℚ) (6618270508239,6622224598742), powerIntervalFromScaled (798107497692950171/1000000000000000000:ℚ) (7193303609794,7196733540179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27274738222771,27401144587182), powerIntervalFromScaled (819326371/513949440:ℚ) (27510867392901,27639466048027)⟩,⟨powerIntervalFromScaled (109966696468219933/100000000000000000:ℚ) (11486516073247,11488823208347), powerIntervalFromScaled (1150270372495050171/1000000000000000000:ℚ) (12265628641935,12269259060035)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24647742827333,24750420316683), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24839632314985,24944000607584)⟩,⟨powerIntervalFromScaled (824552962802343969/1000000000000000000:ℚ) (7544137519755,7547214646976), powerIntervalFromScaled (217115900487428077/250000000000000000:ℚ) (8138166338765,8140592867047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24020636732043,24117837300006), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24225520488189,24324502162805)⟩,⟨powerIntervalFromScaled (761842353273343969/1000000000000000000:ℚ) (6720863463444,6724729158337), powerIntervalFromScaled (201628439367953077/250000000000000000:ℚ) (7304251759838,7307572737877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27510867392901,27639466048027), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27748094398899,27878905029846)⟩,⟨powerIntervalFromScaled (1110865419359143969/1000000000000000000:ℚ) (11657544066625,11660135287695), powerIntervalFromScaled (290488511043978077/250000000000000000:ℚ) (12447786784302,12451737124551)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24839632314985,24944000607584), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25032324399547,25138397502161)⟩,⟨powerIntervalFromScaled (166232633796878869/200000000000000000:ℚ) (7632650283105,7635634630683), powerIntervalFromScaled (175095511556819123/200000000000000000:ℚ) (8234359401756,8236674555200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24225520488189,24324502162805), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24431342788506,24532121838910)⟩,⟨powerIntervalFromScaled (153950397260958869/200000000000000000:ℚ) (6823040095856,6826815503277), powerIntervalFromScaled (162969998291799123/200000000000000000:ℚ) (7414803238102,7418013230020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27748094398899,27878905029846), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27986419979466,28119462328833)⟩,⟨powerIntervalFromScaled (224401875475158869/200000000000000000:ℚ) (11828526707389,11831405579999), powerIntervalFromScaled (234716808090259123/200000000000000000:ℚ) (12629944446309,12634218577753)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25032324399547,25138397502161), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25225819567043,25333611524020)⟩,⟨powerIntervalFromScaled (418844521132289281/500000000000000000:ℚ) (7720352608290,7723243562210), powerIntervalFromScaled (55150461390476451/62500000000000000:ℚ) (8329748074332,8331951180326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24431342788506,24532121838910), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24638104255252,24740696998615)⟩,⟨powerIntervalFromScaled (388795440580239281/500000000000000000:ℚ) (6924781442784,6928464749174), powerIntervalFromScaled (51444745606695201/62500000000000000:ℚ) (7524938332245,7528035386657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27986419979466,28119462328833), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28225844870883,28361138738605)⟩,⟨powerIntervalFromScaled (566549300128239281/500000000000000000:ℚ) (11999444595430,12002614596478), powerIntervalFromScaled (74072506481632701/62500000000000000:ℚ) (12812081556704,12816683256317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25225819567043,25333611524020), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25420118302067,25529643195242)⟩,⟨powerIntervalFromScaled (422065160883394659/500000000000000000:ℚ) (7807227383051,7810024404669), powerIntervalFromScaled (35570111746504661/40000000000000000:ℚ) (8424314361607,8426404827614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24638104255252,24740696998615), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24845805508677,24950228310079)⟩,⟨powerIntervalFromScaled (392679395293844659/500000000000000000:ℚ) (7026068816403,7029658285938), powerIntervalFromScaled (33252452205852661/40000000000000000:ℚ) (7634637601829,7637619849191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28225844870883,28361138738605), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28466369807033,28603935050226)⟩,⟨powerIntervalFromScaled (572066426075394659/500000000000000000:ℚ) (12170278547969,12173743066045), powerIntervalFromScaled (47867279166440661/40000000000000000:ℚ) (12994178260033,12999111213047)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25420118302067,25529643195242), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25615221087789,25726493036392)⟩,⟨powerIntervalFromScaled (21262168732055889/25000000000000000:ℚ) (7893257757404,7895960382610), powerIntervalFromScaled (7168108105822059/8000000000000000:ℚ) (8518040529730,8520017842470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24845805508677,24950228310079), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25054447167038,25160716439340)⟩,⟨powerIntervalFromScaled (19826386748580889/25000000000000000:ℚ) (7126883798125,7130377772137), powerIntervalFromScaled (6715486828180459/8000000000000000:ℚ) (7743881872850,7746747524907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28466369807033,28603935050226), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28707995519415,28847852052222)⟩,⟨powerIntervalFromScaled (28877797494470889/25000000000000000:ℚ) (12341009595165,12344771930914), powerIntervalFromScaled (9665195318486059/8000000000000000:ℚ) (13176214912309,13181482712558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25615221087789,25726493036392), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25811128405966,25924161566534)⟩,⟨powerIntervalFromScaled (428379034606941761/500000000000000000:ℚ) (7978427140111,7981034978476), powerIntervalFromScaled (225672316240067881/250000000000000000:ℚ) (8610909102457,8612772827079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25054447167038,25160716439340), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25264029846616,25372162050332)⟩,⟨powerIntervalFromScaled (400340338569391761/500000000000000000:ℚ) (7227208233206,7230605129597), powerIntervalFromScaled (211872328335017881/250000000000000000:ℚ) (7852652232546,7855399581765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28707995519415,28847852052222), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28950722737163,29092890530598)⟩,⟨powerIntervalFromScaled (583017756188241761/500000000000000000:ℚ) (12511618975853,12515682342353), powerIntervalFromScaled (304890540341667881/250000000000000000:ℚ) (13358172076889,13363778227151)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25811128405966,25924161566534), powerIntervalFromScaled (106451414491/68526592000:ℚ) (26007840736951,26122649303235)⟩,⟨powerIntervalFromScaled (17258880570479829/20000000000000000:ℚ) (8062719195300,8065231929230), powerIntervalFromScaled (909279775637012161/1000000000000000000:ℚ) (8702902857816,8704652637064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25264029846616,25372162050332), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25474554161727,25584565804898)⟩,⟨powerIntervalFromScaled (16164683451779829/20000000000000000:ℚ) (7327024225605,7330322538260), powerIntervalFromScaled (855471425803312161/1000000000000000000:ℚ) (7960930024390,7963557443393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28950722737163,29092890530598), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29194552187062,29339051268859)⟩,⟨powerIntervalFromScaled (23538069232873829/20000000000000000:ℚ) (12682088133475,12686455656609), powerIntervalFromScaled (1230919972199412161/1000000000000000000:ℚ) (13540030520482,13545978432826)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (26007840736951,26122649303235), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575)⟩,⟨powerIntervalFromScaled (54315273542653703/62500000000000000:ℚ) (8146117839232,8148535223104), powerIntervalFromScaled (36631390989567527/40000000000000000:ℚ) (8794004824945,8795640378317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25474554161727,25584565804898), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25686020724735,25797928362802)⟩,⟨powerIntervalFromScaled (50982232447503703/62500000000000000:ℚ) (7426314133055,7429512431243), powerIntervalFromScaled (34535277390475527/40000000000000000:ℚ) (8068696843324,8071202784311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29194552187062,29339051268859), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025)⟩,⟨powerIntervalFromScaled (74232220105847453/62500000000000000:ℚ) (12852398712144,12857073430981), powerIntervalFromScaled (49688904131367527/40000000000000000:ℚ) (13721771209303,13728064205447)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575), powerIntervalFromScaled (107195010533/68526592000:ℚ) (26403682351787,26522084459162)⟩,⟨powerIntervalFromScaled (875058865616995197/1000000000000000000:ℚ) (8228607237199,8230929096497), powerIntervalFromScaled (922203994399058421/1000000000000000000:ℚ) (8884198281052,8885719403958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25686020724735,25797928362802), powerIntervalFromScaled (637468859057/411159552000:ℚ) (25898430146070,26012250381751)⟩,⟨powerIntervalFromScaled (823125082120395197/1000000000000000000:ℚ) (7525060562355,7528157490126), powerIntervalFromScaled (871220586657958421/1000000000000000000:ℚ) (8175934531200,8178317525367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29685520678810,29834742646651)⟩,⟨powerIntervalFromScaled (1198471469003395197/1000000000000000000:ℚ) (13022532552861,13027517420040), powerIntervalFromScaled (1253469813147958421/1000000000000000000:ℚ) (13903375305394,13910016617058)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (26403682351787,26522084459162), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26602812589402,26723032906134)⟩,⟨powerIntervalFromScaled (176197449932899519/200000000000000000:ℚ) (8310171800553,8312398030998), powerIntervalFromScaled (464268584673114069/500000000000000000:ℚ) (8973466748490,8974873311393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (25898430146070,26012250381751), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26111783034234,26227532517401)⟩,⟨powerIntervalFromScaled (166092405818559519/200000000000000000:ℚ) (7623246364864,7626240640438), powerIntervalFromScaled (439493565236464069/500000000000000000:ℚ) (8282625172389,8284883829337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29685520678810,29834742646651), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29932661162633,30084274840841)⟩,⟨powerIntervalFromScaled (241834216473359519/200000000000000000:ℚ) (13192471689870,13197769571988), powerIntervalFromScaled (632330681408464069/500000000000000000:ℚ) (14084824163035,14091816932306)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26602812589402,26723032906134), powerIntervalFromScaled (4317544263/2741063680:ℚ) (26802749747370,26924802615174)⟩,⟨powerIntervalFromScaled (6928353793159211/7812500000000000:ℚ) (8390796183859,8392926750533), powerIntervalFromScaled (233696009214403379/250000000000000000:ℚ) (9061793991967,9063085939528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26111783034234,26227532517401), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26326079995825,26443775423375)⟩,⟨powerIntervalFromScaled (6544736953184211/7812500000000000:ℚ) (7720854632176,7723745047333), powerIntervalFromScaled (221670329419428379/250000000000000000:ℚ) (8388751089595,8390884096734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29932661162633,30084274840841), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30180906762589,30334932404267)⟩,⟨powerIntervalFromScaled (38119191963983719/31250000000000000:ℚ) (13362198347139,13367812025140), powerIntervalFromScaled (318949253941728379/250000000000000000:ℚ) (14266099325322,14273446605018)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (4317544263/2741063680:ℚ) (26802749747370,26924802615174), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27003494299156,27127394096515)⟩,⟨powerIntervalFromScaled (892584732212892673/1000000000000000000:ℚ) (8470465282175,8472500218636), powerIntervalFromScaled (940944336707759491/1000000000000000000:ℚ) (9149164015863,9150341366074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26326079995825,26443775423375), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26541321635538,26660979751278)⟩,⟨powerIntervalFromScaled (844917757058392673/1000000000000000000:ℚ) (7817868692004,7820654111458), powerIntervalFromScaled (894302902184059491/1000000000000000000:ℚ) (8494294839839,8496300961789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30180906762589,30334932404267), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30430258193963,30586716108186)⟩,⟨powerIntervalFromScaled (1230400433734792673/1000000000000000000:ℚ) (13531694934984,13537627104554), powerIntervalFromScaled (1286876537874859491/1000000000000000000:ℚ) (14447182520851,14454887274890)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27003494299156,27127394096515), powerIntervalFromScaled (108682202617/68526592000:ℚ) (27205046716871,27330807858952)⟩,⟨powerIntervalFromScaled (898253351018686591/1000000000000000000:ℚ) (8549164228430,8551103635832), powerIntervalFromScaled (947017811120872461/1000000000000000000:ℚ) (9235561061656,9236623904972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26541321635538,26660979751278), powerIntervalFromScaled (43141843387/27410636800:ℚ) (26757508556188,26879146150708)⟩,⟨powerIntervalFromScaled (852036084656886591/1000000000000000000:ℚ) (7914272104191,7916951464969), powerIntervalFromScaled (901851640296472461/1000000000000000000:ℚ) (8599239210599,8601117288583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30430258193963,30586716108186), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30680716169792,30839626721456)⟩,⟨powerIntervalFromScaled (1240929740499386591/1000000000000000000:ℚ) (13700944046783,13707197318748), powerIntervalFromScaled (1297899697371272461/1000000000000000000:ℚ) (14628055660514,14636120764291)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (108682202617/68526592000:ℚ) (27205046716871,27330807858952), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27407407471286,27535044409848)⟩,⟨powerIntervalFromScaled (180766981091909831/200000000000000000:ℚ) (8626878390927,8628722437117), powerIntervalFromScaled (38120168188966803/40000000000000000:ℚ) (9320969605463,9321918103920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (26757508556188,26879146150708), powerIntervalFromScaled (324771174371/205579776000:ℚ) (26974641358718,27098275269273)⟩,⟨powerIntervalFromScaled (171816217878249831/200000000000000000:ℚ) (8010048656931,8012620967740), powerIntervalFromScaled (36373091626666803/40000000000000000:ℚ) (8703567216118,8705316167349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30680716169792,30839626721456), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30932281400872,31093665010553)⟩,⟨powerIntervalFromScaled (250280370150329831/200000000000000000:ℚ) (13869928455842,13876505356568), powerIntervalFromScaled (52354650591786803/40000000000000000:ℚ) (14808700834419,14817129075178)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27407407471286,27535044409848), powerIntervalFromScaled (109425798659/68526592000:ℚ) (27610577031833,27740104255149)⟩,⟨powerIntervalFromScaled (454664580620704003/500000000000000000:ℚ) (8703593370946,8705342289577), powerIntervalFromScaled (958903264503145943/1000000000000000000:ℚ) (9405374355681,9406208742016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (26974641358718,27098275269273), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27192720642211,27318367752599)⟩,⟨powerIntervalFromScaled (433026274992304003/500000000000000000:ℚ) (8105182363119,8107646703713), powerIntervalFromScaled (916729614248145943/1000000000000000000:ℚ) (8807262093852,8808880910913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30932281400872,31093665010553), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31184954595783,31348831739585)⟩,⟨powerIntervalFromScaled (630908277100004003/500000000000000000:ℚ) (14038631112337,14045534084133), powerIntervalFromScaled (1319776012946745943/1000000000000000000:ℚ) (14989100308901,14997894386119)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (109425798659/68526592000:ℚ) (27610577031833,27740104255149), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27814555866622,27945987899383)⟩,⟨powerIntervalFromScaled (182947177243295993/200000000000000000:ℚ) (8779295000441,8780949090061), powerIntervalFromScaled (192942947951294961/200000000000000000:ℚ) (9488760250704,9489480827469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27192720642211,27318367752599), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27411747003908,27539424244350)⟩,⟨powerIntervalFromScaled (174590049450855993/200000000000000000:ℚ) (8199657456852,8202012977390), powerIntervalFromScaled (184811674850634961/200000000000000000:ℚ) (8910307301066,8911795051293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31184954595783,31348831739585), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31438736460894,31605127670313)⟩,⟨powerIntervalFromScaled (254434728522295993/200000000000000000:ℚ) (14207035140386,14214266541910), powerIntervalFromScaled (266125743369894961/200000000000000000:ℚ) (15169236523650,15178399049418)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27814555866622,27945987899383), powerIntervalFromScaled (110169394701/68526592000:ℚ) (28019344442441,28152695845678)⟩,⟨powerIntervalFromScaled (920054850345050807/1000000000000000000:ℚ) (8853969339852,8855528963000), powerIntervalFromScaled (194087676410901847/200000000000000000:ℚ) (9571112456776,9571719595441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27411747003908,27539424244350), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27631721039212,27761445386236)⟩,⟨powerIntervalFromScaled (879773964073650807/1000000000000000000:ℚ) (8293458390086,8295704310489), powerIntervalFromScaled (186262667222061847/200000000000000000:ℚ) (9012686511568,9014042336417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31438736460894,31605127670313), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31693627700389,31862553562163)⟩,⟨powerIntervalFromScaled (1282472909772250807/1000000000000000000:ℚ) (14375123835198,14382685941866), powerIntervalFromScaled (268284830740601847/200000000000000000:ℚ) (15349092088928,15358625588338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (110169394701/68526592000:ℚ) (28019344442441,28152695845678), powerIntervalFromScaled (55270596361/34263296000:ℚ) (28224943224770,28360228595766)⟩,⟨powerIntervalFromScaled (925285825655780573/1000000000000000000:ℚ) (8927602675984,8929068258278), powerIntervalFromScaled (976073945196601883/1000000000000000000:ℚ) (9652416365890,9652910505945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27631721039212,27761445386236), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27852643341709,27984431818031)⟩,⟨powerIntervalFromScaled (886523485332880573/1000000000000000000:ℚ) (8386569829402,8388705438702), powerIntervalFromScaled (938494267423101883/1000000000000000000:ℚ) (9114383612564,9115606726980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31693627700389,31862553562163), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31949629016273,32121110172243)⟩,⟨powerIntervalFromScaled (1292714151450580573/1000000000000000000:ℚ) (14542880660346,14550775664745), powerIntervalFromScaled (1352162102844301883/1000000000000000000:ℚ) (15528649782869,15538556694408)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (28224943224770,28360228595766), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28638573264374,28777770507323)⟩,⟨powerIntervalFromScaled (914841962759688219/1000000000000000000:ℚ) (8780782286187,8782434503256), powerIntervalFromScaled (1002539570904734173/1000000000000000000:ℚ) (10037066684672,10037120499411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27852643341709,27984431818031), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28297335113590,28433303100815)⟩,⟨powerIntervalFromScaled (877611974453588219/1000000000000000000:ℚ) (8263702591616,8265983446576), powerIntervalFromScaled (968092830253934173/1000000000000000000:ℚ) (9537337331067,9537991118482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31949629016273,32121110172243), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32464964674442,32641618564026)⟩,⟨powerIntervalFromScaled (1287310541909988219/1000000000000000000:ℚ) (14454290469153,14462009322407), powerIntervalFromScaled (1388924376575034173/1000000000000000000:ℚ) (16148325665084,16159544212116)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28638573264374,28777770507323), powerIntervalFromScaled (56014192403/34263296000:ℚ) (29055449683373,29198617620331)⟩,⟨powerIntervalFromScaled (36980885258905123/40000000000000000:ℚ) (8916840617611,8918319999613), powerIntervalFromScaled (1013533425782680667/1000000000000000000:ℚ) (10198025477092,10198315272486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28297335113590,28433303100815), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28745827032273,28886043172593)⟩,⟨powerIntervalFromScaled (35615932655769123/40000000000000000:ℚ) (8440172106371,8442243533187), powerIntervalFromScaled (982275981008880667/1000000000000000000:ℚ) (9742143082221,9742511369015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32464964674442,32641618564026), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32984749008493,33166658856756)⟩,⟨powerIntervalFromScaled (52286450899177123/40000000000000000:ℚ) (14780569849851,14788941329733), powerIntervalFromScaled (1410337549425180667/1000000000000000000:ℚ) (16512768390829,16524774549931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (56014192403/34263296000:ℚ) (29055449683373,29198617620331), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29475576159252,29622773899283)⟩,⟨powerIntervalFromScaled (933845722265533433/1000000000000000000:ℚ) (9048509332680,9049818598495), powerIntervalFromScaled (512085655416414189/500000000000000000:ℚ) (10354536954439,10355059746517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28745827032273,28886043172593), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29198123782117,29342657083047)⟩,⟨powerIntervalFromScaled (902883457155533433/1000000000000000000:ℚ) (8613615325281,8615475718123), powerIntervalFromScaled (498079814604614189/500000000000000000:ℚ) (9943948407940,9944029290118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32984749008493,33166658856756), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33508987557637,33696237025419)⟩,⟨powerIntervalFromScaled (1326775654777533433/1000000000000000000:ℚ) (15105204860560,15114236058939), powerIntervalFromScaled (715758811723214189/500000000000000000:ℚ) (16875749675023,16888551900361)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29475576159252,29622773899283), powerIntervalFromScaled (11351557689/6852659200:ℚ) (29898956349294,30050243287153)⟩,⟨powerIntervalFromScaled (471405506465059271/500000000000000000:ℚ) (9175690787960,9176833105653), powerIntervalFromScaled (32326604619310359/31250000000000000:ℚ) (10506493791977,10507246085899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29198123782117,29342657083047), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29654230019494,29803149852051)⟩,⟨powerIntervalFromScaled (457532887608309271/500000000000000000:ℚ) (8783920592966,8785568857588), powerIntervalFromScaled (31554437634616609/31250000000000000:ℚ) (10142425107269,10142632967519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33508987557637,33696237025419), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34037685827657,34230359009379)⟩,⟨powerIntervalFromScaled (673076076384309271/500000000000000000:ℚ) (15428071755500,15437769129089), powerIntervalFromScaled (45389466251266609/31250000000000000:ℚ) (17237138478500,17250744543312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (11351557689/6852659200:ℚ) (29898956349294,30050243287153), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30325593890817,30481029705653)⟩,⟨powerIntervalFromScaled (118927038748877359/125000000000000000:ℚ) (9298290772796,9299269744358), powerIntervalFromScaled (522185845005133289/500000000000000000:ℚ) (10653792036088,10654769841046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29654230019494,29803149852051), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30114150373149,30267526470058)⟩,⟨powerIntervalFromScaled (115867959626377359/125000000000000000:ℚ) (8950979379034,8952414921859), powerIntervalFromScaled (511510683225383289/500000000000000000:ℚ) (10337582115829,10338079500695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34037685827657,34230359009379), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34570849291348,34769030712838)⟩,⟨powerIntervalFromScaled (170661157228414859/125000000000000000:ℚ) (15749049201832,15759418579084), powerIntervalFromScaled (736585895364383289/500000000000000000:ℚ) (17596806163314,17611223166437)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30325593890817,30481029705653), powerIntervalFromScaled (57501384487/34263296000:ℚ) (30755492401421,30915137055484)⟩,⟨powerIntervalFromScaled (959659947748739121/1000000000000000000:ℚ) (9416218464870,9417038110811), powerIntervalFromScaled (16467664392685857/15625000000000000:ℚ) (10796331058999,10797529903289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30114150373149,30267526470058), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30577889444563,30735791898475)⟩,⟨powerIntervalFromScaled (938515595981939121/1000000000000000000:ℚ) (9114686205645,9115908922734), powerIntervalFromScaled (32374875169718589/31250000000000000:ℚ) (10529386610519,10530173757290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34570849291348,34769030712838), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35108483388948,35312258005301)⟩,⟨powerIntervalFromScaled (1384185487801839121/1000000000000000000:ℚ) (16068018214034,16079064802104), powerIntervalFromScaled (46676331753549839/31250000000000000:ℚ) (17954626428731,17969860801220)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (57501384487/34263296000:ℚ) (30755492401421,30915137055484), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31188655479211,31352569216588)⟩,⟨powerIntervalFromScaled (193508057474350717/200000000000000000:ℚ) (9529386390021,9530051133823), powerIntervalFromScaled (33222689198351137/31250000000000000:ℚ) (10934013517506,10935428463744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30577889444563,30735791898475), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31045451808306,31207951070043)⟩,⟨powerIntervalFromScaled (189955998337190717/200000000000000000:ℚ) (9274938580599,9275948846513), powerIntervalFromScaled (8192689372599503/7812500000000000:ℚ) (10717727820085,10718804431960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35108483388948,35312258005301), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35650593528564,35860046722022)⟩,⟨powerIntervalFromScaled (280567877224890717/200000000000000000:ℚ) (16384862092301,16396590484061), powerIntervalFromScaled (47308556402832387/31250000000000000:ℚ) (18310475251043,18326532762848)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31188655479211,31352569216588), powerIntervalFromScaled (1172335571/685265920:ℚ) (32064789632721,32237423390027)⟩,⟨powerIntervalFromScaled (938561523690429311/1000000000000000000:ℚ) (9115337803176,9116559664620), powerIntervalFromScaled (1116365865468864937/1000000000000000000:ℚ) (11741840005519,11744572589657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31045451808306,31207951070043), powerIntervalFromScaled (10333319167/6046464000:ℚ) (31992064578545,32163970232424)⟩,⟨powerIntervalFromScaled (924241156599929311/1000000000000000000:ℚ) (8912882120896,8914366573980), powerIntervalFromScaled (1109020549708564937/1000000000000000000:ℚ) (11629313706097,11631857782720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35650593528564,35860046722022), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36748263408105,36969331600632)⟩,⟨powerIntervalFromScaled (1384755328625729311/1000000000000000000:ℚ) (16077668345086,16088735565819), powerIntervalFromScaled (1589556686529364937/1000000000000000000:ℚ) (19660948696273,19680219894725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/685265920:ℚ) (32064789632721,32237423390027), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (475549481635937231/500000000000000000:ℚ) (9293760413037,9294745462382), powerIntervalFromScaled (1133592399917457823/1000000000000000000:ℚ) (12007073431084,12010256509272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (31992064578545,32163970232424), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (471913228927137231/500000000000000000:ℚ) (9190131139543,9191254340013), powerIntervalFromScaled (1133592399917457823/1000000000000000000:ℚ) (12007073431084,12010256509272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36748263408105,36969331600632), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (709723170405137231/500000000000000000:ℚ) (16668569416531,16680915863196), powerIntervalFromScaled (1629723250196957823/1000000000000000000:ℚ) (20389839058233,20410901393517)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T16Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T16Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T16Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T16Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T16Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T16Pack4Fast.wy smallRowParametersB7T16Pack4Fast.wz smallRowParametersB7T16Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6240889273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5457209273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-52329/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6964262273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4608430273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-39759/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7273096273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2828280273129/8000000000000:ℚ)):ℝ)*|v|^p+(((2197/15625:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T14Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T15Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB7T16Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
