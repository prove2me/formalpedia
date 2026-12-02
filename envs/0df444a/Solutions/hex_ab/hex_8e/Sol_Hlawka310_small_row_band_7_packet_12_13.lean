-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_12_13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:30:35.781638+00:00
-- url     : https://prove2.me/submissions/7aa54457-5caf-44a8-8bff-175f3be74d97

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

def smallRowParametersB7T12Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(6506587273129/8000000000000:ℚ),(3856411273129/8000000000000:ℚ),(23363/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (2444473/151161600:ℚ) (1244690590,1297101524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (566198641870158421/1000000000000000000:ℚ) (4356418276374,4361659611455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (747574441/6424368000:ℚ) (91938284388,93937317679)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (12240313/401523000:ℚ) (4957913767,5134026998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (566198641870158421/1000000000000000000:ℚ) (4356418276374,4361659611455)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2444473/151161600:ℚ) (1244690590,1297101524), powerIntervalFromScaled (559686231/2141456000:ℚ) (536504438018,543752121207)⟩,⟨powerIntervalFromScaled (29329068179166203/62500000000000000:ℚ) (3311296617373,3316596769419), powerIntervalFromScaled (35148467818777299/40000000000000000:ℚ) (8278834006470,8281097115830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (91938284388,93937317679), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (26431839729703703/62500000000000000:ℚ) (2844534085502,2849713610726), powerIntervalFromScaled (34785693443585299/40000000000000000:ℚ) (8154307177392,8156715131609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4957913767,5134026998), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (28469241144178703/62500000000000000:ℚ) (3170448480308,3175722929577), powerIntervalFromScaled (35133614926069299/40000000000000000:ℚ) (8273723886954,8275992993760)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (536504438018,543752121207), powerIntervalFromScaled (663312269/2055797760:ℚ) (849274450794,858935757377)⟩,⟨powerIntervalFromScaled (395605836740470029/500000000000000000:ℚ) (7102691573381,7106208652240), powerIntervalFromScaled (13875558172002743/15625000000000000:ℚ) (8407476472958,8409587107714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059)⟩,⟨powerIntervalFromScaled (368237801406370029/500000000000000000:ℚ) (6396479627990,6400616909864), powerIntervalFromScaled (26312973698158611/31250000000000000:ℚ) (7778665959111,7781494017371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1045017580248,1055900582966)⟩,⟨powerIntervalFromScaled (385757595461020029/500000000000000000:ℚ) (6845883373068,6849638291477), powerIntervalFromScaled (6831187133287309/7812500000000000:ℚ) (8219447538159,8221780063805)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (849274450794,858935757377), powerIntervalFromScaled (12105316877/34263296000:ℚ) (1035048052901,1045873219081)⟩,⟨powerIntervalFromScaled (835554817789836277/1000000000000000000:ℚ) (7691635626946,7694557320778), powerIntervalFromScaled (884506882865225311/1000000000000000000:ℚ) (8358715919622,8360884685428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059), powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192)⟩,⟨powerIntervalFromScaled (776854635078736277/1000000000000000000:ℚ) (6915205475290,6918897542922), powerIntervalFromScaled (830070209555225311/1000000000000000000:ℚ) (7617992745889,7620992560566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1045017580248,1055900582966), powerIntervalFromScaled (497627963/1284873600:ℚ) (1264552102476,1276604245171)⟩,⟨powerIntervalFromScaled (812481715180836277/1000000000000000000:ℚ) (7383342944417,7386584764433), powerIntervalFromScaled (864932569919825311/1000000000000000000:ℚ) (8089875051989,8092356874781)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (12105316877/34263296000:ℚ) (1035048052901,1045873219081), powerIntervalFromScaled (75782238443/205579776000:ℚ) (1135428389379,1146816356312)⟩,⟨powerIntervalFromScaled (213330176656881503/250000000000000000:ℚ) (7931709381317,7934369376508), powerIntervalFromScaled (878898245332529533/1000000000000000000:ℚ) (8281401672137,8283661766259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1739020763856,1753031048184)⟩,⟨powerIntervalFromScaled (198174809360081503/250000000000000000:ℚ) (7122207693410,7125706142615), powerIntervalFromScaled (820473538564529533/1000000000000000000:ℚ) (7489675513367,7492808983111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1264552102476,1276604245171), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1382854117411,1395461181567)⟩,⟨powerIntervalFromScaled (207114056025506503/250000000000000000:ℚ) (7596364057269,7599386620741), powerIntervalFromScaled (855947840375029533/1000000000000000000:ℚ) (7967407392553,7970027569349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (75782238443/205579776000:ℚ) (1135428389379,1146816356312), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1240856131800,1252791137073)⟩,⟨powerIntervalFromScaled (855751790008655743/1000000000000000000:ℚ) (7964741675877,7967364834076), powerIntervalFromScaled (440615484148214671/500000000000000000:ℚ) (8313530385367,8315752653220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1739020763856,1753031048184), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479)⟩,⟨powerIntervalFromScaled (793250982368055743/1000000000000000000:ℚ) (7129450613732,7132942129326), powerIntervalFromScaled (410435865424364671/500000000000000000:ℚ) (7494986061510,7498114062460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1382854117411,1395461181567), powerIntervalFromScaled (674132563/1606092000:ℚ) (1506902845992,1520041706756)⟩,⟨powerIntervalFromScaled (829026733040355743/1000000000000000000:ℚ) (7604007114003,7607021648757), powerIntervalFromScaled (428244197746614671/500000000000000000:ℚ) (7974758832600,7977370780687)⟩⟩])))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1240856131800,1252791137073), powerIntervalFromScaled (5472194187/13705318400:ℚ) (1351368429220,1363832529981)⟩,⟨powerIntervalFromScaled (26783764341847509/31250000000000000:ℚ) (7982813229221,7985416150511), powerIntervalFromScaled (441232681660379009/500000000000000000:ℚ) (8330547641747,8332749801838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1992405576831,2007204454926)⟩,⟨powerIntervalFromScaled (1548326692274649/1953125000000000:ℚ) (7122785590016,7126283486395), powerIntervalFromScaled (410106384401929009/500000000000000000:ℚ) (7486198363792,7489335411350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1506902845992,1520041706756), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1636739204606,1650384301001)⟩,⟨powerIntervalFromScaled (25888290057410009/31250000000000000:ℚ) (7595949595863,7598972594392), powerIntervalFromScaled (427930345950779009/500000000000000000:ℚ) (7966222391196,7968843893486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (5472194187/13705318400:ℚ) (1351368429220,1363832529981), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1467001233564,1479974363269)⟩,⟨powerIntervalFromScaled (53581715725163279/62500000000000000:ℚ) (7985901904302,7988501360909), powerIntervalFromScaled (220650561639442929/250000000000000000:ℚ) (8332435377496,8334635303923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1992405576831,2007204454926), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438)⟩,⟨powerIntervalFromScaled (49448611442857029/62500000000000000:ℚ) (7102247144631,7105764646830), powerIntervalFromScaled (204624632949167929/250000000000000000:ℚ) (7463353113027,7466513609103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1636739204606,1650384301001), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1772402832512,1786526229055)⟩,⟨powerIntervalFromScaled (51665766564000779/62500000000000000:ℚ) (7572212542328,7575260402862), powerIntervalFromScaled (213516292254792929/250000000000000000:ℚ) (7941820147802,7944468888736)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1467001233564,1479974363269), powerIntervalFromScaled (88383587167/205579776000:ℚ) (1587789382043,1601249403706)⟩,⟨powerIntervalFromScaled (428216878739470643/500000000000000000:ℚ) (7974015669518,7976628449897), powerIntervalFromScaled (440821359249607543/500000000000000000:ℚ) (8319205515670,8321421083322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2264541891490,2280022667830)⟩,⟨powerIntervalFromScaled (394278215533270643/500000000000000000:ℚ) (7067898097042,7071448196534), powerIntervalFromScaled (407865565404157543/500000000000000000:ℚ) (7426519100549,7429717190280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1772402832512,1786526229055), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1913932177100,1928503621738)⟩,⟨powerIntervalFromScaled (411854167837870643/500000000000000000:ℚ) (7532851181589,7535940031677), powerIntervalFromScaled (425551279302207543/500000000000000000:ℚ) (7901608151284,7904301541660)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (88383587167/205579776000:ℚ) (1587789382043,1601249403706), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1713766671093,1727689427389)⟩,⟨powerIntervalFromScaled (85446062204321571/100000000000000000:ℚ) (7947192565783,7949835319127), powerIntervalFromScaled (879588169634979289/1000000000000000000:ℚ) (8290899947536,8293148877729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2264541891490,2280022667830), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798)⟩,⟨powerIntervalFromScaled (78488132310231571/100000000000000000:ℚ) (7019829647074,7023424958161), powerIntervalFromScaled (811912918690279289/1000000000000000000:ℚ) (7375793311903,7379042741014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1913932177100,1928503621738), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2061364570642,2076351549354)⟩,⟨powerIntervalFromScaled (81959440984671571/100000000000000000:ℚ) (7477955093677,7481100613819), powerIntervalFromScaled (846973890129279289/1000000000000000000:ℚ) (7845676581221,7848431583105)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1713766671093,1727689427389), powerIntervalFromScaled (94684261529/205579776000:ℚ) (1844965922990,1859325283474)⟩,⟨powerIntervalFromScaled (851389553717078597/1000000000000000000:ℚ) (7905500765479,7908189846593), powerIntervalFromScaled (876440288865581651/1000000000000000000:ℚ) (8247590604602,8249890311118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2555629080978,2571672858344)⟩,⟨powerIntervalFromScaled (780154796230078597/1000000000000000000:ℚ) (6958161548215,6961814164979), powerIntervalFromScaled (807046502624081651/1000000000000000000:ℚ) (7311301109874,7314615082664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2061364570642,2076351549354), powerIntervalFromScaled (6435012689/12848736000:ℚ) (2214736299651,2230104087994)⟩,⟨powerIntervalFromScaled (814311673265078597/1000000000000000000:ℚ) (7407648488635,7410865735930), powerIntervalFromScaled (841680498910681651/1000000000000000000:ℚ) (7774150020483,7776982972182)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (94684261529/205579776000:ℚ) (1844965922990,1859325283474), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1981419046070,1996186951796)⟩,⟨powerIntervalFromScaled (847222333268498763/1000000000000000000:ℚ) (7849038724878,7851790039428), powerIntervalFromScaled (872201074929264339/1000000000000000000:ℚ) (8189379623511,8191747059051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2555629080978,2571672858344), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913)⟩,⟨powerIntervalFromScaled (774379424256798763/1000000000000000000:ℚ) (6883042374216,6886763728022), powerIntervalFromScaled (801134759130464339/1000000000000000000:ℚ) (7233196508647,7236587546611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435012689/12848736000:ℚ) (2214736299651,2230104087994), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2374082667768,2389794379646)⟩,⟨powerIntervalFromScaled (807861590483498763/1000000000000000000:ℚ) (7322090604379,7325393836149), powerIntervalFromScaled (835224037263164339/1000000000000000000:ℚ) (7687187843872,7690114284959)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1981419046070,1996186951796), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2270210292394,2285703606664)⟩,⟨powerIntervalFromScaled (827221024789224383/1000000000000000000:ℚ) (7579824514040,7582864413553), powerIntervalFromScaled (437316044420435033/500000000000000000:ℚ) (8222745308123,8225073995258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815)⟩,⟨powerIntervalFromScaled (751306744074124383/1000000000000000000:ℚ) (6585522391385,6589504215718), powerIntervalFromScaled (400970044843985033/500000000000000000:ℚ) (7243820775189,7247201401627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2374082667768,2389794379646), powerIntervalFromScaled (882523/1606092:ℚ) (2710835959803,2727116442621)⟩,⟨powerIntervalFromScaled (783079741193524383/1000000000000000000:ℚ) (6996303745717,6999921011251), powerIntervalFromScaled (417682863335535033/500000000000000000:ℚ) (7689092946595,7692017354763)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2270210292394,2285703606664), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2912153596473,2928680597533)⟩,⟨powerIntervalFromScaled (194784833702648149/250000000000000000:ℚ) (6944935004211,6948599809197), powerIntervalFromScaled (871337590358292897/1000000000000000000:ℚ) (8177538595746,8179919735371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3726346679999,3743258742041)⟩,⟨powerIntervalFromScaled (174420380089948149/250000000000000000:ℚ) (5910304491544,5914803868756), powerIntervalFromScaled (795537955092592897/1000000000000000000:ℚ) (7159497136161,7162959774893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2710835959803,2727116442621), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3457494892801,3474380028875)⟩,⟨powerIntervalFromScaled (181142347919098149/250000000000000000:ℚ) (6245981792944,6250237070750), powerIntervalFromScaled (827275023617392897/1000000000000000000:ℚ) (7580547330415,7583586473392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2912153596473,2928680597533), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3641375992950,3658289479498)⟩,⟨powerIntervalFromScaled (732034538608858733/1000000000000000000:ℚ) (6340211206023,6344393210258), powerIntervalFromScaled (824356009470815971/1000000000000000000:ℚ) (7541505252412,7544585115894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3726346679999,3743258742041), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553)⟩,⟨powerIntervalFromScaled (645865725103358733/1000000000000000000:ℚ) (5280197677039,5285079462457), powerIntervalFromScaled (742936701118215971/1000000000000000000:ℚ) (6478621418605,6482692130590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3457494892801,3474380028875), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4303316824062,4319993791810)⟩,⟨powerIntervalFromScaled (665864107377658733/1000000000000000000:ℚ) (5520729690411,5525477668736), powerIntervalFromScaled (769821879838015971/1000000000000000000:ℚ) (6823945146152,6827719743900)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3641375992950,3658289479498), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280)⟩,⟨powerIntervalFromScaled (576978279994270289/1000000000000000000:ℚ) (4478109428146,4483318431845), powerIntervalFromScaled (381776200352612769/500000000000000000:ℚ) (6742912626581,6746759026794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (338671616031012769/500000000000000000:ℚ) (5660313673615,5664977008246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4303316824062,4319993791810), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (348679158797012769/500000000000000000:ℚ) (5906305220214,5910807342478)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (420735201644829971/500000000000000000:ℚ) (7771315385120,7774151406472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (374159615570329971/500000000000000000:ℚ) (6547302989489,6551316883364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (374159615570329971/500000000000000000:ℚ) (6547302989489,6551316883364)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19634905138606,19696051474321)⟩,⟨powerIntervalFromScaled (66380455169718643/1000000000000000000:ℚ) (190196105736,191289752772), powerIntervalFromScaled (23722452478421299/40000000000000000:ℚ) (4661623505013,4666774744883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569)⟩,⟨powerIntervalFromScaled (147518178328718643/1000000000000000000:ℚ) (610695967895,613171593906), powerIntervalFromScaled (26449617807413299/40000000000000000:ℚ) (5464818309408,5469598767852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22655953002131,22741500694218)⟩,⟨powerIntervalFromScaled (316303180143318643/1000000000000000000:ℚ) (1860957841229,1865491454943), powerIntervalFromScaled (35904249358009299/40000000000000000:ℚ) (8540168525786,8542118905844)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19634905138606,19696051474321), powerIntervalFromScaled (73288875983/51394944000:ℚ) (21599083857544,21675868479929)⟩,⟨powerIntervalFromScaled (33568365626569933/100000000000000000:ℚ) (2029854224317,2034543521619), powerIntervalFromScaled (635126987524655381/1000000000000000000:ℚ) (5152439511780,5157385968910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667)⟩,⟨powerIntervalFromScaled (40333403994599933/100000000000000000:ℚ) (2654260972423,2659360446670), powerIntervalFromScaled (694854625398455381/1000000000000000000:ℚ) (5875353790479,5879877024800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22655953002131,22741500694218), powerIntervalFromScaled (978180511/642436800:ℚ) (24901026614896,25005937331192)⟩,⟨powerIntervalFromScaled (63778844261819933/100000000000000000:ℚ) (5184010619218,5188941516802), powerIntervalFromScaled (968133872650955381/1000000000000000000:ℚ) (9537928003399,9538580976486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (73288875983/51394944000:ℚ) (21599083857544,21675868479929), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23664585903836,23758710596347)⟩,⟨powerIntervalFromScaled (26760543046359953/62500000000000000:ℚ) (2896357647135,2901555729088), powerIntervalFromScaled (187483650206503077/250000000000000000:ℚ) (6567959780952,6571956381844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974)⟩,⟨powerIntervalFromScaled (30463001742172453/62500000000000000:ℚ) (3499970783048,3505291838206), powerIntervalFromScaled (200015882722178077/250000000000000000:ℚ) (7219072031711,7222476876385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24901026614896,25005937331192), powerIntervalFromScaled (79676453/50190375:ℚ) (27260870952634,27387148864132)⟩,⟨powerIntervalFromScaled (47397685279809953/62500000000000000:ℚ) (6676071013708,6679975582971), powerIntervalFromScaled (278194606901128077/250000000000000000:ℚ) (11686839810803,11689480060419)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23664585903836,23758710596347), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25832139003135,25945361460971)⟩,⟨powerIntervalFromScaled (104027354683355993/200000000000000000:ℚ) (3848541357852,3853862859900), powerIntervalFromScaled (864531694579958421/1000000000000000000:ℚ) (8084398312961,8086886380470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627)⟩,⟨powerIntervalFromScaled (113967136301715993/200000000000000000:ℚ) (4397358470084,4402589470204), powerIntervalFromScaled (903901175845558421/1000000000000000000:ℚ) (8627802431269,8629645337486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27260870952634,27387148864132), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29736303205442,29886015844036)⟩,⟨powerIntervalFromScaled (175953055659315993/200000000000000000:ℚ) (8293338778903,8295584840044), powerIntervalFromScaled (1258597132886458421/1000000000000000000:ℚ) (13986412822123,13993214549401)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25832139003135,25945361460971), powerIntervalFromScaled (9548790463/6046464000:ℚ) (26954405365027,27077852881645)⟩,⟨powerIntervalFromScaled (675561540596188219/1000000000000000000:ℚ) (5638576638489,5643253484842), powerIntervalFromScaled (172590817130241847/200000000000000000:ℚ) (8062856464639,8065369042650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383)⟩,⟨powerIntervalFromScaled (714578061207588219/1000000000000000000:ℚ) (6120564313848,6124913923208), powerIntervalFromScaled (179300900125001847/200000000000000000:ℚ) (8524859987446,8526829008856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29736303205442,29886015844036), powerIntervalFromScaled (2164751459/1284873600:ℚ) (31017612658848,31179837299459)⟩,⟨powerIntervalFromScaled (1065977960826888219/1000000000000000000:ℚ) (10976825737374,10978308394670), powerIntervalFromScaled (254630505486521847/200000000000000000:ℚ) (14222984230407,14230246887412)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548790463/6046464000:ℚ) (26954405365027,27077852881645), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28102446386368,28236578647073)⟩,⟨powerIntervalFromScaled (723741290430933433/1000000000000000000:ℚ) (6235556475417,6239819734308), powerIntervalFromScaled (917329528456880667/1000000000000000000:ℚ) (8815682902690,8817291074129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297)⟩,⟨powerIntervalFromScaled (756984609375033433/1000000000000000000:ℚ) (6658352695231,6662272522057), powerIntervalFromScaled (944765884579280667/1000000000000000000:ℚ) (9203496835345,9204602312081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (31017612658848,31179837299459), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32328113285534,32503389777370)⟩,⟨powerIntervalFromScaled (1130062019813033433/1000000000000000000:ℚ) (11952565231901,11955655028366), powerIntervalFromScaled (1344010641486580667/1000000000000000000:ℚ) (15392282723083,15401905765412)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28102446386368,28236578647073), powerIntervalFromScaled (56210037411/34263296000:ℚ) (29276346430365,29421629684796)⟩,⟨powerIntervalFromScaled (96470664212302359/125000000000000000:ℚ) (6849125800181,6852877801393), powerIntervalFromScaled (15181093555972367/15625000000000000:ℚ) (9587708953736,9588293106887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487)⟩,⟨powerIntervalFromScaled (99868184759864859/125000000000000000:ℚ) (7204339450341,7207758653580), powerIntervalFromScaled (31019242489104109/31250000000000000:ℚ) (9892312619492,9892467607916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32328113285534,32503389777370), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33667899879024,33856775513265)⟩,⟨powerIntervalFromScaled (149291500451877359/125000000000000000:ℚ) (12956972659479,12961837628671), powerIntervalFromScaled (44222017825910359/31250000000000000:ℚ) (16594248360862,16606432216664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (56210037411/34263296000:ℚ) (29276346430365,29421629684796), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30476188537406,30633095513653)⟩,⟨powerIntervalFromScaled (163925138053230717/200000000000000000:ℚ) (7478372020446,7481517112379), powerIntervalFromScaled (32053948967149839/31250000000000000:ℚ) (10377478672705,10378035907605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560)⟩,⟨powerIntervalFromScaled (168090264967190717/200000000000000000:ℚ) (7757570484486,7760421369118), powerIntervalFromScaled (16250680127179607/15625000000000000:ℚ) (10589447757894,10590326686888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33667899879024,33856775513265), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35037065757960,35240095170991)⟩,⟨powerIntervalFromScaled (251756207026410717/200000000000000000:ℚ) (13989394026961,13996201526801), powerIntervalFromScaled (46450822896331089/31250000000000000:ℚ) (17828230828933,17843175281862)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30476188537406,30633095513653), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31702054469944,31871064291320)⟩,⟨powerIntervalFromScaled (867314829509929311/1000000000000000000:ℚ) (8122445487488,8124890062056), powerIntervalFromScaled (1079729955598164937/1000000000000000000:ℚ) (11184004406934,11185818141722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423)⟩,⟨powerIntervalFromScaled (881493165804129311/1000000000000000000:ℚ) (8317144097854,8319362099915), powerIntervalFromScaled (1087039007208464937/1000000000000000000:ℚ) (11294612467222,11296605244443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35037065757960,35240095170991), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36435702815767,36653447895380)⟩,⟨powerIntervalFromScaled (1323402551565329311/1000000000000000000:ℚ) (15049219309999,15058136006286), powerIntervalFromScaled (1557968316004164937/1000000000000000000:ℚ) (19093619519613,19111523691293)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31702054469944,31871064291320), powerIntervalFromScaled (353011910371/205579776000:ℚ) (32324771582630,32500014474186)⟩,⟨powerIntervalFromScaled (59544499872829011/62500000000000000:ℚ) (9316794904469,9317749018384), powerIntervalFromScaled (1070031561394057823/1000000000000000000:ℚ) (11037767986897,11039347447202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016)⟩,⟨powerIntervalFromScaled (59996806389491511/62500000000000000:ℚ) (9420360542648,9421174553500), powerIntervalFromScaled (1073723794077057823/1000000000000000000:ℚ) (11093369642190,11095037848429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36435702815767,36653447895380), powerIntervalFromScaled (23523028523/12848736000:ℚ) (37146101375383,37371417237326)⟩,⟨powerIntervalFromScaled (89129802034222761/62500000000000000:ℚ) (16782269390124,16794865506818), powerIntervalFromScaled (1557171837708057823/1000000000000000000:ℚ) (19079382362279,19097252540312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (353011910371/205579776000:ℚ) (32324771582630,32500014474186), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (488548579131387231/500000000000000000:ℚ) (9667201450054,9667674934768), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (490376313531987231/500000000000000000:ℚ) (9720080005831,9720479350069), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (37146101375383,37371417237326), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (729615068769037231/500000000000000000:ℚ) (17354413178796,17368282474735), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T12Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T12Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1485178162647,1498227401991)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (461763727/1070728000:ℚ) (1598580929520,1612082342739)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1485178162647,1498227401991), powerIntervalFromScaled (772306339/1511616000:ℚ) (2313123922698,2328710058132)⟩,⟨powerIntervalFromScaled (18173081073384953/62500000000000000:ℚ) (1645644017980,1649946637152), powerIntervalFromScaled (574402323267055381/1000000000000000000:ℚ) (4448933412720,4454150608979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831), powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571)⟩,⟨powerIntervalFromScaled (23318269264391203/62500000000000000:ℚ) (2368626676355,2373568404604), powerIntervalFromScaled (641342025051355381/1000000000000000000:ℚ) (5226259168097,5231168809077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1598580929520,1612082342739), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2530296856659,2546297956463)⟩,⟨powerIntervalFromScaled (16813156708816203/62500000000000000:ℚ) (1468892769625,1472975427959), powerIntervalFromScaled (563062046579755381/1000000000000000000:ℚ) (4321208480742,4326458259194)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2313123922698,2328710058132), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2802132803391,2818533296532)⟩,⟨powerIntervalFromScaled (439159899079318643/1000000000000000000:ℚ) (3005610268676,3010843102017), powerIntervalFromScaled (35917083038939623/62500000000000000:ℚ) (4452000063524,4457216411661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1914355269363,1928927979372)⟩,⟨powerIntervalFromScaled (528120430795318643/1000000000000000000:ℚ) (3935139598175,3940453957642), powerIntervalFromScaled (41046602860102123/62500000000000000:ℚ) (5410637613231,5415448757195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2530296856659,2546297956463), powerIntervalFromScaled (499341369/856582400:ℚ) (3083684328925,3100370741250)⟩,⟨powerIntervalFromScaled (410976154607518643/1000000000000000000:ℚ) (2728047544631,2733180331259), powerIntervalFromScaled (34559752201683373/62500000000000000:ℚ) (4208378985740,4213653007821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2802132803391,2818533296532), powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518)⟩,⟨powerIntervalFromScaled (117054771006730219/250000000000000000:ℚ) (3300519795882,3305818292430), powerIntervalFromScaled (23944915367573299/40000000000000000:ℚ) (4725622114207,4730750730272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1914355269363,1928927979372), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (140796762748005219/250000000000000000:ℚ) (4322609990256,4327859440534), powerIntervalFromScaled (27496025503685299/40000000000000000:ℚ) (5783509662296,5788094151004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3083684328925,3100370741250), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (108190982939505219/250000000000000000:ℚ) (2941879074568,2947092348413), powerIntervalFromScaled (22818709265437299/40000000000000000:ℚ) (4404485428731,4409714573222)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3631726752939,3648639830096)⟩,⟨powerIntervalFromScaled (256120633104520029/500000000000000000:ℚ) (3763499582466,3768825354886), powerIntervalFromScaled (577271087064837229/1000000000000000000:ℚ) (4481429649974,4486637703901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2655180948401,2671381372481)⟩,⟨powerIntervalFromScaled (304983555985270029/500000000000000000:ℚ) (4857013220489,4862091478307), powerIntervalFromScaled (672129643115737229/1000000000000000000:ℚ) (5596781161129,5601483646588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4025929636009,4042767079984)⟩,⟨powerIntervalFromScaled (236414270610120029/500000000000000000:ℚ) (3348093266016,3353398689076), powerIntervalFromScaled (541822828445537229/1000000000000000000:ℚ) (4085177141066,4090472632185)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783)⟩ ![
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3631726752939,3648639830096), powerIntervalFromScaled (43865113137/68526592000:ℚ) (3781351605146,3798257993322)⟩,⟨powerIntervalFromScaled (530026869072951899/1000000000000000000:ℚ) (3955908345308,3961220579511), powerIntervalFromScaled (281862982329518937/500000000000000000:ℚ) (4328653759106,4333901786658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2655180948401,2671381372481), powerIntervalFromScaled (9540977249/17131648000:ℚ) (2791452902178,2807840070855)⟩,⟨powerIntervalFromScaled (629068661319651899/1000000000000000000:ℚ) (5080800877631,5085781600762), powerIntervalFromScaled (330690272556418937/500000000000000000:ℚ) (5466509820917,5471289308819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4025929636009,4042767079984), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4196236226422,4212985157290)⟩,⟨powerIntervalFromScaled (488554152676151899/1000000000000000000:ℚ) (3512000026746,3517321906844), powerIntervalFromScaled (262152838176018937/500000000000000000:ℚ) (3893685360884,3899003487311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (43865113137/68526592000:ℚ) (3781351605146,3798257993322), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3934251586038,3951123086666)⟩,⟨powerIntervalFromScaled (530190584944292873/1000000000000000000:ℚ) (3957693474094,3963005518250), powerIntervalFromScaled (8805484473365243/15625000000000000:ℚ) (4326691357065,4331939847913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9540977249/17131648000:ℚ) (2791452902178,2807840070855), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382)⟩,⟨powerIntervalFromScaled (630505777872692873/1000000000000000000:ℚ) (5097765886742,5102738626475), powerIntervalFromScaled (10352201196752743/15625000000000000:ℚ) (5480525553061,5485296970027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4196236226422,4212985157290), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4370368572964,4386994240502)⟩,⟨powerIntervalFromScaled (486603469560692873/1000000000000000000:ℚ) (3491534259264,3496854700181), powerIntervalFromScaled (8157227252621493/15625000000000000:ℚ) (3869374405340,3874694444277)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3934251586038,3951123086666), powerIntervalFromScaled (27284947057/41115955200:ℚ) (4090437433023,4107245162789)⟩,⟨powerIntervalFromScaled (529417623419036277/1000000000000000000:ℚ) (3949267471318,3954580402278), powerIntervalFromScaled (281219121643791929/500000000000000000:ℚ) (4314216740950,4319468146749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3075109167069,3091788671205)⟩,⟨powerIntervalFromScaled (630963272577436277/1000000000000000000:ℚ) (5103170305712,5108140485070), powerIntervalFromScaled (331360501773641929/500000000000000000:ℚ) (5482702335216,5487472494033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4370368572964,4386994240502), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4548339541639,4564806369359)⟩,⟨powerIntervalFromScaled (483661502762036277/1000000000000000000:ℚ) (3460739818752,3466057766705), powerIntervalFromScaled (259413272297491929/500000000000000000:ℚ) (3834387559091,3839709962128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (27284947057/41115955200:ℚ) (4090437433023,4107245162789), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4249919725993,4266634125103)⟩,⟨powerIntervalFromScaled (263855314367285021/500000000000000000:ℚ) (3930679718168,3935994513357), powerIntervalFromScaled (560390584642325311/1000000000000000000:ℚ) (4291291205002,4296547831640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3075109167069,3091788671205), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162)⟩,⟨powerIntervalFromScaled (315221700864335021/500000000000000000:ℚ) (5097029172665,5102002260779), powerIntervalFromScaled (661923411237725311/1000000000000000000:ℚ) (5473065732748,5477841451900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4548339541639,4564806369359), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4730161804941,4746433400322)⟩,⟨powerIntervalFromScaled (239865350606335021/500000000000000000:ℚ) (3419729527776,3425043539421), powerIntervalFromScaled (514600373780725311/1000000000000000000:ℚ) (3788846480436,3794171268125)⟩⟩])

private theorem secondLRLLRLChecked : secondLRLLRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true) false)=true :=
  by decide +kernel

private def secondLRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (51/128:ℚ) (1345195017527,1357630693461)⟩ ![
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4249919725993,4266634125103), powerIntervalFromScaled (280093564381/411159552000:ℚ) (4330900304116,4347556743773)⟩,⟨powerIntervalFromScaled (133311666970356503/250000000000000000:ℚ) (3991063045839,3996371323563), powerIntervalFromScaled (551001730469197737/1000000000000000000:ℚ) (4186668875894,4191947064324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162), powerIntervalFromScaled (61793427053/102789888000:ℚ) (3297632979850,3314457075491)⟩,⟨powerIntervalFromScaled (159139158677406503/250000000000000000:ℚ) (5169390922102,5174329059552), powerIntervalFromScaled (653741387286897737/1000000000000000000:ℚ) (5374519114291,5379350278746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4730161804941,4746433400322), powerIntervalFromScaled (1442424607/2015488000:ℚ) (4822521080884,4838681160614)⟩,⟨powerIntervalFromScaled (121033556549331503/250000000000000000:ℚ) (3465682150198,3471000524881), powerIntervalFromScaled (502977522574397737/1000000000000000000:ℚ) (3664488470698,3669815706988)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1345195017527,1357630693461), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (280093564381/411159552000:ℚ) (4330900304116,4347556743773), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4412708892373,4429299732568)⟩,⟨powerIntervalFromScaled (531661371072296491/1000000000000000000:ℚ) (3973742052390,3979052335741), powerIntervalFromScaled (549313020211029533/1000000000000000000:ℚ) (4167937772748,4173219424976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61793427053/102789888000:ℚ) (3297632979850,3314457075491), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880)⟩,⟨powerIntervalFromScaled (635537557741096491/1000000000000000000:ℚ) (5157305868940,5162249945926), powerIntervalFromScaled (652639752637629533/1000000000000000000:ℚ) (5361293920745,5366132328249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1442424607/2015488000:ℚ) (4822521080884,4838681160614), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4915847848191,4931887012614)⟩,⟨powerIntervalFromScaled (481402643067696491/1000000000000000000:ℚ) (3437154148717,3442469919304), powerIntervalFromScaled (500150942534229533/1000000000000000000:ℚ) (3634444155237,3639771074903)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (49/128:ℚ) (1232848527052,1244743478336)⟩ ![
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4412708892373,4429299732568), powerIntervalFromScaled (18994864017/27410636800:ℚ) (4495346771154,4511864289537)⟩,⟨powerIntervalFromScaled (529844474762255743/1000000000000000000:ℚ) (3953919849355,3959232293883), powerIntervalFromScaled (136848003803893253/250000000000000000:ℚ) (4146662308447,4151947747223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880), powerIntervalFromScaled (21030910309/34263296000:ℚ) (3450667187679,3467550421496)⟩,⟨powerIntervalFromScaled (634275861566355743/1000000000000000000:ℚ) (5142356006110,5147307373939), powerIntervalFromScaled (162823716090868253/250000000000000000:ℚ) (5345162393169,5350009571548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4915847848191,4931887012614), powerIntervalFromScaled (74862958831/102789888000:ℚ) (5010143639271,5026052389472)⟩,⟨powerIntervalFromScaled (478425664768755743/1000000000000000000:ℚ) (3406148145447,3411460697038), powerIntervalFromScaled (124269529908443253/250000000000000000:ℚ) (3601871133078,3607197303324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1232848527052,1244743478336), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (18994864017/27410636800:ℚ) (4495346771154,4511864289537), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4578815211907,4595251604260)⟩,⟨powerIntervalFromScaled (8246818160398869/15625000000000000:ℚ) (3931612625083,3936927329734), powerIntervalFromScaled (272619565059464671/500000000000000000:ℚ) (4122859589532,4128149077425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21030910309/34263296000:ℚ) (3450667187679,3467550421496), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271)⟩,⟨powerIntervalFromScaled (19774121386388363/31250000000000000:ℚ) (5124553247923,5129513215896), powerIntervalFromScaled (324853544233214671/500000000000000000:ℚ) (5326137253433,5330994685469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74862958831/102789888000:ℚ) (5010143639271,5026052389472), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5105409975572,5121178713964)⟩,⟨powerIntervalFromScaled (7425057051486369/15625000000000000:ℚ) (3372690091006,3377998710714), powerIntervalFromScaled (246879721653614671/500000000000000000:ℚ) (3566796063560,3572120950061)⟩⟩]))

private theorem secondLRLLRRChecked : secondLRLLRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true) true)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split secondLRLLRL secondLRLLRR

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondLRLLRLChecked secondLRLLRRChecked

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4578815211907,4595251604260), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4748248821223,4764499223714)⟩,⟨powerIntervalFromScaled (4039170230982971/7812500000000000:ℚ) (3814832349586,3820155873013), powerIntervalFromScaled (274334727655029009/500000000000000000:ℚ) (4160806354076,4166089293081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467)⟩,⟨powerIntervalFromScaled (19470131562203759/31250000000000000:ℚ) (5009877386158,5014890594072), powerIntervalFromScaled (326845733654029009/500000000000000000:ℚ) (5373919599488,5378751093298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5105409975572,5121178713964), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5298860315855,5314319846057)⟩,⟨powerIntervalFromScaled (14438491479110009/31250000000000000:ℚ) (3236999813896,3242287512437), powerIntervalFromScaled (248004989471779009/500000000000000000:ℚ) (3590570146848,3595895957682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4748248821223,4764499223714), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4921019718185,4937051943068)⟩,⟨powerIntervalFromScaled (31974980851419529/62500000000000000:ℚ) (3756615639594,3761941636873), powerIntervalFromScaled (135728551839367929/250000000000000000:ℚ) (4097203388213,4102497017837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256)⟩,⟨powerIntervalFromScaled (38665014075244529/62500000000000000:ℚ) (4958230426264,4963266377138), powerIntervalFromScaled (162252742711717929/250000000000000000:ℚ) (5317802943367,5322664836266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5298860315855,5314319846057), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5496210827858,5511321589730)⟩,⟨powerIntervalFromScaled (28385795559782029/62500000000000000:ℚ) (3156882407689,3162153909457), powerIntervalFromScaled (121963264473567929/250000000000000000:ℚ) (3504640084569,3509961467031)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4921019718185,4937051943068), powerIntervalFromScaled (150912922907/205579776000:ℚ) (5097137766037,5112918987013)⟩,⟨powerIntervalFromScaled (252633399574120643/500000000000000000:ℚ) (3688878786207,3694206017258), powerIntervalFromScaled (268120435018557543/500000000000000000:ℚ) (4023842524487,4029146709317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4016022258369,4032863848028)⟩,⟨powerIntervalFromScaled (306636156523370643/500000000000000000:ℚ) (4895507983350,4900570507176), powerIntervalFromScaled (321683800520907543/500000000000000000:ℚ) (5250389598423,5255286876716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5496210827858,5511321589730), powerIntervalFromScaled (2647017413/3426329600:ℚ) (5697473305643,5712194969915)⟩,⟨powerIntervalFromScaled (222669600429020643/500000000000000000:ℚ) (3067590207517,3072840186209), powerIntervalFromScaled (239360879534907543/500000000000000000:ℚ) (3409228073425,3414540962981)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (150912922907/205579776000:ℚ) (5097137766037,5112918987013), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5276612697362,5292109456554)⟩,⟨powerIntervalFromScaled (49801861912671571/100000000000000000:ℚ) (3611830938325,3617157382785), powerIntervalFromScaled (528653331235579289/1000000000000000000:ℚ) (3940941544752,3946255326434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4016022258369,4032863848028), powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300)⟩,⟨powerIntervalFromScaled (60694365285211571/100000000000000000:ℚ) (4821883899422,4826976130636), powerIntervalFromScaled (636764882002379289/1000000000000000000:ℚ) (5171861587615,5176798505753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2647017413/3426329600:ℚ) (5697473305643,5712194969915), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5902659383470,5916950860356)⟩,⟨powerIntervalFromScaled (43553447874651571/100000000000000000:ℚ) (2969432667265,2974654640206), powerIntervalFromScaled (468619777274979289/1000000000000000000:ℚ) (3304646757200,3309945893725)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5276612697362,5292109456554), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5645671509982,5660496479477)⟩,⟨powerIntervalFromScaled (471272434116778597/1000000000000000000:ℚ) (3332008926653,3337312118062), powerIntervalFromScaled (529036397492064339/1000000000000000000:ℚ) (3945113839107,3950427197653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322)⟩,⟨powerIntervalFromScaled (581898823432278597/1000000000000000000:ℚ) (4534007790981,4539200331931), powerIntervalFromScaled (638087264938364339/1000000000000000000:ℚ) (5187559150821,5192488282126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5902659383470,5916950860356), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6324848105444,6338152937815)⟩,⟨powerIntervalFromScaled (403506788282978597/1000000000000000000:ℚ) (2655921839981,2661022096423), powerIntervalFromScaled (466431728881264339/1000000000000000000:ℚ) (3282130665602,3287426219593)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5645671509982,5660496479477), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083)⟩,⟨powerIntervalFromScaled (451563037547324383/1000000000000000000:ℚ) (3130418738075,3135684246904), powerIntervalFromScaled (254103421224835033/500000000000000000:ℚ) (3720277232317,3725604113269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (563705114257224383/1000000000000000000:ℚ) (4328419878039,4333667960875), powerIntervalFromScaled (309499226370135033/500000000000000000:ℚ) (4962425165618,4967459298245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6324848105444,6338152937815), powerIntervalFromScaled (536919011/642436800:ℚ) (6762867046265,6775011954171)⟩,⟨powerIntervalFromScaled (378290190038524383/1000000000000000000:ℚ) (2416987611440,2421959399534), powerIntervalFromScaled (220144591451735033/500000000000000000:ℚ) (3016907440934,3022143536145)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (262431422846062769/500000000000000000:ℚ) (3899731377550,3905048994189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (318604559051662769/500000000000000000:ℚ) (5177133290974,5182067601739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6762867046265,6775011954171), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225701647686862769/500000000000000000:ℚ) (3128801150644,3134066282683)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14024861822245,14046739977334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1384919988667/5000000000000:ℚ) (1532926569189,1537092292479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2356527034761/5000000000000:ℚ) (3332349489245,3337652729069)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14024861822245,14046739977334), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16587484753566,16626213391765)⟩,⟨powerIntervalFromScaled (4392809192553759/31250000000000000:ℚ) (569135881237,571501315342), powerIntervalFromScaled (240007666312185033/500000000000000000:ℚ) (3422693922025,3428008241965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15584268147494,15616164242109)⟩,⟨powerIntervalFromScaled (973312420697509/31250000000000000:ℚ) (62967661341,63431116491), powerIntervalFromScaled (189505208829385033/500000000000000000:ℚ) (2423712871122,2428688727843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522), powerIntervalFromScaled (574496653/428291200:ℚ) (18913849248473,18969479158867)⟩,⟨powerIntervalFromScaled (5213125426706567/15625000000000000:ℚ) (2011827122028,2016500803900), powerIntervalFromScaled (357170954667285033/500000000000000000:ℚ) (6117609707431,6121961494562)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16587484753566,16626213391765), powerIntervalFromScaled (263954041/201548800:ℚ) (17956073467482,18004574186619)⟩,⟨powerIntervalFromScaled (343510615054536277/1000000000000000000:ℚ) (2099363789775,2104111144978), powerIntervalFromScaled (269925612948114671/500000000000000000:ℚ) (4063479727255,4068778447154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15584268147494,15616164242109), powerIntervalFromScaled (5471091013/4282912000:ℚ) (17011652025320,17053355220680)⟩,⟨powerIntervalFromScaled (243188954447336277/1000000000000000000:ℚ) (1267560389159,1271354634386), powerIntervalFromScaled (222364664651164671/500000000000000000:ℚ) (3061455311157,3066703674202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18913849248473,18969479158867), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20495112049944,20562999904368)⟩,⟨powerIntervalFromScaled (576147064545236277/1000000000000000000:ℚ) (4468688273137,4473899952424), powerIntervalFromScaled (397846898835564671/500000000000000000:ℚ) (7161546064978,7165006727894)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (17956073467482,18004574186619), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (208666297983420029/500000000000000000:ℚ) (2789904649485,2795063132942), powerIntervalFromScaled (9852506956002743/15625000000000000:ℚ) (5098411580720,5103384014988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (17011652025320,17053355220680), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (161445225875320029/500000000000000000:ℚ) (1917844363516,1922432797532), powerIntervalFromScaled (8472394192077743/15625000000000000:ℚ) (4089698157563,4094992954893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20495112049944,20562999904368), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875)⟩,⟨powerIntervalFromScaled (335618227106520029/500000000000000000:ℚ) (5585919528951,5590628603636), powerIntervalFromScaled (28404303606171111/31250000000000000:ℚ) (8698120620987,8699876358371)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20119079209674,20183999007047)⟩,⟨powerIntervalFromScaled (65603284804782621/125000000000000000:ℚ) (3899334484252,3904652134773), powerIntervalFromScaled (25674242609325299/40000000000000000:ℚ) (5232379543014,5237286063580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19279737694550,19338151174688)⟩,⟨powerIntervalFromScaled (54645337728082621/125000000000000000:ℚ) (2985663397584,2990890321385), powerIntervalFromScaled (22290851279889299/40000000000000000:ℚ) (4256441727262,4261705950469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875), powerIntervalFromScaled (443741869/302323200:ℚ) (22995872041634,23084287403510)⟩,⟨powerIntervalFromScaled (100124511106945121/125000000000000000:ℚ) (7231367607333,7234760435301), powerIntervalFromScaled (37275396195177299/40000000000000000:ℚ) (9020767935050,9022113274392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20119079209674,20183999007047), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20869622873413,20940498625787)⟩,⟨powerIntervalFromScaled (140164333911530219/250000000000000000:ℚ) (4294275559253,4299531516275), powerIntervalFromScaled (170586191513110657/250000000000000000:ℚ) (5721474276496,5726098947572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19279737694550,19338151174688), powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267)⟩,⟨powerIntervalFromScaled (119180796033430219/250000000000000000:ℚ) (3388456252338,3393766784391), powerIntervalFromScaled (150433535750110657/250000000000000000:ℚ) (4761544124777,4766659491786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22995872041634,23084287403510), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23864031053144,23959875681936)⟩,⟨powerIntervalFromScaled (212084154710530219/250000000000000000:ℚ) (7864123772062,7866858516911), powerIntervalFromScaled (246070617916835657/250000000000000000:ℚ) (9771227604495,9771554839695)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20869622873413,20940498625787), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21250457918743,21324404037646)⟩,⟨powerIntervalFromScaled (615890760845101043/1000000000000000000:ℚ) (4926072291481,4931122010739), powerIntervalFromScaled (42690382791089623/62500000000000000:ℚ) (5730067311251,5734686474133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20471342111737,20539041393125)⟩,⟨powerIntervalFromScaled (535914343127701043/1000000000000000000:ℚ) (4020263714612,4025568365143), powerIntervalFromScaled (37781866262833373/62500000000000000:ℚ) (4793664371831,4798767559920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23864031053144,23959875681936), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24304621456459,24404292934833)⟩,⟨powerIntervalFromScaled (915331578818201043/1000000000000000000:ℚ) (8787648160693,8789291728636), powerIntervalFromScaled (61939688398508373/62500000000000000:ℚ) (9869307809330,9869495688329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21250457918743,21324404037646), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21635008799345,21712087414692)⟩,⟨powerIntervalFromScaled (633516506183792849/1000000000000000000:ℚ) (5133364991235,5138320713598), powerIntervalFromScaled (702013680257784221/1000000000000000000:ℚ) (5963992446963,5968454595591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20471342111737,20539041393125), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20877116357872,20948052214732)⟩,⟨powerIntervalFromScaled (555604925483192849/1000000000000000000:ℚ) (4237861629570,4243129734412), powerIntervalFromScaled (625610160261784221/1000000000000000000:ℚ) (5040046851711,5045046417536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24304621456459,24404292934833), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24749560777315,24853134557639)⟩,⟨powerIntervalFromScaled (938932859955392849/1000000000000000000:ℚ) (9120606661261,9121821601431), powerIntervalFromScaled (1016118394552484221/1000000000000000000:ℚ) (10235988238902,10236334230771)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21635008799345,21712087414692), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22023280739666,22103554381416)⟩,⟨powerIntervalFromScaled (16271853077773621/25000000000000000:ℚ) (5340118879322,5344968785473), powerIntervalFromScaled (360358950179447303/500000000000000000:ℚ) (6197540421619,6201832569804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20877116357872,20948052214732), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21287188037601,21361431967450)⟩,⟨powerIntervalFromScaled (14377121974091121/25000000000000000:ℚ) (4456658372193,4461873426168), powerIntervalFromScaled (323252829481147303/500000000000000000:ℚ) (5287842046719,5292719819679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24749560777315,24853134557639), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25198855200856,25306407213230)⟩,⟨powerIntervalFromScaled (24058233022698621/25000000000000000:ℚ) (9454505002454,9455272461317), powerIntervalFromScaled (520501591770147303/500000000000000000:ℚ) (10603703821330,10604604608385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22023280739666,22103554381416), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22415278928580,22498810524474)⟩,⟨powerIntervalFromScaled (667961302699118643/1000000000000000000:ℚ) (5546149024341,5550881964744), powerIntervalFromScaled (369578127802080901/500000000000000000:ℚ) (6430519395991,6434629275080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21287188037601,21361431967450), powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353)⟩,⟨powerIntervalFromScaled (594352032492618643/1000000000000000000:ℚ) (4676451655771,4681597766312), powerIntervalFromScaled (333596986896030901/500000000000000000:ℚ) (5536844239688,5541582704335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25198855200856,25306407213230), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25652510869634,25764117519152)⟩,⟨powerIntervalFromScaled (985518748818118643/1000000000000000000:ℚ) (9789161324705,9789463184831), powerIntervalFromScaled (532843477535980901/500000000000000000:ℚ) (10972454810375,10973930543565)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (81/128:ℚ) (3687903999439,3704817819181)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22415278928580,22498810524474), powerIntervalFromScaled (119766738413/82231910400:ℚ) (22612676978187,22697861272751)⟩,⟨powerIntervalFromScaled (696049292206777811/1000000000000000000:ℚ) (5890116237652,5894629431800), powerIntervalFromScaled (737326266806855381/1000000000000000000:ℚ) (6407275451584,6411404070871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353), powerIntervalFromScaled (147547482737/102789888000:ℚ) (21910367568358,21989708761248)⟩,⟨powerIntervalFromScaled (624677769820377811/1000000000000000000:ℚ) (5029077551624,5034082107873), powerIntervalFromScaled (666511015656555381/1000000000000000000:ℚ) (5528566698713,5533310058723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25652510869634,25764117519152), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25880976079046,25994638846741)⟩,⟨powerIntervalFromScaled (1019772486312177811/1000000000000000000:ℚ) (10289727707388,10290153599255), powerIntervalFromScaled (1067004024205855381/1000000000000000000:ℚ) (10992241648918,10993748747146)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3687903999439,3704817819181), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (119766738413/82231910400:ℚ) (22612676978187,22697861272751), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22811008519921,22897861393248)⟩,⟨powerIntervalFromScaled (704515597066221219/1000000000000000000:ℚ) (5995068092682,5999508372932), powerIntervalFromScaled (746214893212063409/1000000000000000000:ℚ) (6520424249191,6524460503676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147547482737/102789888000:ℚ) (21910367568358,21989708761248), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22120249864645,22201326435079)⟩,⟨powerIntervalFromScaled (634284656083321219/1000000000000000000:ℚ) (5142460165125,5147411482374), powerIntervalFromScaled (676561397395163409/1000000000000000000:ℚ) (5650771866999,5655441147701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25880976079046,25994638846741), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26110533884249,26226272048297)⟩,⟨powerIntervalFromScaled (1031345507152121219/1000000000000000000:ℚ) (10460510696293,10461193202810), powerIntervalFromScaled (1079055958716963409/1000000000000000000:ℚ) (11173822045649,11175619377716)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (83/128:ℚ) (3889309527995,3906194159403)⟩ ![
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22811008519921,22897861393248), powerIntervalFromScaled (201221029313/137053184000:ℚ) (23010274192622,23098811573904)⟩,⟨powerIntervalFromScaled (712913242830383093/1000000000000000000:ℚ) (6099744594099,6104109505195), powerIntervalFromScaled (188758867389349857/250000000000000000:ℚ) (6633322490015,6637263754588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22120249864645,22201326435079), powerIntervalFromScaled (49615595537/34263296000:ℚ) (22331211399328,22414041595399)⟩,⟨powerIntervalFromScaled (643837377302783093/1000000000000000000:ℚ) (5255990990743,5260885376322), powerIntervalFromScaled (171639617926724857/250000000000000000:ℚ) (5773161670730,5777752929323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26110533884249,26226272048297), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26341185041366,26459017938560)⟩,⟨powerIntervalFromScaled (1042865779263183093/1000000000000000000:ℚ) (10631390629264,10632333946463), powerIntervalFromScaled (272764026505749857/250000000000000000:ℚ) (11355548902620,11357640990977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3889309527995,3906194159403), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (23010274192622,23098811573904), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23210474633003,23300712500395)⟩,⟨powerIntervalFromScaled (721241959193008547/1000000000000000000:ℚ) (6204124672662,6208411841404), powerIntervalFromScaled (152757540775406369/200000000000000000:ℚ) (6745948382357,6749792117883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49615595537/34263296000:ℚ) (22331211399328,22414041595399), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647)⟩,⟨powerIntervalFromScaled (653335679863608547/1000000000000000000:ℚ) (5369647375426,5374481213470), powerIntervalFromScaled (139300392900446369/200000000000000000:ℚ) (5895712942178,5900222315926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26341185041366,26459017938560), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26572930303975,26692877329568)⟩,⟨powerIntervalFromScaled (1054333044067408547/1000000000000000000:ℚ) (10802346445103,10803554677945), powerIntervalFromScaled (220600837358866369/200000000000000000:ℚ) (11537400501988,11539791774835)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858)⟩ ![
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23210474633003,23300712500395), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23411610475666,23503564856154)⟩,⟨powerIntervalFromScaled (364750739480181099/500000000000000000:ℚ) (6308187581915,6312394716656), powerIntervalFromScaled (193117826891974547/250000000000000000:ℚ) (6858280452621,6862024205459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22756375392267,22842767830175)⟩,⟨powerIntervalFromScaled (331389656591431099/500000000000000000:ℚ) (5483407048719,5488176799953), powerIntervalFromScaled (176597901242499547/250000000000000000:ℚ) (6018402885814,6022826591847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26572930303975,26692877329568), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26805770423130,26927851030664)⟩,⟨powerIntervalFromScaled (532873523028781099/500000000000000000:ℚ) (10973357336374,10974834499073), powerIntervalFromScaled (278724981254724547/250000000000000000:ℚ) (11719355377150,11722050168724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23411610475666,23503564856154), powerIntervalFromScaled (814542909/548212736:ℚ) (23613682353119,23707369322382)⟩,⟨powerIntervalFromScaled (36884576899066631/50000000000000000:ℚ) (6411912890316,6416037780436), powerIntervalFromScaled (195271498828361393/250000000000000000:ℚ) (6970297537735,6973938939241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22756375392267,22842767830175), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22970579447483,23058780624270)⟩,⟨powerIntervalFromScaled (33608401482071631/50000000000000000:ℚ) (5597248109996,5601950311496), powerIntervalFromScaled (179056781375561393/250000000000000000:ℚ) (6141209066234,6145543401332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26805770423130,26927851030664), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27039706147377,27163939848527)⟩,⟨powerIntervalFromScaled (53855376636386631/50000000000000000:ℚ) (11144402743537,11146152759892), powerIntervalFromScaled (281685761981986393/250000000000000000:ℚ) (11901392307056,11904394857933)⟩⟩])

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448)⟩ ![
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23613682353119,23707369322382), powerIntervalFromScaled (613321879687/411159552000:ℚ) (23816690895790,23912126578069)⟩,⟨powerIntervalFromScaled (93226484384845561/125000000000000000:ℚ) (6515280473719,6519320989105), powerIntervalFromScaled (98703935626201453/125000000000000000:ℚ) (7081978777917,7085515543945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22970579447483,23058780624270), powerIntervalFromScaled (151445394359/102789888000:ℚ) (23185865935059,23275894344180)⟩,⟨powerIntervalFromScaled (85187698064395561/125000000000000000:ℚ) (5711149016369,5715780281319), powerIntervalFromScaled (90751032702588953/125000000000000000:ℚ) (6264109396740,6268350737102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27039706147377,27163939848527), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27274738222771,27401144587182)⟩,⟨powerIntervalFromScaled (136051781813070561/125000000000000000:ℚ) (11315462349303,11317489053037), powerIntervalFromScaled (142316660740113953/125000000000000000:ℚ) (12083490310711,12086804768112)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448), powerIntervalFromScaled (175/256:ℚ) (4363749597420,4380380539977)⟩ ![
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (23816690895790,23912126578069), powerIntervalFromScaled (409686152437/274106368000:ℚ) (23918546613026,24014862713542)⟩,⟨powerIntervalFromScaled (760007956466333687/1000000000000000000:ℚ) (6697236296224,6701122550581), powerIntervalFromScaled (787810039046550171/1000000000000000000:ℚ) (7058127316168,7061686644108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (23185865935059,23275894344180), powerIntervalFromScaled (20236029377/13705318400:ℚ) (23293915338388,23384864317754)⟩,⟨powerIntervalFromScaled (696925460393233687/1000000000000000000:ℚ) (5900950436282,5905456227873), powerIntervalFromScaled (724810199467750171/1000000000000000000:ℚ) (6249014455203,6253267406634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27274738222771,27401144587182), powerIntervalFromScaled (327080896463/205579776000:ℚ) (27392665624616,27520165677346)⟩,⟨powerIntervalFromScaled (1105812689164433687/1000000000000000000:ℚ) (11580278022709,11582740446786), powerIntervalFromScaled (1138340335426950171/1000000000000000000:ℚ) (12080503234485,12083812543171)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (175/256:ℚ) (4363749597420,4380380539977), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (409686152437/274106368000:ℚ) (23918546613026,24014862713542), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24020636732043,24117837300006)⟩,⟨powerIntervalFromScaled (76404780370769933/100000000000000000:ℚ) (6749304552911,6753145340203), powerIntervalFromScaled (39599902582457201/50000000000000000:ℚ) (7113006370109,7116513612338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20236029377/13705318400:ℚ) (23293915338388,23384864317754), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134)⟩,⟨powerIntervalFromScaled (70158467624389933/100000000000000000:ℚ) (5958669020853,5963134892196), powerIntervalFromScaled (36481265293097201/50000000000000000:ℚ) (6309751845523,6313957758160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (327080896463/205579776000:ℚ) (27392665624616,27520165677346), powerIntervalFromScaled (819326371/513949440:ℚ) (27510867392901,27639466048027)⟩,⟨powerIntervalFromScaled (111145970486669933/100000000000000000:ℚ) (11666642459037,11669248895496), powerIntervalFromScaled (57208046322562201/50000000000000000:ℚ) (12170714166229,12174179439779)⟩⟩]))

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (177/256:ℚ) (4473202884621,4489740738743)⟩ ![
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24020636732043,24117837300006), powerIntervalFromScaled (246777570637/164463820800:ℚ) (24122961331064,24221050421720)⟩,⟨powerIntervalFromScaled (768070099836990633/1000000000000000000:ℚ) (6801272797832,6805067626303), powerIntervalFromScaled (199042145840828077/250000000000000000:ℚ) (7167789414770,7171244051898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134), powerIntervalFromScaled (304839744529/205579776000:ℚ) (23510826957400,23603631023382)⟩,⟨powerIntervalFromScaled (706229991266890633/1000000000000000000:ℚ) (6016391522420,6020816662242), powerIntervalFromScaled (183606660882378077/250000000000000000:ℚ) (6370499763340,6374657783432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27510867392901,27639466048027), powerIntervalFromScaled (109460066779/68526592000:ℚ) (27629343620191,27759045798992)⟩,⟨powerIntervalFromScaled (1117093165922790633/1000000000000000000:ℚ) (11753000385365,11755751751286), powerIntervalFromScaled (287492030272628077/250000000000000000:ℚ) (12260927507656,12264549720946)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (177/256:ℚ) (4473202884621,4489740738743), powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199)⟩ ![
    ⟨⟨powerIntervalFromScaled (246777570637/164463820800:ℚ) (24122961331064,24221050421720), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24225520488189,24324502162805)⟩,⟨powerIntervalFromScaled (772074813175443969/1000000000000000000:ℚ) (6853138618159,6856887005984), powerIntervalFromScaled (800321600184674451/1000000000000000000:ℚ) (7222473959110,7225875482041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304839744529/205579776000:ℚ) (23510826957400,23603631023382), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23619689369868,23713427967374)⟩,⟨powerIntervalFromScaled (710861375809043969/1000000000000000000:ℚ) (6074115370272,6078498976775), powerIntervalFromScaled (739214180641574451/1000000000000000000:ℚ) (6431255575100,6435364858665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109460066779/68526592000:ℚ) (27629343620191,27759045798992), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27748094398899,27878905029846)⟩,⟨powerIntervalFromScaled (1122713042088143969/1000000000000000000:ℚ) (11839349342711,11842246543993), powerIntervalFromScaled (1155761886888774451/1000000000000000000:ℚ) (12351140728792,12354920845201)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199), powerIntervalFromScaled (179/256:ℚ) (4584125334456,4600556328443)⟩ ![
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24225520488189,24324502162805), powerIntervalFromScaled (1238717249059/822319104000:ℚ) (24328314281388,24428192607250)⟩,⟨powerIntervalFromScaled (776061912216711333/1000000000000000000:ℚ) (6904899618649,6908601093895), powerIntervalFromScaled (160891413658599123/200000000000000000:ℚ) (7277057529588,7280405439492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23619689369868,23713427967374), powerIntervalFromScaled (306139048403/205579776000:ℚ) (23728822981876,23823500779800)⟩,⟨powerIntervalFromScaled (715478800384611333/1000000000000000000:ℚ) (6131838013457,6136179294296), powerIntervalFromScaled (148797577109599123/200000000000000000:ℚ) (6492016666793,6496076379600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27748094398899,27878905029846), powerIntervalFromScaled (329679504211/205579776000:ℚ) (27867119821287,27999043840032)⟩,⟨powerIntervalFromScaled (1128319303287711333/1000000000000000000:ℚ) (11925686886013,11928730817390), powerIntervalFromScaled (232308438314239123/200000000000000000:ℚ) (12441351313527,12445290284959)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4584125334456,4600556328443), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (1238717249059/822319104000:ℚ) (24328314281388,24428192607250), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24431342788506,24532121838910)⟩,⟨powerIntervalFromScaled (156006273124938869/200000000000000000:ℚ) (6956553421453,6960207522043), powerIntervalFromScaled (101071869256216417/125000000000000000:ℚ) (7331537669979,7334831478254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306139048403/205579776000:ℚ) (23728822981876,23823500779800), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167)⟩,⟨powerIntervalFromScaled (144016447134698869/200000000000000000:ℚ) (6189556920495,6193855092760), powerIntervalFromScaled (93593465846928917/125000000000000000:ℚ) (6552780443672,6556789761224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (329679504211/205579776000:ℚ) (27867119821287,27999043840032), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27986419979466,28119462328833)⟩,⟨powerIntervalFromScaled (226782383922918869/200000000000000000:ℚ) (12012010583984,12015202129055), powerIntervalFromScaled (145913625380253917/125000000000000000:ℚ) (12531556759468,12535655526370)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (181/256:ℚ) (4696519921352,4712830091773)⟩ ![
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24431342788506,24532121838910), powerIntervalFromScaled (414515548311/274106368000:ℚ) (24534606087263,24636289941502)⟩,⟨powerIntervalFromScaled (783983142231450563/1000000000000000000:ℚ) (7008097665926,7011703939608), powerIntervalFromScaled (50792201499738951/62500000000000000:ℚ) (7385911941189,7389151169428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167), powerIntervalFromScaled (102479450759/68526592000:ℚ) (23947904196170,24044474431800)⟩,⟨powerIntervalFromScaled (724671652518950563/1000000000000000000:ℚ) (6247269579086,6251523869283), powerIntervalFromScaled (47093354564101451/62500000000000000:ℚ) (6613544329972,6617502437490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27986419979466,28119462328833), powerIntervalFromScaled (66195761617/41115955200:ℚ) (28105994965395,28240160595370)⟩,⟨powerIntervalFromScaled (1139490861327450563/1000000000000000000:ℚ) (12098318018962,12101658050208), powerIntervalFromScaled (73316393086413951/62500000000000000:ℚ) (12621754577797,12626014069184)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4696519921352,4712830091773), powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102)⟩ ![
    ⟨⟨powerIntervalFromScaled (414515548311/274106368000:ℚ) (24534606087263,24636289941502), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24638104255252,24740696998615)⟩,⟨powerIntervalFromScaled (393958605518089281/500000000000000000:ℚ) (7059530008463,7063088012770), powerIntervalFromScaled (102094730606319539/125000000000000000:ℚ) (7440177921087,7443362101044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102479450759/68526592000:ℚ) (23947904196170,24044474431800), powerIntervalFromScaled (154044002107/102789888000:ℚ) (24057851993857,24155375481838)⟩,⟨powerIntervalFromScaled (364623510963439281/500000000000000000:ℚ) (6304973495846,6309183139877), powerIntervalFromScaled (94778211646607039/125000000000000000:ℚ) (6674305768645,6678211861044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (28105994965395,28240160595370), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28225844870883,28361138738605)⟩,⟨powerIntervalFromScaled (572528049424689281/500000000000000000:ℚ) (12184606786778,12188096165587), powerIntervalFromScaled (147350252356194539/125000000000000000:ℚ) (12711942293137,12716363426610)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102), powerIntervalFromScaled (183/256:ℚ) (4810389592612,4826564785739)⟩ ![
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24638104255252,24740696998615), powerIntervalFromScaled (1248376040807/822319104000:ℚ) (24741837369942,24845343093700)⟩,⟨powerIntervalFromScaled (791833541202198709/1000000000000000000:ℚ) (7110848122303,7114357424519), powerIntervalFromScaled (32832911340336661/40000000000000000:ℚ) (7494333204323,7497461877878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (24057851993857,24155375481838), powerIntervalFromScaled (308737656151/205579776000:ℚ) (24168071381884,24266552821241)⟩,⟨powerIntervalFromScaled (733808315062698709/1000000000000000000:ℚ) (6362666196028,6366830439171), powerIntervalFromScaled (30517750250500661/40000000000000000:ℚ) (6735062221091,6738915502968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28225844870883,28361138738605), powerIntervalFromScaled (110759370653/68526592000:ℚ) (28345969787592,28482396857343)⟩,⟨powerIntervalFromScaled (1150607602765298709/1000000000000000000:ℚ) (12270874496608,12274514073298), powerIntervalFromScaled (47381126394908661/40000000000000000:ℚ) (12802117443414,12806701125180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4810389592612,4826564785739), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (1248376040807/822319104000:ℚ) (24741837369942,24845343093700), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24845805508677,24950228310079)⟩,⟨powerIntervalFromScaled (397866051028344659/500000000000000000:ℚ) (7162049697379,7165509874504), powerIntervalFromScaled (206217501759659343/250000000000000000:ℚ) (7548375402172,7551448121295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (308737656151/205579776000:ℚ) (24168071381884,24266552821241), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785)⟩,⟨powerIntervalFromScaled (369177751625444659/500000000000000000:ℚ) (6420345223266,6424463320155), powerIntervalFromScaled (191911957877309343/250000000000000000:ℚ) (6795811166912,6799610852524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (28345969787592,28482396857343), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28466369807033,28603935050226)⟩,⟨powerIntervalFromScaled (578072671910844659/500000000000000000:ℚ) (12357118770858,12360909384698), powerIntervalFromScaled (297560170263334343/250000000000000000:ℚ) (12892277579721,12897024704620)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (185/256:ℚ) (4925737268948,4941763142175)⟩ ![
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24845805508677,24950228310079), powerIntervalFromScaled (1253205436681/822319104000:ℚ) (24950008748677,25055352730940)⟩,⟨powerIntervalFromScaled (31984514523510697/40000000000000000:ℚ) (7213132440138,7216543078849), powerIntervalFromScaled (6631195861460459/8000000000000000:ℚ) (7602302142364,7605318469083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785), powerIntervalFromScaled (12401478401/8223191040:ℚ) (24389325317879,24489736787069)⟩,⟨powerIntervalFromScaled (29715542318898697/40000000000000000:ℚ) (6478008139318,6482079353923), powerIntervalFromScaled (6178703106363659/8000000000000000:ℚ) (6856550103664,6860295416907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28466369807033,28603935050226), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28587045020569,28725753415743)⟩,⟨powerIntervalFromScaled (46466771716934697/40000000000000000:ℚ) (12443337245009,12447279724246), powerIntervalFromScaled (9567516409302859/8000000000000000:ℚ) (12982420266203,12987331717722)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4925737268948,4941763142175), powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760)⟩ ![
    ⟨⟨powerIntervalFromScaled (1253205436681/822319104000:ℚ) (24950008748677,25055352730940), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25054447167038,25160716439340)⟩,⟨powerIntervalFromScaled (20086894848580889/25000000000000000:ℚ) (7264094073378,7267454769995), powerIntervalFromScaled (208227794463000747/250000000000000000:ℚ) (7656111068924,7659070575286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12401478401/8223191040:ℚ) (24389325317879,24489736787069), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24500360059883,24601743622508)⟩,⟨powerIntervalFromScaled (18685186271585889/25000000000000000:ℚ) (6535652523814,6539676129420), powerIntervalFromScaled (194253474042200747/250000000000000000:ℚ) (6917276546604,6920966720997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28587045020569,28725753415743), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28707995519415,28847852052222)⟩,⟨powerIntervalFromScaled (29179485528310889/25000000000000000:ℚ) (12529527567500,12533622729377), powerIntervalFromScaled (300406184785050747/250000000000000000:ℚ) (13072543079910,13077619730212)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760), powerIntervalFromScaled (187/256:ℚ) (5042565845017,5058427868248)⟩ ![
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25054447167038,25160716439340), powerIntervalFromScaled (83868988837/54821273600:ℚ) (25159120840735,25266319518206)⟩,⟨powerIntervalFromScaled (100915108053667661/125000000000000000:ℚ) (7314932336098,7318242696544), powerIntervalFromScaled (209226265031867881/250000000000000000:ℚ) (7709799842015,7712702110052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24500360059883,24601743622508), powerIntervalFromScaled (103778754633/68526592000:ℚ) (24611666780302,24714027165340)⟩,⟨powerIntervalFromScaled (93989019214230161/125000000000000000:ℚ) (6593275974024,6597251253208), powerIntervalFromScaled (195418956210217881/250000000000000000:ℚ) (6977988028460,6981622307121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28707995519415,28847852052222), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28829221394639,28970231057835)⟩,⟨powerIntervalFromScaled (146584462458380161/125000000000000000:ℚ) (12615687399602,12619936050388), powerIntervalFromScaled (301824053522592881/250000000000000000:ℚ) (13162643610682,13167886320622)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5042565845017,5058427868248), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (83868988837/54821273600:ℚ) (25159120840735,25266319518206), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25264029846616,25372162050332)⟩,⟨powerIntervalFromScaled (405574022254241761/500000000000000000:ℚ) (7365644983331,7368904623098), powerIntervalFromScaled (840881097256477927/1000000000000000000:ℚ) (7763366137786,7766210759479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103778754633/68526592000:ℚ) (24611666780302,24714027165340), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625)⟩,⟨powerIntervalFromScaled (378201319232591761/500000000000000000:ℚ) (6650876104607,6654802349219), powerIntervalFromScaled (786323644185777927/1000000000000000000:ℚ) (7038682099201,7042259734832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28829221394639,28970231057835), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28950722737163,29092890530598)⟩,⟨powerIntervalFromScaled (589079049949441761/500000000000000000:ℚ) (12701814415287,12706217350294), powerIntervalFromScaled (1212953945283077927/1000000000000000000:ℚ) (13252719461029,13258129080178)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (189/256:ℚ) (5160878189925,5176561646938)⟩ ![
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25264029846616,25372162050332), powerIntervalFromScaled (1262864228429/822319104000:ℚ) (25369174261412,25478244118384)⟩,⟨powerIntervalFromScaled (407478652149024339/500000000000000000:ℚ) (7416229785995,7419438330108), powerIntervalFromScaled (844839257151912161/1000000000000000000:ℚ) (7816807648222,7819594225466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625), powerIntervalFromScaled (312635567773/205579776000:ℚ) (24835096542603,24939424789243)⟩,⟨powerIntervalFromScaled (380439438604824339/500000000000000000:ℚ) (6708450547394,6712327058535), powerIntervalFromScaled (790957324237812161/1000000000000000000:ℚ) (7099356325811,7102876580672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28950722737163,29092890530598), powerIntervalFromScaled (112058674527/68526592000:ℚ) (29072499637761,29215830568371)⟩,⟨powerIntervalFromScaled (591813296676374339/500000000000000000:ℚ) (12787906301115,12792464304726), powerIntervalFromScaled (1218597902150612161/1000000000000000000:ℚ) (13342768246003,13348345612673)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5160878189925,5176561646938), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262864228429/822319104000:ℚ) (25369174261412,25478244118384), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25474554161727,25584565804898)⟩,⟨powerIntervalFromScaled (16374972281371829/20000000000000000:ℚ) (7466684530747,7469841613721), powerIntervalFromScaled (33951180315605907/40000000000000000:ℚ) (7870122080996,7872850225563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312635567773/205579776000:ℚ) (24835096542603,24939424789243), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24947219777180,25052539077898)⟩,⟨powerIntervalFromScaled (15306816843753829/20000000000000000:ℚ) (6765996951147,6769823039145), powerIntervalFromScaled (31823073407605907/40000000000000000:ℚ) (7160008292063,7163470437958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (29072499637761,29215830568371), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29194552187062,29339051268859)⟩,⟨powerIntervalFromScaled (23781623034069829/20000000000000000:ℚ) (12873960756100,12878674601789), powerIntervalFromScaled (48969122171449907/40000000000000000:ℚ) (13432787593085,13438533534346)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (191/256:ℚ) (5280677147723,5296167137513)⟩ ![
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25474554161727,25584565804898), powerIntervalFromScaled (1267693624303/822319104000:ℚ) (25580169624047,25691127192278)⟩,⟨powerIntervalFromScaled (822521944242496503/1000000000000000000:ℚ) (7517007019831,7520112285640), powerIntervalFromScaled (34108072708379527/40000000000000000:ℚ) (7923307159327,7925976492828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24947219777180,25052539077898), powerIntervalFromScaled (313934871647/205579776000:ℚ) (25059615375561,25165930489117)⟩,⟨powerIntervalFromScaled (769788505787796503/1000000000000000000:ℚ) (6823512981361,6827287965752), powerIntervalFromScaled (32007285895735527/40000000000000000:ℚ) (7220635598318,7224038916567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29194552187062,29339051268859), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29316880475551,29462552729612)⟩,⟨powerIntervalFromScaled (1194521746775996503/1000000000000000000:ℚ) (12959975491609,12964845941970), powerIntervalFromScaled (49193774857715527/40000000000000000:ℚ) (13522775142070,13528690473776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5280677147723,5296167137513), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (1267693624303/822319104000:ℚ) (25580169624047,25691127192278), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25686020724735,25797928362802)⟩,⟨powerIntervalFromScaled (51642329087003703/62500000000000000:ℚ) (7567195070937,7570248172971), powerIntervalFromScaled (856606155008625013/1000000000000000000:ℚ) (7976360621837,7978970775689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313934871647/205579776000:ℚ) (25059615375561,25165930489117), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253)⟩,⟨powerIntervalFromScaled (48388865033966203/62500000000000000:ℚ) (6880996320026,6884719529530), powerIntervalFromScaled (804773231353725013/1000000000000000000:ℚ) (7281235861305,7284579642727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29316880475551,29462552729612), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025)⟩,⟨powerIntervalFromScaled (74996771908903703/62500000000000000:ℚ) (13045948231231,13050976037996), powerIntervalFromScaled (1235446823530925013/1000000000000000000:ℚ) (13612728544948,13618814071759)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (193/256:ℚ) (5401965537892,5417246975985)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25686020724735,25797928362802), powerIntervalFromScaled (424174340059/274106368000:ℚ) (25792107540035,25904969398620)⟩,⟨powerIntervalFromScaled (166002909647729507/200000000000000000:ℚ) (7617246517066,7620247118097), powerIntervalFromScaled (860492488344858421/1000000000000000000:ℚ) (8029280222417,8031830837802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253), powerIntervalFromScaled (105078058507/68526592000:ℚ) (25285224047297,25393545092481)⟩,⟨powerIntervalFromScaled (155728163826569507/200000000000000000:ℚ) (6938444665434,6942115437933), powerIntervalFromScaled (809350057730958421/1000000000000000000:ℚ) (7341806713912,7345090258804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29562364631302,29710398321342)⟩,⟨powerIntervalFromScaled (241072187024329507/200000000000000000:ℚ) (13131876710674,13137062614743), powerIntervalFromScaled (1241035380617058421/1000000000000000000:ℚ) (13702645465796,13708901981198)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5401965537892,5417246975985), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (424174340059/274106368000:ℚ) (25792107540035,25904969398620), powerIntervalFromScaled (637468859057/411159552000:ℚ) (25898430146070,26012250381751)⟩,⟨powerIntervalFromScaled (833733763650395197/1000000000000000000:ℚ) (7667159206383,7670106978525), powerIntervalFromScaled (216090196608139263/250000000000000000:ℚ) (8082063730090,8084554457920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105078058507/68526592000:ℚ) (25285224047297,25393545092481), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25398437312024,25507768490803)⟩,⟨powerIntervalFromScaled (783045414376595197/1000000000000000000:ℚ) (6995855731967,6999473414481), powerIntervalFromScaled (203478149334439263/250000000000000000:ℚ) (7402345805003,7405568423116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29562364631302,29710398321342), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29685520678810,29834742646651)⟩,⟨powerIntervalFromScaled (1210759472777095197/1000000000000000000:ℚ) (13217758677650,13223103409111), powerIntervalFromScaled (311652503230639263/250000000000000000:ℚ) (13792523580668,13798951866999)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (195/256:ℚ) (5524746155803,5539803775555)⟩ ![
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (25898430146070,26012250381751), powerIntervalFromScaled (1277352416051/822319104000:ℚ) (26004988618841,26119771394089)⟩,⟨powerIntervalFromScaled (167486976528287641/200000000000000000:ℚ) (7716931002092,7719825626762), powerIntervalFromScaled (434105509070864069/500000000000000000:ℚ) (8134708928879,8137139429761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25398437312024,25507768490803), powerIntervalFromScaled (3723923287/2418585600:ℚ) (25511923323299,25622269424046)⟩,⟨powerIntervalFromScaled (157487119847367641/200000000000000000:ℚ) (7053227249900,7056791198565), powerIntervalFromScaled (409230410568714069/500000000000000000:ℚ) (7462850799207,7466011809725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29685520678810,29834742646651), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29808952825999,29959368120890)⟩,⟨powerIntervalFromScaled (243228787183087641/200000000000000000:ℚ) (13303591891761,13309096169916), powerIntervalFromScaled (626085345410914069/500000000000000000:ℚ) (13882360577486,13888961405959)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5524746155803,5539803775555), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (1277352416051/822319104000:ℚ) (26004988618841,26119771394089), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26111783034234,26227532517401)⟩,⟨powerIntervalFromScaled (168223575273979519/200000000000000000:ℚ) (7766559782299,7769400950181), powerIntervalFromScaled (872043152496351493/1000000000000000000:ℚ) (8187213617682,8189583561876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3723923287/2418585600:ℚ) (25511923323299,25622269424046), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865)⟩,⟨powerIntervalFromScaled (158362269363139519/200000000000000000:ℚ) (7110556965208,7114066545253), powerIntervalFromScaled (822994700242751493/1000000000000000000:ℚ) (7523319376734,7526418108255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29808952825999,29959368120890), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29932661162633,30084274840841)⟩,⟨powerIntervalFromScaled (244302859417139519/200000000000000000:ℚ) (13389374124405,13395038657793), powerIntervalFromScaled (1257717384840351493/1000000000000000000:ℚ) (13972154155931,13978928286654)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (197/256:ℚ) (5649021773175,5663840127041)⟩ ![
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26111783034234,26227532517401), powerIntervalFromScaled (3016898381/1934868480:ℚ) (26218813468013,26335533833325)⟩,⟨powerIntervalFromScaled (844782716137113471/1000000000000000000:ℚ) (7816043439888,7818830850893), powerIntervalFromScaled (218964289668178379/250000000000000000:ℚ) (8239575610138,8241884677523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865), powerIntervalFromScaled (317832783269/205579776000:ℚ) (25739713966443,25852104305743)⟩,⟨powerIntervalFromScaled (796172630353813471/1000000000000000000:ℚ) (7167842639372,7171297225096), powerIntervalFromScaled (206878551478628379/250000000000000000:ℚ) (7583749233194,7586785023702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29932661162633,30084274840841), powerIntervalFromScaled (341373239077/205579776000:ℚ) (30056645778336,30209462903140)⟩,⟨powerIntervalFromScaled (1226870528977013471/1000000000000000000:ℚ) (13475103158653,13480928645078), powerIntervalFromScaled (315812516413553379/250000000000000000:ℚ) (14061902027351,14068850209351)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5649021773175,5663840127041), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (3016898381/1934868480:ℚ) (26218813468013,26335533833325), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26326079995825,26443775423375)⟩,⟨powerIntervalFromScaled (26513417918296219/31250000000000000:ℚ) (7865379882391,7868113245618), powerIntervalFromScaled (35186120239933137/40000000000000000:ℚ) (8291792734513,8294040614548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317832783269/205579776000:ℚ) (25739713966443,25852104305743), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988)⟩,⟨powerIntervalFromScaled (25016231975889969/31250000000000000:ℚ) (7225082049191,7228481023937), powerIntervalFromScaled (33280772382385137/40000000000000000:ℚ) (7644138079403,7647110276249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (30056645778336,30209462903140), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30180906762589,30334932404267)⟩,⟨powerIntervalFromScaled (19253321944027797/15625000000000000:ℚ) (13560776789159,13566763915710), powerIntervalFromScaled (50750748163501137/40000000000000000:ℚ) (14151601914642,14158724885892)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (199/256:ℚ) (5774795138511,5789358599301)⟩ ![
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26326079995825,26443775423375), powerIntervalFromScaled (429003735933/274106368000:ℚ) (26433582693196,26552257368938)⟩,⟨powerIntervalFromScaled (852057819697925531/1000000000000000000:ℚ) (7914567031872,7917246065568), powerIntervalFromScaled (883430663950059491/1000000000000000000:ℚ) (8343862833571,8346049225256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988), powerIntervalFromScaled (106377362381/68526592000:ℚ) (25968596737008,26083050556739)⟩,⟨powerIntervalFromScaled (804851698953625531/1000000000000000000:ℚ) (7282272986610,7285615742744), powerIntervalFromScaled (836509982730159491/1000000000000000000:ℚ) (7704483641215,7707391601095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30180906762589,30334932404267), powerIntervalFromScaled (342672542951/205579776000:ℚ) (30305444204731,30460683440556)⟩,⟨powerIntervalFromScaled (1237540496374325531/1000000000000000000:ℚ) (13646392822053,13652542265132), powerIntervalFromScaled (1274273271111859491/1000000000000000000:ℚ) (14241251552166,14248550039603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5774795138511,5789358599301), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003735933/274106368000:ℚ) (26433582693196,26552257368938), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26541321635538,26660979751278)⟩,⟨powerIntervalFromScaled (855668026795492673/1000000000000000000:ℚ) (7963602824791,7966227256316), powerIntervalFromScaled (887190102153053041/1000000000000000000:ℚ) (8395783764463,8397908376303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106377362381/68526592000:ℚ) (25968596737008,26083050556739), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965)⟩,⟨powerIntervalFromScaled (809169431176692673/1000000000000000000:ℚ) (7339413258529,7342699197414), powerIntervalFromScaled (840986197121753041/1000000000000000000:ℚ) (7764783659348,7767626748277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (30305444204731,30460683440556), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30430258193963,30586716108186)⟩,⟨powerIntervalFromScaled (1242854177948992673/1000000000000000000:ℚ) (13731949074840,13738261500185), powerIntervalFromScaled (1279763737843853041/1000000000000000000:ℚ) (14330848685633,14338323405182)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (201/256:ℚ) (5902068977528,5916361739633)⟩ ![
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26541321635538,26660979751278), powerIntervalFromScaled (1291840603673/822319104000:ℚ) (26649296898143,26769942651530)⟩,⟨powerIntervalFromScaled (859259966537126223/1000000000000000000:ℚ) (8012485211907,8015054777690), powerIntervalFromScaled (890931290378672461/1000000000000000000:ℚ) (8447553398599,8449615948565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965), powerIntervalFromScaled (320431391017/205579776000:ℚ) (26198572392698,26315108993462)⟩,⟨powerIntervalFromScaled (813472593678926223/1000000000000000000:ℚ) (7396500686642,7399729218615), powerIntervalFromScaled (845447924571872461/1000000000000000000:ℚ) (7825035889203,7827813482497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30430258193963,30586716108186), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30555348819344,30713030503192)⟩,⟨powerIntervalFromScaled (1248153622379626223/1000000000000000000:ℚ) (13817443376305,13823919439018), powerIntervalFromScaled (1285240075544872461/1000000000000000000:ℚ) (14420391072021,14428042728625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5902068977528,5916361739633), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (1291840603673/822319104000:ℚ) (26649296898143,26769942651530), powerIntervalFromScaled (43141843387/27410636800:ℚ) (26757508556188,26879146150708)⟩,⟨powerIntervalFromScaled (862833610917386591/1000000000000000000:ℚ) (8061212158144,8063726603646), powerIntervalFromScaled (111831774817993121/125000000000000000:ℚ) (8499169621550,8501169837039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (26198572392698,26315108993462), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860)⟩,⟨powerIntervalFromScaled (817761160372886591/1000000000000000000:ℚ) (7453533107257,7456703651605), powerIntervalFromScaled (106236892132393121/125000000000000000:ℚ) (7885238100718,7887949582965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30555348819344,30713030503192), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30680716169792,30839626721456)⟩,⟨powerIntervalFromScaled (1253438803037486591/1000000000000000000:ℚ) (13902873566414,13909513910981), powerIntervalFromScaled (161337781952343121/125000000000000000:ℚ) (14509876479471,14517705767107)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (203/256:ℚ) (6030845993570,6044852074177)⟩ ![
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (26757508556188,26879146150708), powerIntervalFromScaled (1296669999547/822319104000:ℚ) (26865956684732,26988590329701)⟩,⟨powerIntervalFromScaled (866388932065933887/1000000000000000000:ℚ) (8109781642490,8112240722165), powerIntervalFromScaled (35934351868378803/40000000000000000:ℚ) (8550630332925,8552567950724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860), powerIntervalFromScaled (321730694891/205579776000:ℚ) (26429641688660,26548280429617)⟩,⟨powerIntervalFromScaled (822035105301933887/1000000000000000000:ℚ) (7510508371137,7513620356070), powerIntervalFromScaled (34173112268042803/40000000000000000:ℚ) (7945388078183,7948032843224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30680716169792,30839626721456), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30806360334088,30966504858714)⟩,⟨powerIntervalFromScaled (1258709693426333887/1000000000000000000:ℚ) (13988237496219,13995042756538), powerIntervalFromScaled (51846009984430803/40000000000000000:ℚ) (14599302687200,14607310288906)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6030845993570,6044852074177), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (1296669999547/822319104000:ℚ) (26865956684732,26988590329701), powerIntervalFromScaled (324771174371/205579776000:ℚ) (26974641358718,27098275269273)⟩,⟨powerIntervalFromScaled (173985180449129831/200000000000000000:ℚ) (8158191657879,8160595135132), powerIntervalFromScaled (90204505507840467/100000000000000000:ℚ) (8601933446266,8603808212510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (26429641688660,26548280429617), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025)⟩,⟨powerIntervalFromScaled (165258880527689831/200000000000000000:ℚ) (7567424343334,7570477205963), powerIntervalFromScaled (85874590575360467/100000000000000000:ℚ) (8005483620100,8008061071002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30806360334088,30966504858714), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30932281400872,31093665010553)⟩,⟨powerIntervalFromScaled (252793253436249831/200000000000000000:ℚ) (14073533027766,14080503827174), powerIntervalFromScaled (130158402920640467/100000000000000000:ℚ) (14688667485403,14696854073302)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (205/256:ℚ) (6161128868013,6174832108293)⟩ ![
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (26974641358718,27098275269273), powerIntervalFromScaled (433833131807/274106368000:ℚ) (27083562652974,27208201050066)⟩,⟨powerIntervalFromScaled (873444493851706683/1000000000000000000:ℚ) (8206440211085,8208787858235), powerIntervalFromScaled (905712943994845943/1000000000000000000:ℚ) (8653076888939,8654888559076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26661805377507,26782565676208)⟩,⟨powerIntervalFromScaled (830539026683206683/1000000000000000000:ℚ) (7624278903035,7627272089347), powerIntervalFromScaled (863149406609045943/1000000000000000000:ℚ) (8065522539015,8068032088050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30932281400872,31093665010553), powerIntervalFromScaled (346570454573/205579776000:ℚ) (31058479458649,31221107272412)⟩,⟨powerIntervalFromScaled (1269208498067106683/1000000000000000000:ℚ) (14158758034006,14165894985300), powerIntervalFromScaled (1307003566229445943/1000000000000000000:ℚ) (14777968675164,14786334910489)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6161128868013,6174832108293), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (433833131807/274106368000:ℚ) (27083562652974,27208201050066), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27192720642211,27318367752599)⟩,⟨powerIntervalFromScaled (438472339705104003/500000000000000000:ℚ) (8254525322616,8256816920855), powerIntervalFromScaled (909362433942942003/1000000000000000000:ℚ) (8704058602034,8705806940783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26661805377507,26782565676208), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26778297853763,26900126231123)⟩,⟨powerIntervalFromScaled (417384475931754003/500000000000000000:ℚ) (7681069943400,7684002908232), powerIntervalFromScaled (867538281795342003/1000000000000000000:ℚ) (8125502661377,8127943729995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (31058479458649,31221107272412), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31184954595783,31348831739585)⟩,⟨powerIntervalFromScaled (637218179988854003/500000000000000000:ℚ) (14243910398701,14251214104168), powerIntervalFromScaled (1312408832641542003/1000000000000000000:ℚ) (14867204068375,14875750601490)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (207/256:ℚ) (6292920260657,6306304326936)⟩ ![
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27192720642211,27318367752599), powerIntervalFromScaled (261265758259/164463820800:ℚ) (27302115401029,27428775457269)⟩,⟨powerIntervalFromScaled (110053303947106777/125000000000000000:ℚ) (8302445026607,8304680365958), powerIntervalFromScaled (182598699109014961/200000000000000000:ℚ) (8754876540259,8756561321569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26778297853763,26900126231123), powerIntervalFromScaled (324329302639/205579776000:ℚ) (26895064209329,27017965541560)⟩,⟨powerIntervalFromScaled (104873019091506777/125000000000000000:ℚ) (7737795371415,7740667578426), powerIntervalFromScaled (174382500794834961/200000000000000000:ℚ) (8185421827375,8187793846183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31184954595783,31348831739585), powerIntervalFromScaled (115956586149/68526592000:ℚ) (31311706900501,31476838507219)⟩,⟨powerIntervalFromScaled (159956228366756777/125000000000000000:ℚ) (14328988016338,14336459067777), powerIntervalFromScaled (263559960108014961/200000000000000000:ℚ) (14956371487637,14965098958064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6292920260657,6306304326936), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (261265758259/164463820800:ℚ) (27302115401029,27428775457269), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27411747003908,27539424244350)⟩,⟨powerIntervalFromScaled (176777944627215993/200000000000000000:ℚ) (8350197370723,8352376250001), powerIntervalFromScaled (916606099560970767/1000000000000000000:ℚ) (8805528671838,8807149678855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (26895064209329,27017965541560), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143)⟩,⟨powerIntervalFromScaled (168636920793215993/200000000000000000:ℚ) (7794453107740,7797264029392), powerIntervalFromScaled (876272045940270767/1000000000000000000:ℚ) (8245277890806,8247580299542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (31311706900501,31476838507219), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31438736460894,31605127670313)⟩,⟨powerIntervalFromScaled (256969774616655993/200000000000000000:ℚ) (14413988792035,14421627770783), powerIntervalFromScaled (1323176442157270767/1000000000000000000:ℚ) (15045468766184,15054377802625)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (209/256:ℚ) (6426222810106,6439271195021)⟩ ![
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27411747003908,27539424244350), powerIntervalFromScaled (1311158187169/822319104000:ℚ) (27521615525217,27650314193995)⟩,⟨powerIntervalFromScaled (887334526999476851/1000000000000000000:ℚ) (8397780416054,8399902642827), powerIntervalFromScaled (184040043377241847/200000000000000000:ℚ) (8856012978417,8857570003438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143), powerIntervalFromScaled (325628606513/205579776000:ℚ) (27129418931720,27254480831332)⟩,⟨powerIntervalFromScaled (847370280366276851/1000000000000000000:ℚ) (7851041086572,7853790204100), powerIntervalFromScaled (176123376123981847/200000000000000000:ℚ) (8305068718929,8307300966438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31438736460894,31605127670313), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31566043364918,31733699323725)⟩,⟨powerIntervalFromScaled (1290033472698076851/1000000000000000000:ℚ) (14498910641472,14506718118431), powerIntervalFromScaled (265707745971841847/200000000000000000:ℚ) (15134493747796,15143584968161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6426222810106,6439271195021), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (1311158187169/822319104000:ℚ) (27521615525217,27650314193995), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27631721039212,27761445386236)⟩,⟨powerIntervalFromScaled (890760816204550807/1000000000000000000:ℚ) (8445192237014,8447257627562), powerIntervalFromScaled (461887909275378243/500000000000000000:ℚ) (8906327454961,8907820299397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (27129418931720,27254480831332), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423)⟩,⟨powerIntervalFromScaled (851541156854850807/1000000000000000000:ℚ) (7907557255488,7910244058876), powerIntervalFromScaled (442473490534728243/500000000000000000:ℚ) (8364792192320,8366953736528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31566043364918,31733699323725), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31693627700389,31862553562163)⟩,⟨powerIntervalFromScaled (1295203600174650807/1000000000000000000:ℚ) (14583751490789,14591728026451), powerIntervalFromScaled (666943318071728243/500000000000000000:ℚ) (15223444286705,15232718298133)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (211/256:ℚ) (6561039134142,6573735157773)⟩ ![
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27631721039212,27761445386236), powerIntervalFromScaled (438662527681/274106368000:ℚ) (27742063620033,27872817900985)⟩,⟨powerIntervalFromScaled (894168563914296563/1000000000000000000:ℚ) (8492430921259,8494439300531), powerIntervalFromScaled (927332875718501883/1000000000000000000:ℚ) (8956470109669,8957898584006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423), powerIntervalFromScaled (108975970129/68526592000:ℚ) (27364870289789,27492112348545)⟩,⟨powerIntervalFromScaled (855697208475296563/1000000000000000000:ℚ) (7963999575322,7966623563275), powerIntervalFromScaled (889262320474501883/1000000000000000000:ℚ) (8424446204740,8426536512632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31693627700389,31862553562163), powerIntervalFromScaled (70093673239/41115955200:ℚ) (31821489554992,31991690480195)⟩,⟨powerIntervalFromScaled (1300359230031996563/1000000000000000000:ℚ) (14668509276513,14676655420986), powerIntervalFromScaled (1339220133639501883/1000000000000000000:ℚ) (15312318247539,15321775646423)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6561039134142,6573735157773), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (438662527681/274106368000:ℚ) (27742063620033,27872817900985), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27852643341709,27984431818031)⟩,⟨powerIntervalFromScaled (897557743414980573/1000000000000000000:ℚ) (8539494569573,8541445771149), powerIntervalFromScaled (465435679842520401/500000000000000000:ℚ) (9006438963871,9007802887627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (27364870289789,27492112348545), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668)⟩,⟨powerIntervalFromScaled (859838410390580573/1000000000000000000:ℚ) (8020366020016,8022926699937), powerIntervalFromScaled (446781436074370401/500000000000000000:ℚ) (8484028663008,8486047210599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (31821489554992,31991690480195), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31949629016273,32121110172243)⟩,⟨powerIntervalFromScaled (1305500336910880573/1000000000000000000:ℚ) (14753181945477,14761498238510), powerIntervalFromScaled (672269597553120401/500000000000000000:ℚ) (15401113505218,15410754877231)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (213/256:ℚ) (6697371830086,6709698641071)⟩ ![
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27852643341709,27984431818031), powerIntervalFromScaled (1320816978917/822319104000:ℚ) (27963460278155,28096287217045)⟩,⟨powerIntervalFromScaled (900928328115964401/1000000000000000000:ℚ) (8586381295793,8588275161841), powerIntervalFromScaled (934391241876934173/1000000000000000000:ℚ) (9056232051940,9057531253629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668), powerIntervalFromScaled (328227214261/205579776000:ℚ) (27601419026185,27730860893595)⟩,⟨powerIntervalFromScaled (863964737882764401/1000000000000000000:ℚ) (8076654576497,8079151464460), powerIntervalFromScaled (897848609531934173/1000000000000000000:ℚ) (8543537486852,8545483759168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31949629016273,32121110172243), powerIntervalFromScaled (117255890023/68526592000:ℚ) (32078046171647,32250812732585)⟩,⟨powerIntervalFromScaled (1310626895572364401/1000000000000000000:ℚ) (14837767454735,14846254425745), powerIntervalFromScaled (1349843793430934173/1000000000000000000:ℚ) (15489827944880,15499653865000)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6697371830086,6709698641071), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (1320816978917/822319104000:ℚ) (27963460278155,28096287217045), powerIntervalFromScaled (12972859577/8061952000:ℚ) (28074514503175,28208384177579)⟩,⟨powerIntervalFromScaled (180856058309565191/200000000000000000:ℚ) (8633089226706,8634925607943), powerIntervalFromScaled (468946246925465933/500000000000000000:ℚ) (9105847421210,9107081738298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (27601419026185,27730860893595), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970)⟩,⟨powerIntervalFromScaled (173615233270165191/200000000000000000:ℚ) (8132863244535,8135295865258), powerIntervalFromScaled (451059753095015933/500000000000000000:ℚ) (8602970608804,8604844099849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117255890023/68526592000:ℚ) (32078046171647,32250812732585), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32206741108391,32380798255358)⟩,⟨powerIntervalFromScaled (263147776179405191/200000000000000000:ℚ) (14922263771489,14930921939587), powerIntervalFromScaled (677566950814415933/500000000000000000:ℚ) (15578459461817,15588470494350)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (215/256:ℚ) (6835223475145,6847164051783)⟩ ![
    ⟨⟨powerIntervalFromScaled (12972859577/8061952000:ℚ) (28074514503175,28208384177579), powerIntervalFromScaled (1325646374791/822319104000:ℚ) (28185806090460,28320722779065)⟩,⟨powerIntervalFromScaled (907613607361982873/1000000000000000000:ℚ) (8679616501970,8681395257619), powerIntervalFromScaled (941375087292068387/1000000000000000000:ℚ) (9155283131881,9156452410748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970), powerIntervalFromScaled (65905303627/41115955200:ℚ) (27839065881108,27970727264274)⟩,⟨powerIntervalFromScaled (872172671310782873/1000000000000000000:ℚ) (8188990036628,8191357923446), powerIntervalFromScaled (906375535812968387/1000000000000000000:ℚ) (8662325974056,8664126186794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32206741108391,32380798255358), powerIntervalFromScaled (353066973943/205579776000:ℚ) (32335713913652,32511066834554)⟩,⟨powerIntervalFromScaled (1320836267883582873/1000000000000000000:ℚ) (15006668873007,15015498747024), powerIntervalFromScaled (1360409492840968387/1000000000000000000:ℚ) (15667005961380,15677202659988)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6835223475145,6847164051783), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1325646374791/822319104000:ℚ) (28185806090460,28320722779065), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28297335113590,28433303100815)⟩,⟨powerIntervalFromScaled (910928249328688219/1000000000000000000:ℚ) (8725961274015,8727682271765), powerIntervalFromScaled (188967798802574699/200000000000000000:ℚ) (9204537256935,9205641352831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (27839065881108,27970727264274), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826)⟩,⟨powerIntervalFromScaled (876254228393488219/1000000000000000000:ℚ) (8245032977861,8247335672703), powerIntervalFromScaled (182123334442794699/200000000000000000:ℚ) (8721601540347,8723327986671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (353066973943/205579776000:ℚ) (32335713913652,32511066834554), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32464964674442,32641618564026)⟩,⟨powerIntervalFromScaled (1325919031647888219/1000000000000000000:ℚ) (15090980746549,15099982825060), powerIntervalFromScaled (273134108066794699/200000000000000000:ℚ) (15755465358922,15765848266645)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28297335113590,28433303100815), powerIntervalFromScaled (666445234301/411159552000:ℚ) (28521105761148,28659189221771)⟩,⟨powerIntervalFromScaled (906324754149052663/1000000000000000000:ℚ) (8661617005137,8663418096622), powerIntervalFromScaled (959590585926680667/1000000000000000000:ℚ) (9415224269022,9416045267125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157)⟩,⟨powerIntervalFromScaled (872421376156652663/1000000000000000000:ℚ) (8192401495788,8194765430032), powerIntervalFromScaled (926934111965280667/1000000000000000000:ℚ) (8950844450824,8952280167288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32464964674442,32641618564026), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32724300409993,32903571848495)⟩,⟨powerIntervalFromScaled (1323087710234252663/1000000000000000000:ℚ) (15043997023778,15052903054807), powerIntervalFromScaled (1384028848599080667/1000000000000000000:ℚ) (16065365882299,16076406800970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (666445234301/411159552000:ℚ) (28521105761148,28659189221771), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28745827032273,28886043172593)⟩,⟨powerIntervalFromScaled (36511015246001123/40000000000000000:ℚ) (8751821321640,8753509936148), powerIntervalFromScaled (966473113223994017/1000000000000000000:ℚ) (9514035968877,9514721838412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325)⟩,⟨powerIntervalFromScaled (35216979197209123/40000000000000000:ℚ) (8302418141397,8304653512424), powerIntervalFromScaled (935397684997194017/1000000000000000000:ℚ) (9070485347695,9071765949729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32724300409993,32903571848495), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32984749008493,33166658856756)⟩,⟨powerIntervalFromScaled (53323793841381123/40000000000000000:ℚ) (15210264282115,15219511161237), powerIntervalFromScaled (1394534681640294017/1000000000000000000:ℚ) (16243563140695,16254986367261)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28745827032273,28886043172593), powerIntervalFromScaled (26850985207/16446382080:ℚ) (28971499511625,29113865583549)⟩,⟨powerIntervalFromScaled (45957538302317717/50000000000000000:ℚ) (8841262592631,8842838354875), powerIntervalFromScaled (486640239629714189/500000000000000000:ℚ) (9612088094657,9612638408369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154)⟩,⟨powerIntervalFromScaled (44418363754357717/50000000000000000:ℚ) (8412062365402,8414167511913), powerIntervalFromScaled (471900655259964189/500000000000000000:ℚ) (9189773440005,9190897114421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32984749008493,33166658856756), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33246311161288,33430880334556)⟩,⟨powerIntervalFromScaled (67152148183417717/50000000000000000:ℚ) (15376119424192,15385708936101), powerIntervalFromScaled (702490977180064189/500000000000000000:ℚ) (16421378848588,16433186394448)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (26850985207/16446382080:ℚ) (28971499511625,29113865583549), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29198123782117,29342657083047)⟩,⟨powerIntervalFromScaled (925450705090733433/1000000000000000000:ℚ) (8929926711677,8931389311500), powerIntervalFromScaled (980012463884376241/1000000000000000000:ℚ) (9709365754549,9709780154782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945)⟩,⟨powerIntervalFromScaled (896249572591933433/1000000000000000000:ℚ) (8521319007667,8523292335306), powerIntervalFromScaled (952144784174176241/1000000000000000000:ℚ) (9308692915956,9309657920273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33246311161288,33430880334556), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33508987557637,33696237025419)⟩,⟨powerIntervalFromScaled (1352931870057033433/1000000000000000000:ℚ) (15541546870995,15551480720077), powerIntervalFromScaled (1415370458121576241/1000000000000000000:ℚ) (16598796739678,16610990532023)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29198123782117,29342657083047), powerIntervalFromScaled (225368008683/137053184000:ℚ) (29425700424924,29572418297642)⟩,⟨powerIntervalFromScaled (232918749078666179/250000000000000000:ℚ) (9017799767729,9019148959433), powerIntervalFromScaled (7708350381772121/7812500000000000:ℚ) (9805854251316,9806132449350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498)⟩,⟨powerIntervalFromScaled (226017796281491179/250000000000000000:ℚ) (8630173096432,8632013077346), powerIntervalFromScaled (7503342995722121/7812500000000000:ℚ) (9427228150397,9428032812414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33508987557637,33696237025419), powerIntervalFromScaled (1440852581/822319104:ℚ) (33772778884720,33962729670656)⟩,⟨powerIntervalFromScaled (340690343466666179/250000000000000000:ℚ) (15706531195038,15716811005797), powerIntervalFromScaled (22276562283878617/15625000000000000:ℚ) (16775800699021,16788382581244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (225368008683/137053184000:ℚ) (29425700424924,29572418297642), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29654230019494,29803149852051)⟩,⟨powerIntervalFromScaled (468911719748659271/500000000000000000:ℚ) (9104868042783,9106103644442), powerIntervalFromScaled (49662470892907827/50000000000000000:ℚ) (9901539080003,9901680855387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123)⟩,⟨powerIntervalFromScaled (455915963528459271/500000000000000000:ℚ) (8738609844943,8740315017340), powerIntervalFromScaled (48432523383267827/50000000000000000:ℚ) (9545363701544,9546006418916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33772778884720,33962729670656), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34037685827657,34230359009379)⟩,⟨powerIntervalFromScaled (686265642738459271/500000000000000000:ℚ) (15871057118242,15881684435732), powerIntervalFromScaled (71798516679547827/50000000000000000:ℚ) (16952374760955,16965346493063)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29654230019494,29803149852051), powerIntervalFromScaled (680933421923/411159552000:ℚ) (29883713143559,30034852369165)⟩,⟨powerIntervalFromScaled (471947918068150697/500000000000000000:ℚ) (9191118009632,9192239902412), powerIntervalFromScaled (499876978180733289/500000000000000000:ℚ) (9996405925737,9996411125620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665)⟩,⟨powerIntervalFromScaled (459765807205200697/500000000000000000:ℚ) (8846614648235,8848183615940), powerIntervalFromScaled (488406138955733289/500000000000000000:ℚ) (9663084307874,9663563547682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34037685827657,34230359009379), powerIntervalFromScaled (181405876499/102789888000:ℚ) (34303709069521,34499125778519)⟩,⟨powerIntervalFromScaled (691120708476300697/500000000000000000:ℚ) (16035109509917,16046085800170), powerIntervalFromScaled (723090648648433289/500000000000000000:ℚ) (17128503107105,17141866366134)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (680933421923/411159552000:ℚ) (29883713143559,30034852369165), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30114150373149,30267526470058)⟩,⟨powerIntervalFromScaled (118736498677189859/125000000000000000:ℚ) (9276536329694,9277544457165), powerIntervalFromScaled (1006182251699375457/1000000000000000000:ℚ) (10090309200047,10090440661599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516)⟩,⟨powerIntervalFromScaled (115896258104977359/125000000000000000:ℚ) (8954173080009,8955604512017), powerIntervalFromScaled (984913137045175457/1000000000000000000:ℚ) (9780374885094,9780689183411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (34303709069521,34499125778519), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34570849291348,34769030712838)⟩,⟨powerIntervalFromScaled (173986447751714859/125000000000000000:ℚ) (16198673384762,16210000035226), powerIntervalFromScaled (1456332675977375457/1000000000000000000:ℚ) (17304170064433,17317926444862)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30114150373149,30267526470058), powerIntervalFromScaled (685762817797/411159552000:ℚ) (30345542282599,30501172774001)⟩,⟨powerIntervalFromScaled (955811704187932367/1000000000000000000:ℚ) (9361109850943,9362004218386), powerIntervalFromScaled (31641690405737339/31250000000000000:ℚ) (10183361203903,10183629346568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632)⟩,⟨powerIntervalFromScaled (934747097600132367/1000000000000000000:ℚ) (9061270889664,9062563519688), powerIntervalFromScaled (15514888275729607/15625000000000000:ℚ) (9897220523245,9897368484700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34570849291348,34769030712838), powerIntervalFromScaled (60901726791/34263296000:ℚ) (34839107172154,35040074544943)⟩,⟨powerIntervalFromScaled (1401481596007832367/1000000000000000000:ℚ) (16361733900962,16373412220934), powerIntervalFromScaled (45825758439931089/31250000000000000:ℚ) (17479360103345,17493511117520)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (685762817797/411159552000:ℚ) (30345542282599,30501172774001), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30577889444563,30735791898475)⟩,⟨powerIntervalFromScaled (961654786926939121/1000000000000000000:ℚ) (9444825605895,9445606279611), powerIntervalFromScaled (101880927108556107/100000000000000000:ℚ) (10275553445685,10275958223582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556)⟩,⟨powerIntervalFromScaled (942262533519139121/1000000000000000000:ℚ) (9167893999406,9169046625423), powerIntervalFromScaled (100093122199366107/100000000000000000:ℚ) (10013586781255,10013606483923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (34839107172154,35040074544943), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35108483388948,35312258005301)⟩,⟨powerIntervalFromScaled (1411011275882439121/1000000000000000000:ℚ) (16524276358322,16536307579387), powerIntervalFromScaled (147645588176816107/100000000000000000:ℚ) (17654057835881,17668604914429)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30577889444563,30735791898475), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31045451808306,31207951070043)⟩,⟨powerIntervalFromScaled (189955998337190717/200000000000000000:ℚ) (9274938580599,9275948846513), powerIntervalFromScaled (8192689372599503/7812500000000000:ℚ) (10717727820085,10718804431960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995)⟩,⟨powerIntervalFromScaled (186415028187670717/200000000000000000:ℚ) (9023458193653,9024800040109), powerIntervalFromScaled (8079989134280753/7812500000000000:ℚ) (10503342096585,10504089597918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35108483388948,35312258005301), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35650593528564,35860046722022)⟩,⟨powerIntervalFromScaled (280567877224890717/200000000000000000:ℚ) (16384862092301,16396590484061), powerIntervalFromScaled (47308556402832387/31250000000000000:ℚ) (18310475251043,18326532762848)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31045451808306,31207951070043), powerIntervalFromScaled (116306051247/68526592000:ℚ) (31516842012377,31684008889197)⟩,⟨powerIntervalFromScaled (480367674469843219/500000000000000000:ℚ) (9431636935490,9432435592042), powerIntervalFromScaled (1061024415385864937/1000000000000000000:ℚ) (10902497846680,10903863103709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437)⟩,⟨powerIntervalFromScaled (473225254410643219/500000000000000000:ℚ) (9227480170559,9228553773621), powerIntervalFromScaled (1050112678509864937/1000000000000000000:ℚ) (10739328855688,10740438975264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35650593528564,35860046722022), powerIntervalFromScaled (92976720029/51394944000:ℚ) (36197185086589,36412402664443)⟩,⟨powerIntervalFromScaled (710624760482743219/500000000000000000:ℚ) (16699466364652,16711880545776), powerIntervalFromScaled (1533863792910464937/1000000000000000000:ℚ) (18664230826934,18681116593655)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (116306051247/68526592000:ℚ) (31516842012377,31684008889197), powerIntervalFromScaled (10333319167/6046464000:ℚ) (31992064578545,32163970232424)⟩,⟨powerIntervalFromScaled (971380177007029311/1000000000000000000:ℚ) (9584684568541,9585272913445), powerIntervalFromScaled (1073074905465850761/1000000000000000000:ℚ) (11083591609668,11085244179796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856)⟩,⟨powerIntervalFromScaled (960575715469629311/1000000000000000000:ℚ) (9429347701640,9430149476863), powerIntervalFromScaled (1065738658309050761/1000000000000000000:ℚ) (10973231356658,10974708319811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (36197185086589,36412402664443), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36748263408105,36969331600632)⟩,⟨powerIntervalFromScaled (1439414484428229311/1000000000000000000:ℚ) (17011718732493,17024822088585), powerIntervalFromScaled (1553611042286650761/1000000000000000000:ℚ) (19015773520159,19033492009868)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (31992064578545,32163970232424), powerIntervalFromScaled (70749509923/41115955200:ℚ) (32471124002680,32647839948618)⟩,⟨powerIntervalFromScaled (61357063051585261/62500000000000000:ℚ) (9733987591786,9734367367207), powerIntervalFromScaled (1084814108837257823/1000000000000000000:ℚ) (11260906793493,11262844843717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106)⟩,⟨powerIntervalFromScaled (60903087879666511/62500000000000000:ℚ) (9628956992960,9629483839500), powerIntervalFromScaled (1081115067586057823/1000000000000000000:ℚ) (11204939043537,11206786544098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36748263408105,36969331600632), powerIntervalFromScaled (31425341301/17131648000:ℚ) (37303833807285,37530839265699)⟩,⟨powerIntervalFromScaled (91083305736335261/62500000000000000:ℚ) (17321509019349,17335304343136), powerIntervalFromScaled (1573114040545357823/1000000000000000000:ℚ) (19364985811263,19383540851388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (70749509923/41115955200:ℚ) (32471124002680,32647839948618), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (495866200133887231/500000000000000000:ℚ) (9879454882300,9879628263306), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (494035123934687231/500000000000000000:ℚ) (9826206735206,9826456028208), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (37303833807285,37530839265699), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (737501690364137231/500000000000000000:ℚ) (17628729122594,17643218621158), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T12Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T12Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T12Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T12Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T12Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T12Pack4Fast.wy smallRowParametersB7T12Pack4Fast.wz smallRowParametersB7T12Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T13Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(7054351273129/8000000000000:ℚ),(4214255273129/8000000000000:ℚ),(-1901/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35516299658941299/40000000000000000:ℚ) (8405703038502,8407815794677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (559686231/2141456000:ℚ) (536504438018,543752121207)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129), powerIntervalFromScaled (7463809213/25697472000:ℚ) (675293981669,683694644415)⟩,⟨powerIntervalFromScaled (404367892388570029/500000000000000000:ℚ) (7333668080230,7336959760977), powerIntervalFromScaled (14062875101240243/15625000000000000:ℚ) (8573793725662,8575703020867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059)⟩,⟨powerIntervalFromScaled (368237801406370029/500000000000000000:ℚ) (6396479627990,6400616909864), powerIntervalFromScaled (26312973698158611/31250000000000000:ℚ) (7778665959111,7781494017371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (536504438018,543752121207), powerIntervalFromScaled (663312269/2055797760:ℚ) (849274450794,858935757377)⟩,⟨powerIntervalFromScaled (395605836740470029/500000000000000000:ℚ) (7102691573381,7106208652240), powerIntervalFromScaled (13875558172002743/15625000000000000:ℚ) (8407476472958,8409587107714)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (675293981669,683694644415), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787)⟩,⟨powerIntervalFromScaled (838825616119236277/1000000000000000000:ℚ) (7735659507019,7738534012644), powerIntervalFromScaled (463622204533714671/500000000000000000:ℚ) (8955221948138,8956652029722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479)⟩,⟨powerIntervalFromScaled (752362218350036277/1000000000000000000:ℚ) (6599041891916,6603012295281), powerIntervalFromScaled (427704844422464671/500000000000000000:ℚ) (7960090765724,7962719122527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (849274450794,858935757377), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1240856131800,1252791137073)⟩,⟨powerIntervalFromScaled (814863025990636277/1000000000000000000:ℚ) (7414976506167,7418186322256), powerIntervalFromScaled (454923181077464671/500000000000000000:ℚ) (8710825950044,8712565849639)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210)⟩,⟨powerIntervalFromScaled (6820592204814221/7812500000000000:ℚ) (8200831437006,8203185595374), powerIntervalFromScaled (229371477143342929/250000000000000000:ℚ) (8817878378748,8819483772747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438)⟩,⟨powerIntervalFromScaled (3044283621458673/3906250000000000:ℚ) (6947503885223,6951166325839), powerIntervalFromScaled (207850220445717929/250000000000000000:ℚ) (7635839395195,7638820372129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1240856131800,1252791137073), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1467001233564,1479974363269)⟩,⟨powerIntervalFromScaled (26420821112822509/31250000000000000:ℚ) (7825284009231,7828061331423), powerIntervalFromScaled (223413369074942929/250000000000000000:ℚ) (8485285372171,8487302399672)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356)⟩,⟨powerIntervalFromScaled (437614056756970643/500000000000000000:ℚ) (8230932281471,8233251430940), powerIntervalFromScaled (919108188988679289/1000000000000000000:ℚ) (8840664321462,8842240842931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798)⟩,⟨powerIntervalFromScaled (387105228084870643/500000000000000000:ℚ) (6880848513670,6884571857196), powerIntervalFromScaled (825755396791979289/1000000000000000000:ℚ) (7560214248240,7563274634789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1467001233564,1479974363269), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1713766671093,1727689427389)⟩,⟨powerIntervalFromScaled (421894877555320643/500000000000000000:ℚ) (7802626421503,7805428453036), powerIntervalFromScaled (891666984482879289/1000000000000000000:ℚ) (8457745556644,8459795834051)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825)⟩,⟨powerIntervalFromScaled (873274915981978597/1000000000000000000:ℚ) (8204112823181,8206463172865), powerIntervalFromScaled (916635709596964339/1000000000000000000:ℚ) (8805944213324,8807564695403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913)⟩,⟨powerIntervalFromScaled (764860477873178597/1000000000000000000:ℚ) (6759794200052,6763625757140), powerIntervalFromScaled (815927213877464339/1000000000000000000:ℚ) (7429127066653,7432322503304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1713766671093,1727689427389), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1981419046070,1996186951796)⟩,⟨powerIntervalFromScaled (837703386884878597/1000000000000000000:ℚ) (7720545736005,7723436482669), powerIntervalFromScaled (885321000118964339/1000000000000000000:ℚ) (8369957229388,8372112629978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568)⟩,⟨powerIntervalFromScaled (867192411498824383/1000000000000000000:ℚ) (8120770773082,8123217267498), powerIntervalFromScaled (455043828988485033/500000000000000000:ℚ) (8714200898468,8715936586528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815)⟩,⟨powerIntervalFromScaled (751306744074124383/1000000000000000000:ℚ) (6585522391385,6589504215718), powerIntervalFromScaled (400970044843985033/500000000000000000:ℚ) (7243820775189,7247201401627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1981419046070,1996186951796), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2270210292394,2285703606664)⟩,⟨powerIntervalFromScaled (827221024789224383/1000000000000000000:ℚ) (7579824514040,7582864413553), powerIntervalFromScaled (437316044420435033/500000000000000000:ℚ) (8222745308123,8225073995258)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396)⟩,⟨powerIntervalFromScaled (207179862606073149/250000000000000000:ℚ) (7599890175265,7602909036075), powerIntervalFromScaled (911203894062192897/1000000000000000000:ℚ) (8729818797831,8731534972018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3726346679999,3743258742041)⟩,⟨powerIntervalFromScaled (174420380089948149/250000000000000000:ℚ) (5910304491544,5914803868756), powerIntervalFromScaled (795537955092592897/1000000000000000000:ℚ) (7159497136161,7162959774893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2270210292394,2285703606664), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2912153596473,2928680597533)⟩,⟨powerIntervalFromScaled (194784833702648149/250000000000000000:ℚ) (6944935004211,6948599809197), powerIntervalFromScaled (871337590358292897/1000000000000000000:ℚ) (8177538595746,8179919735371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383)⟩,⟨powerIntervalFromScaled (792316194120358733/1000000000000000000:ℚ) (7117180735442,7120683990670), powerIntervalFromScaled (873863020561515971/1000000000000000000:ℚ) (8212185212613,8214526184656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3726346679999,3743258742041), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553)⟩,⟨powerIntervalFromScaled (645865725103358733/1000000000000000000:ℚ) (5280197677039,5285079462457), powerIntervalFromScaled (742936701118215971/1000000000000000000:ℚ) (6478621418605,6482692130590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2912153596473,2928680597533), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3641375992950,3658289479498)⟩,⟨powerIntervalFromScaled (732034538608858733/1000000000000000000:ℚ) (6340211206023,6344393210258), powerIntervalFromScaled (824356009470815971/1000000000000000000:ℚ) (7541505252412,7544585115894)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (411903806470012769/500000000000000000:ℚ) (7534177498529,7537264972268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (338671616031012769/500000000000000000:ℚ) (5660313673615,5664977008246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3641375992950,3658289479498), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280)⟩,⟨powerIntervalFromScaled (576978279994270289/1000000000000000000:ℚ) (4478109428146,4483318431845), powerIntervalFromScaled (381776200352612769/500000000000000000:ℚ) (6742912626581,6746759026794)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661)⟩,⟨powerIntervalFromScaled (2826364249339/10000000000000:ℚ) (1578839084448,1583061970119), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373)⟩,⟨powerIntervalFromScaled (387518324627/10000000000000:ℚ) (86643437502,87240848062), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280), powerIntervalFromScaled (4269709643/4282912000:ℚ) (9932922265743,9933228932215)⟩,⟨powerIntervalFromScaled (268734213557/2000000000000:ℚ) (532825075698,535090639738), powerIntervalFromScaled (161642064486101851/250000000000000000:ℚ) (5288590014054,5293467393554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (266938269960929971/500000000000000000:ℚ) (3997951637733,4003259087559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251656720045235033/500000000000000000:ℚ) (3668064192964,3673391443143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/4282912000:ℚ) (9932922265743,9933228932215), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (210807755996935033/500000000000000000:ℚ) (2831829353300,2837004121622)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16845540032465,16886072419192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12482536257905299/40000000000000000:ℚ) (1824630925798,1829128218949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569)⟩,⟨powerIntervalFromScaled (147518178328718643/1000000000000000000:ℚ) (610695967895,613171593906), powerIntervalFromScaled (26449617807413299/40000000000000000:ℚ) (5464818309408,5469598767852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19634905138606,19696051474321)⟩,⟨powerIntervalFromScaled (66380455169718643/1000000000000000000:ℚ) (190196105736,191289752772), powerIntervalFromScaled (23722452478421299/40000000000000000:ℚ) (4661623505013,4666774744883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16845540032465,16886072419192), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (508302524301455381/1000000000000000000:ℚ) (3721300484631,3726627347704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974)⟩,⟨powerIntervalFromScaled (18712575033016203/62500000000000000:ℚ) (1717495945831,1721879940077), powerIntervalFromScaled (893540129229155381/1000000000000000000:ℚ) (8483713220506,8485732149608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19634905138606,19696051474321), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23664585903836,23758710596347)⟩,⟨powerIntervalFromScaled (14484426052997453/62500000000000000:ℚ) (1181420082388,1185077161022), powerIntervalFromScaled (843411199166455381/1000000000000000000:ℚ) (7797513239353,7800320833948)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22222468973036,22304394081634)⟩,⟨powerIntervalFromScaled (37554769874935993/200000000000000000:ℚ) (868769858923,871846855458), powerIntervalFromScaled (500434956646258421/1000000000000000000:ℚ) (3637459473592,3642786441210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627)⟩,⟨powerIntervalFromScaled (113967136301715993/200000000000000000:ℚ) (4397358470084,4402589470204), powerIntervalFromScaled (903901175845558421/1000000000000000000:ℚ) (8627802431269,8629645337486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23664585903836,23758710596347), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25832139003135,25945361460971)⟩,⟨powerIntervalFromScaled (104027354683355993/200000000000000000:ℚ) (3848541357852,3853862859900), powerIntervalFromScaled (864531694579958421/1000000000000000000:ℚ) (8084398312961,8086886380470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22222468973036,22304394081634), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144)⟩,⟨powerIntervalFromScaled (250547651231833433/1000000000000000000:ℚ) (1323979540348,1327858988417), powerIntervalFromScaled (116888317560221847/200000000000000000:ℚ) (4562979701791,4568163317117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297)⟩,⟨powerIntervalFromScaled (650531174853133433/1000000000000000000:ℚ) (5336008997685,5340861121560), powerIntervalFromScaled (201252603663281847/200000000000000000:ℚ) (10091490712590,10091623901846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25832139003135,25945361460971), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28102446386368,28236578647073)⟩,⟨powerIntervalFromScaled (611514654241733433/1000000000000000000:ℚ) (4875025082312,4880096032853), powerIntervalFromScaled (195765332438801847/200000000000000000:ℚ) (9692208423470,9692646898118)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996)⟩,⟨powerIntervalFromScaled (62278621262910717/200000000000000000:ℚ) (1818908423940,1823399900605), powerIntervalFromScaled (10418036750034867/15625000000000000:ℚ) (5531515518702,5536257136825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560)⟩,⟨powerIntervalFromScaled (145883170049390717/200000000000000000:ℚ) (6307105934733,6311313914198), powerIntervalFromScaled (17297714557166117/15625000000000000:ℚ) (11599240996671,11601734961573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28102446386368,28236578647073), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30476188537406,30633095513653)⟩,⟨powerIntervalFromScaled (140447137173290717/200000000000000000:ℚ) (5966747859480,5971208078526), powerIntervalFromScaled (34148017827122859/31250000000000000:ℚ) (11381070881911,11383204705880)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27321482760710,27448322362562)⟩,⟨powerIntervalFromScaled (445317298554429311/1000000000000000000:ℚ) (3067369818058,3072619739017), powerIntervalFromScaled (637455762722364937/1000000000000000000:ℚ) (5180060928243,5184993787651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423)⟩,⟨powerIntervalFromScaled (881493165804129311/1000000000000000000:ℚ) (8317144097854,8319362099915), powerIntervalFromScaled (1087039007208464937/1000000000000000000:ℚ) (11294612467222,11296605244443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30476188537406,30633095513653), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31702054469944,31871064291320)⟩,⟨powerIntervalFromScaled (867314829509929311/1000000000000000000:ℚ) (8122445487488,8124890062056), powerIntervalFromScaled (1079729955598164937/1000000000000000000:ℚ) (11184004406934,11185818141722)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27321482760710,27448322362562), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (238384138035387231/500000000000000000:ℚ) (3388924465368,3394235052586), powerIntervalFromScaled (674695940592457823/1000000000000000000:ℚ) (5628025651624,5632709012804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (461031175630387231/500000000000000000:ℚ) (8882204988967,8883728655156), powerIntervalFromScaled (1133592399917457823/1000000000000000000:ℚ) (12007073431084,12010256509272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31702054469944,31871064291320), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (457412723497087231/500000000000000000:ℚ) (8780550715512,8782203224161), powerIntervalFromScaled (1133592399917457823/1000000000000000000:ℚ) (12007073431084,12010256509272)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T13Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T13Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1485178162647,1498227401991)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2106458581403,2121562803081)⟩,⟨powerIntervalFromScaled (19467751417453703/62500000000000000:ℚ) (1819684264794,1824176531568), powerIntervalFromScaled (585292368397155381/1000000000000000000:ℚ) (4572686368936,4577866934249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831), powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571)⟩,⟨powerIntervalFromScaled (23318269264391203/62500000000000000:ℚ) (2368626676355,2373568404604), powerIntervalFromScaled (641342025051355381/1000000000000000000:ℚ) (5226259168097,5231168809077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1485178162647,1498227401991), powerIntervalFromScaled (772306339/1511616000:ℚ) (2313123922698,2328710058132)⟩,⟨powerIntervalFromScaled (18173081073384953/62500000000000000:ℚ) (1645644017980,1649946637152), powerIntervalFromScaled (574402323267055381/1000000000000000000:ℚ) (4448933412720,4454150608979)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2106458581403,2121562803081), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2535111512002,2551120812466)⟩,⟨powerIntervalFromScaled (465901147485918643/1000000000000000000:ℚ) (3276678042760,3281972695619), powerIntervalFromScaled (37208741422033373/62500000000000000:ℚ) (4687810150611,4692952286026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1914355269363,1928927979372)⟩,⟨powerIntervalFromScaled (528120430795318643/1000000000000000000:ℚ) (3935139598175,3940453957642), powerIntervalFromScaled (41046602860102123/62500000000000000:ℚ) (5410637613231,5415448757195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2313123922698,2328710058132), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2802132803391,2818533296532)⟩,⟨powerIntervalFromScaled (439159899079318643/1000000000000000000:ℚ) (3005610268676,3010843102017), powerIntervalFromScaled (35917083038939623/62500000000000000:ℚ) (4452000063524,4457216411661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2535111512002,2551120812466), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453)⟩,⟨powerIntervalFromScaled (125441022108355219/250000000000000000:ℚ) (3651581065772,3656908209881), powerIntervalFromScaled (25013000533129299/40000000000000000:ℚ) (5036691381418,5041692477466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1914355269363,1928927979372), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (140796762748005219/250000000000000000:ℚ) (4322609990256,4327859440534), powerIntervalFromScaled (27496025503685299/40000000000000000:ℚ) (5783509662296,5788094151004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2802132803391,2818533296532), powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518)⟩,⟨powerIntervalFromScaled (117054771006730219/250000000000000000:ℚ) (3300519795882,3305818292430), powerIntervalFromScaled (23944915367573299/40000000000000000:ℚ) (4725622114207,4730750730272)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3259412163277,3276216460094)⟩,⟨powerIntervalFromScaled (274741801604620029/500000000000000000:ℚ) (4169828668895,4175109976972), powerIntervalFromScaled (610793701410237229/1000000000000000000:ℚ) (4866631287500,4871705655340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2655180948401,2671381372481)⟩,⟨powerIntervalFromScaled (304983555985270029/500000000000000000:ℚ) (4857013220489,4862091478307), powerIntervalFromScaled (672129643115737229/1000000000000000000:ℚ) (5596781161129,5601483646588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3631726752939,3648639830096)⟩,⟨powerIntervalFromScaled (256120633104520029/500000000000000000:ℚ) (3763499582466,3768825354886), powerIntervalFromScaled (577271087064837229/1000000000000000000:ℚ) (4481429649974,4486637703901)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3259412163277,3276216460094), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651)⟩,⟨powerIntervalFromScaled (555879010540051899/1000000000000000000:ℚ) (4240915952336,4246183427169), powerIntervalFromScaled (19242029702571111/31250000000000000:ℚ) (4924368716244,4929419156430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2655180948401,2671381372481), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382)⟩,⟨powerIntervalFromScaled (615055552666951899/1000000000000000000:ℚ) (4916316655153,4921370491310), powerIntervalFromScaled (21130252249058611/31250000000000000:ℚ) (5645973494894,5650645756947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3631726752939,3648639830096), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3934251586038,3951123086666)⟩,⟨powerIntervalFromScaled (514740359738551899/1000000000000000000:ℚ) (3790352214002,3795676935456), powerIntervalFromScaled (18078546609877361/31250000000000000:ℚ) (4495526255080,4500730236981)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152)⟩,⟨powerIntervalFromScaled (558714115882736277/1000000000000000000:ℚ) (4272550215314,4277810978258), powerIntervalFromScaled (617150693007725311/1000000000000000000:ℚ) (4940800447248,4945843898272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162)⟩,⟨powerIntervalFromScaled (616211500181736277/1000000000000000000:ℚ) (4929820303297,4934868433453), powerIntervalFromScaled (676291929600525311/1000000000000000000:ℚ) (5647484356901,5652155680853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3934251586038,3951123086666), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4249919725993,4266634125103)⟩,⟨powerIntervalFromScaled (513478727187636277/1000000000000000000:ℚ) (3776788509623,3782113796465), powerIntervalFromScaled (576009169340825311/1000000000000000000:ℚ) (4467125947908,4472338068116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656)⟩,⟨powerIntervalFromScaled (139502781848281503/250000000000000000:ℚ) (4264699317592,4269961777984), powerIntervalFromScaled (307518093835264671/500000000000000000:ℚ) (4916090534984,4921144466231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271)⟩,⟨powerIntervalFromScaled (153363175982906503/250000000000000000:ℚ) (4897611703438,4902673354760), powerIntervalFromScaled (336260745726364671/500000000000000000:ℚ) (5601548336642,5606247920458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4249919725993,4266634125103), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4578815211907,4595251604260)⟩,⟨powerIntervalFromScaled (127119295458181503/250000000000000000:ℚ) (3723168557012,3728495386394), powerIntervalFromScaled (284890917317514671/500000000000000000:ℚ) (4396751464348,4401982621741)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994)⟩,⟨powerIntervalFromScaled (4326517103420471/7812500000000000:ℚ) (4217700773461,4222972956843), powerIntervalFromScaled (152357252296092929/250000000000000000:ℚ) (4850755166089,4855835940155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256)⟩,⟨powerIntervalFromScaled (9481235143931567/15625000000000000:ℚ) (4820205778363,4825298667840), powerIntervalFromScaled (166219895071767929/250000000000000000:ℚ) (5508809311641,5513564283737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4578815211907,4595251604260), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4921019718185,4937051943068)⟩,⟨powerIntervalFromScaled (7808726837975317/15625000000000000:ℚ) (3630279160426,3635606007900), powerIntervalFromScaled (139964392072267929/250000000000000000:ℚ) (4285329890806,4290587846027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819)⟩,⟨powerIntervalFromScaled (273044813783820643/500000000000000000:ℚ) (4132257690185,4137545603042), powerIntervalFromScaled (600359369835779289/1000000000000000000:ℚ) (4745660670559,4750781944358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256), powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300)⟩,⟨powerIntervalFromScaled (298136392959770643/500000000000000000:ℚ) (4698545277857,4703683619710), powerIntervalFromScaled (653391867025479289/1000000000000000000:ℚ) (5370321988292,5375155456493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4921019718185,4937051943068), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5276612697362,5292109456554)⟩,⟨powerIntervalFromScaled (243673876097070643/500000000000000000:ℚ) (3499338515317,3504659525463), powerIntervalFromScaled (546265136020779289/1000000000000000000:ℚ) (4134197920089,4139485503927)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261)⟩,⟨powerIntervalFromScaled (534926260538378597/1000000000000000000:ℚ) (4009440224170,4014746255063), powerIntervalFromScaled (587860531752264339/1000000000000000000:ℚ) (4602026310219,4607197475430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322)⟩,⟨powerIntervalFromScaled (581898823432278597/1000000000000000000:ℚ) (4534007790981,4539200331931), powerIntervalFromScaled (638087264938364339/1000000000000000000:ℚ) (5187559150821,5192488282126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5276612697362,5292109456554), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5645671509982,5660496479477)⟩,⟨powerIntervalFromScaled (471272434116778597/1000000000000000000:ℚ) (3332008926653,3337312118062), powerIntervalFromScaled (529036397492064339/1000000000000000000:ℚ) (3945113839107,3950427197653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287)⟩,⟨powerIntervalFromScaled (520335795326924383/1000000000000000000:ℚ) (3850692738720,3856014097217), powerIntervalFromScaled (285984672941485033/500000000000000000:ℚ) (4421432131089,4426656796257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (563705114257224383/1000000000000000000:ℚ) (4328419878039,4333667960875), powerIntervalFromScaled (309499226370135033/500000000000000000:ℚ) (4962425165618,4967459298245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5645671509982,5660496479477), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083)⟩,⟨powerIntervalFromScaled (451563037547324383/1000000000000000000:ℚ) (3130418738075,3135684246904), powerIntervalFromScaled (254103421224835033/500000000000000000:ℚ) (3720277232317,3725604113269)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (296886754767362769/500000000000000000:ℚ) (4669803588698,4674952007351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (318604559051662769/500000000000000000:ℚ) (5177133290974,5182067601739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (262431422846062769/500000000000000000:ℚ) (3899731377550,3905048994189)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14024861822245,14046739977334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1384919988667/5000000000000:ℚ) (1532926569189,1537092292479)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609), powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131156898517485033/500000000000000000:ℚ) (1415783255929,1419793958601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15584268147494,15616164242109)⟩,⟨powerIntervalFromScaled (973312420697509/31250000000000000:ℚ) (62967661341,63431116491), powerIntervalFromScaled (189505208829385033/500000000000000000:ℚ) (2423712871122,2428688727843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14024861822245,14046739977334), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16587484753566,16626213391765)⟩,⟨powerIntervalFromScaled (4392809192553759/31250000000000000:ℚ) (569135881237,571501315342), powerIntervalFromScaled (240007666312185033/500000000000000000:ℚ) (3422693922025,3428008241965)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574)⟩,⟨powerIntervalFromScaled (127244514038636277/1000000000000000000:ℚ) (492073914100,494223103250), powerIntervalFromScaled (151149643245864671/500000000000000000:ℚ) (1741835848588,1746246411961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15584268147494,15616164242109), powerIntervalFromScaled (5471091013/4282912000:ℚ) (17011652025320,17053355220680)⟩,⟨powerIntervalFromScaled (243188954447336277/1000000000000000000:ℚ) (1267560389159,1271354634386), powerIntervalFromScaled (222364664651164671/500000000000000000:ℚ) (3061455311157,3066703674202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16587484753566,16626213391765), powerIntervalFromScaled (263954041/201548800:ℚ) (17956073467482,18004574186619)⟩,⟨powerIntervalFromScaled (343510615054536277/1000000000000000000:ℚ) (2099363789775,2104111144978), powerIntervalFromScaled (269925612948114671/500000000000000000:ℚ) (4063479727255,4068778447154)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (90716291335170029/500000000000000000:ℚ) (826246099405,829232703566), powerIntervalFromScaled (5816025210196493/15625000000000000:ℚ) (2360593017028,2365529614072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (17011652025320,17053355220680), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (161445225875320029/500000000000000000:ℚ) (1917844363516,1922432797532), powerIntervalFromScaled (8472394192077743/15625000000000000:ℚ) (4089698157563,4094992954893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (17956073467482,18004574186619), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (208666297983420029/500000000000000000:ℚ) (2789904649485,2795063132942), powerIntervalFromScaled (9852506956002743/15625000000000000:ℚ) (5098411580720,5103384014988)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482)⟩,⟨powerIntervalFromScaled (33547212501257621/125000000000000000:ℚ) (1463847825955,1467923770332), powerIntervalFromScaled (14911124055065299/40000000000000000:ℚ) (2365713201946,2370653073887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19279737694550,19338151174688)⟩,⟨powerIntervalFromScaled (54645337728082621/125000000000000000:ℚ) (2985663397584,2990890321385), powerIntervalFromScaled (22290851279889299/40000000000000000:ℚ) (4256441727262,4261705950469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20119079209674,20183999007047)⟩,⟨powerIntervalFromScaled (65603284804782621/125000000000000000:ℚ) (3899334484252,3904652134773), powerIntervalFromScaled (25674242609325299/40000000000000000:ℚ) (5232379543014,5237286063580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788)⟩,⟨powerIntervalFromScaled (73397406055680219/250000000000000000:ℚ) (1669013774967,1673343350599), powerIntervalFromScaled (100572042238135657/250000000000000000:ℚ) (2644212577149,2649307286929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19279737694550,19338151174688), powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267)⟩,⟨powerIntervalFromScaled (119180796033430219/250000000000000000:ℚ) (3388456252338,3393766784391), powerIntervalFromScaled (150433535750110657/250000000000000000:ℚ) (4761544124777,4766659491786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20119079209674,20183999007047), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20869622873413,20940498625787)⟩,⟨powerIntervalFromScaled (140164333911530219/250000000000000000:ℚ) (4294275559253,4299531516275), powerIntervalFromScaled (170586191513110657/250000000000000000:ℚ) (5721474276496,5726098947572)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585)⟩,⟨powerIntervalFromScaled (317515290110292849/1000000000000000000:ℚ) (1871384797825,1875928646058), powerIntervalFromScaled (26908935159458373/62500000000000000:ℚ) (2919849734261,2925055784545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20877116357872,20948052214732)⟩,⟨powerIntervalFromScaled (515456583933392849/1000000000000000000:ℚ) (3798059101915,3803383470809), powerIntervalFromScaled (40338183897877123/62500000000000000:ℚ) (5274767162676,5279651788798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20869622873413,20940498625787), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21635008799345,21712087414692)⟩,⟨powerIntervalFromScaled (595433001650792849/1000000000000000000:ℚ) (4688881549845,4694023308247), powerIntervalFromScaled (45113403897627123/62500000000000000:ℚ) (6211320096291,6215601811828)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771)⟩,⟨powerIntervalFromScaled (9046870820233621/25000000000000000:ℚ) (2265317409436,2270190095876), powerIntervalFromScaled (211875055547197303/500000000000000000:ℚ) (2852798088135,2857980663449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20877116357872,20948052214732), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21287188037601,21361431967450)⟩,⟨powerIntervalFromScaled (14377121974091121/25000000000000000:ℚ) (4456658372193,4461873426168), powerIntervalFromScaled (323252829481147303/500000000000000000:ℚ) (5287842046719,5292719819679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21635008799345,21712087414692), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22023280739666,22103554381416)⟩,⟨powerIntervalFromScaled (16271853077773621/25000000000000000:ℚ) (5340118879322,5344968785473), powerIntervalFromScaled (360358950179447303/500000000000000000:ℚ) (6197540421619,6201832569804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683)⟩,⟨powerIntervalFromScaled (373334161544418643/1000000000000000000:ℚ) (2370870024864,2375813178918), powerIntervalFromScaled (218216413212530901/500000000000000000:ℚ) (2978384278171,2983608997459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21287188037601,21361431967450), powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353)⟩,⟨powerIntervalFromScaled (594352032492618643/1000000000000000000:ℚ) (4676451655771,4681597766312), powerIntervalFromScaled (333596986896030901/500000000000000000:ℚ) (5536844239688,5541582704335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22023280739666,22103554381416), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22415278928580,22498810524474)⟩,⟨powerIntervalFromScaled (667961302699118643/1000000000000000000:ℚ) (5546149024341,5550881964744), powerIntervalFromScaled (369578127802080901/500000000000000000:ℚ) (6430519395991,6434629275080)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075)⟩,⟨powerIntervalFromScaled (384462643338021219/1000000000000000000:ℚ) (2474814744686,2479820639518), powerIntervalFromScaled (448787766339255381/1000000000000000000:ℚ) (3102353231841,3107612031119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22120249864645,22201326435079)⟩,⟨powerIntervalFromScaled (613404269719121219/1000000000000000000:ℚ) (4897046835226,4902108720952), powerIntervalFromScaled (687672783039655381/1000000000000000000:ℚ) (5786854859690,5791437154166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22415278928580,22498810524474), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22811008519921,22897861393248)⟩,⟨powerIntervalFromScaled (684775792105521219/1000000000000000000:ℚ) (5751276548189,5755882036103), powerIntervalFromScaled (757326278856555381/1000000000000000000:ℚ) (6662743363478,6666659415767)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520)⟩,⟨powerIntervalFromScaled (395257992730408547/1000000000000000000:ℚ) (2576981970413,2582043369949), powerIntervalFromScaled (115203107654749857/250000000000000000:ℚ) (3224528404881,3229813772592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22120249864645,22201326435079), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647)⟩,⟨powerIntervalFromScaled (632239526395308547/1000000000000000000:ℚ) (5118256331705,5123219320189), powerIntervalFromScaled (176984955707924857/250000000000000000:ℚ) (6037681974873,6042091888652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22811008519921,22897861393248), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23210474633003,23300712500395)⟩,⟨powerIntervalFromScaled (701315391922908547/1000000000000000000:ℚ) (5955328291052,5959796495082), powerIntervalFromScaled (193806390551624857/250000000000000000:ℚ) (6894031841639,6897743213350)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841)⟩,⟨powerIntervalFromScaled (20285898792306631/50000000000000000:ℚ) (2677209946595,2682320095962), powerIntervalFromScaled (118126094034149547/250000000000000000:ℚ) (3344740594480,3350045561612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22970579447483,23058780624270)⟩,⟨powerIntervalFromScaled (32542789396876631/50000000000000000:ℚ) (5339899125898,5344749150745), powerIntervalFromScaled (181998221094874547/250000000000000000:ℚ) (6289139843007,6293361814028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23210474633003,23300712500395), powerIntervalFromScaled (814542909/548212736:ℚ) (23613682353119,23707369322382)⟩,⟨powerIntervalFromScaled (35878897685751631/50000000000000000:ℚ) (6158136510588,6162458246828), powerIntervalFromScaled (198212938547674547/250000000000000000:ℚ) (7124209594046,7127706127906)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539)⟩,⟨powerIntervalFromScaled (41584040808509933/100000000000000000:ℚ) (2775344296061,2780496911139), powerIntervalFromScaled (60482651782076453/125000000000000000:ℚ) (3462827534340,3468145663795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22970579447483,23058780624270), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134)⟩,⟨powerIntervalFromScaled (66925108715339933/100000000000000000:ℚ) (5561800309784,5566523907126), powerIntervalFromScaled (93478726427013953/125000000000000000:ℚ) (6541048511479,6545067622764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23613682353119,23707369322382), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24020636732043,24117837300006)⟩,⟨powerIntervalFromScaled (73356137771699933/100000000000000000:ℚ) (6359538610915,6363705334743), powerIntervalFromScaled (101275319650413953/125000000000000000:ℚ) (7353106378753,7356378606216)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208)⟩,⟨powerIntervalFromScaled (85124630393498869/200000000000000000:ℚ) (2871237613262,2876426869483), powerIntervalFromScaled (123720152103028077/250000000000000000:ℚ) (3578633537441,3583958912750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167)⟩,⟨powerIntervalFromScaled (137484700424018869/200000000000000000:ℚ) (5783790688380,5788374992860), powerIntervalFromScaled (191862124452003077/250000000000000000:ℚ) (6793233459929,6797035435744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24020636732043,24117837300006), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24431342788506,24532121838910)⟩,⟨powerIntervalFromScaled (149852722138038869/200000000000000000:ℚ) (6559376897811,6563380695349), powerIntervalFromScaled (206818931270578077/250000000000000000:ℚ) (7580556720212,7583595853361)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21311808678384,21386252399349)⟩,⟨powerIntervalFromScaled (223986176181939281/500000000000000000:ℚ) (3094122356949,3099379118949), powerIntervalFromScaled (30479466861282701/62500000000000000:ℚ) (3502734605919,3508055855901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167), powerIntervalFromScaled (154044002107/102789888000:ℚ) (24057851993857,24155375481838)⟩,⟨powerIntervalFromScaled (359139695723989281/500000000000000000:ℚ) (6166932134804,6171247298011), powerIntervalFromScaled (47786486126838951/62500000000000000:ℚ) (6756222101017,6760056803963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24431342788506,24532121838910), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24638104255252,24740696998615)⟩,⟨powerIntervalFromScaled (388795440580239281/500000000000000000:ℚ) (6924781442784,6928464749174), powerIntervalFromScaled (51444745606695201/62500000000000000:ℚ) (7524938332245,7528035386657)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21311808678384,21386252399349), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937)⟩,⟨powerIntervalFromScaled (226364616450444659/500000000000000000:ℚ) (3142235898189,3147504122972), powerIntervalFromScaled (19712100645284661/40000000000000000:ℚ) (3556702436985,3562026861787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (24057851993857,24155375481838), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785)⟩,⟨powerIntervalFromScaled (363666782224094659/500000000000000000:ℚ) (6280820879908,6285049304412), powerIntervalFromScaled (30963565184676661/40000000000000000:ℚ) (6879273360946,6882998132431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24638104255252,24740696998615), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24845805508677,24950228310079)⟩,⟨powerIntervalFromScaled (392679395293844659/500000000000000000:ℚ) (7026068816403,7029658285938), powerIntervalFromScaled (33252452205852661/40000000000000000:ℚ) (7634637601829,7637619849191)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21667490618726,21744835288721)⟩,⟨powerIntervalFromScaled (11435005175255889/25000000000000000:ℚ) (3189707790699,3194986280221), powerIntervalFromScaled (3982781907685259/8000000000000000:ℚ) (3610020682508,3615347080087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24500360059883,24601743622508)⟩,⟨powerIntervalFromScaled (18408279120698389/25000000000000000:ℚ) (6394647128008,6398785877670), powerIntervalFromScaled (6268308574714859/8000000000000000:ℚ) (7002293006671,7005904693845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24845805508677,24950228310079), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25054447167038,25160716439340)⟩,⟨powerIntervalFromScaled (19826386748580889/25000000000000000:ℚ) (7126883798125,7130377772137), powerIntervalFromScaled (6715486828180459/8000000000000000:ℚ) (7743881872850,7746747524907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21667490618726,21744835288721), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715)⟩,⟨powerIntervalFromScaled (230992511153791761/500000000000000000:ℚ) (3236521818310,3241809428799), powerIntervalFromScaled (125701716044592881/250000000000000000:ℚ) (3662672294356,3667999521658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24500360059883,24601743622508), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625)⟩,⟨powerIntervalFromScaled (372635983211641761/500000000000000000:ℚ) (6508391553047,6512437765744), powerIntervalFromScaled (198232965067342881/250000000000000000:ℚ) (7125261119543,7128756647016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25054447167038,25160716439340), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25264029846616,25372162050332)⟩,⟨powerIntervalFromScaled (400340338569391761/500000000000000000:ℚ) (7227208233206,7230605129597), powerIntervalFromScaled (211872328335017881/250000000000000000:ℚ) (7852652232546,7855399581765)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22026348765784,22106647781216)⟩,⟨powerIntervalFromScaled (9329668578925829/20000000000000000:ℚ) (3282662124265,3287957765387), powerIntervalFromScaled (507679623435112161/1000000000000000000:ℚ) (3714640576115,3719967548252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24947219777180,25052539077898)⟩,⟨powerIntervalFromScaled (15083114910011829/20000000000000000:ℚ) (6622035110673,6625985997961), powerIntervalFromScaled (802268753103312161/1000000000000000000:ℚ) (7248158057295,7251534426823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25264029846616,25372162050332), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25474554161727,25584565804898)⟩,⟨powerIntervalFromScaled (16164683451779829/20000000000000000:ℚ) (7327024225605,7330322538260), powerIntervalFromScaled (855471425803312161/1000000000000000000:ℚ) (7960930024390,7963557443393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22026348765784,22106647781216), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811)⟩,⟨powerIntervalFromScaled (29430948722859953/62500000000000000:ℚ) (3328113204175,3333415838181), powerIntervalFromScaled (20498629962511527/40000000000000000:ℚ) (3765909176396,3771234865803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24947219777180,25052539077898), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253)⟩,⟨powerIntervalFromScaled (47686392544084953/62500000000000000:ℚ) (6735559030756,6739411877523), powerIntervalFromScaled (32461960444279527/40000000000000000:ℚ) (7370964446912,7374218737065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25474554161727,25584565804898), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25686020724735,25797928362802)⟩,⟨powerIntervalFromScaled (50982232447503703/62500000000000000:ℚ) (7426314133055,7429512431243), powerIntervalFromScaled (34535277390475527/40000000000000000:ℚ) (8068696843324,8071202784311)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22388387209556,22471694280391)⟩,⟨powerIntervalFromScaled (475220029242595197/1000000000000000000:ℚ) (3372859899386,3378168540258), powerIntervalFromScaled (517164976521958421/1000000000000000000:ℚ) (3816462082519,3821785518103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25398437312024,25507768490803)⟩,⟨powerIntervalFromScaled (771751353014595197/1000000000000000000:ℚ) (6848944810299,6852696974405), powerIntervalFromScaled (820772397563158421/1000000000000000000:ℚ) (7493661177834,7496790543656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25686020724735,25797928362802), powerIntervalFromScaled (637468859057/411159552000:ℚ) (25898430146070,26012250381751)⟩,⟨powerIntervalFromScaled (823125082120395197/1000000000000000000:ℚ) (7525060562355,7528157490126), powerIntervalFromScaled (871220586657958421/1000000000000000000:ℚ) (8175934531200,8178317525367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22388387209556,22471694280391), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163)⟩,⟨powerIntervalFromScaled (95891547088279519/200000000000000000:ℚ) (3416887390715,3422201103288), powerIntervalFromScaled (260888521924564069/500000000000000000:ℚ) (3866283614533,3871603880811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25398437312024,25507768490803), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865)⟩,⟨powerIntervalFromScaled (156092549137639519/200000000000000000:ℚ) (6962174206642,6965823118563), powerIntervalFromScaled (414969339109664069/500000000000000000:ℚ) (7616229395455,7619231068129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (25898430146070,26012250381751), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26111783034234,26227532517401)⟩,⟨powerIntervalFromScaled (166092405818559519/200000000000000000:ℚ) (7623246364864,7626240640438), powerIntervalFromScaled (439493565236464069/500000000000000000:ℚ) (8282625172389,8284883829337)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22753610014521,22839979162657)⟩,⟨powerIntervalFromScaled (15112751811527469/31250000000000000:ℚ) (3460181192553,3465499091631), powerIntervalFromScaled (131575422901478379/250000000000000000:ℚ) (3915358419580,3920674655799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988)⟩,⟨powerIntervalFromScaled (24659882632008719/31250000000000000:ℚ) (7075229231030,7078772393484), powerIntervalFromScaled (209761905309753379/250000000000000000:ℚ) (7738650494957,7741521781447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26111783034234,26227532517401), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26326079995825,26443775423375)⟩,⟨powerIntervalFromScaled (6544736953184211/7812500000000000:ℚ) (7720854632176,7723745047333), powerIntervalFromScaled (221670329419428379/250000000000000000:ℚ) (8388751089595,8390884096734)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22753610014521,22839979162657), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744)⟩,⟨powerIntervalFromScaled (487670758927992673/1000000000000000000:ℚ) (3502727147294,3508048396755), powerIntervalFromScaled (530738662830659491/1000000000000000000:ℚ) (3963671466567,3968982865819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965)⟩,⟨powerIntervalFromScaled (797711636314092673/1000000000000000000:ℚ) (7188092142449,7191527130020), powerIntervalFromScaled (848098997152759491/1000000000000000000:ℚ) (7860906115392,7863644398089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26326079995825,26443775423375), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26541321635538,26660979751278)⟩,⟨powerIntervalFromScaled (844917757058392673/1000000000000000000:ℚ) (7817868692004,7820654111458), powerIntervalFromScaled (894302902184059491/1000000000000000000:ℚ) (8494294839839,8496300961789)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23122021219983,23211506777643)⟩,⟨powerIntervalFromScaled (491645602673786591/1000000000000000000:ℚ) (3544511420084,3549835231972), powerIntervalFromScaled (535087702989972461/1000000000000000000:ℚ) (4011208041124,4016513849447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860)⟩,⟨powerIntervalFromScaled (806248711798686591/1000000000000000000:ℚ) (7300745441747,7304069900507), powerIntervalFromScaled (857092578811672461/1000000000000000000:ℚ) (7982978134049,7985580870403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26541321635538,26660979751278), powerIntervalFromScaled (43141843387/27410636800:ℚ) (26757508556188,26879146150708)⟩,⟨powerIntervalFromScaled (852036084656886591/1000000000000000000:ℚ) (7914272104191,7916951464969), powerIntervalFromScaled (901851640296472461/1000000000000000000:ℚ) (8599239210599,8601117288583)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23122021219983,23211506777643), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933)⟩,⟨powerIntervalFromScaled (99106471154149831/200000000000000000:ℚ) (3585520493869,3590846127478), powerIntervalFromScaled (21573942397306803/40000000000000000:ℚ) (4057953740846,4063253256316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025)⟩,⟨powerIntervalFromScaled (162945452525449831/200000000000000000:ℚ) (7413171866036,7416383513149), powerIntervalFromScaled (34641125653674803/40000000000000000:ℚ) (8104848661061,8107313383216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (26757508556188,26879146150708), powerIntervalFromScaled (324771174371/205579776000:ℚ) (26974641358718,27098275269273)⟩,⟨powerIntervalFromScaled (171816217878249831/200000000000000000:ℚ) (8010048656931,8012620967740), powerIntervalFromScaled (36373091626666803/40000000000000000:ℚ) (8703567216118,8705316167349)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866)⟩,⟨powerIntervalFromScaled (96884111174355993/200000000000000000:ℚ) (3468676813520,3473995441803), powerIntervalFromScaled (562381616374845943/1000000000000000000:ℚ) (4313582229513,4318833782186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143)⟩,⟨powerIntervalFromScaled (161647370347295993/200000000000000000:ℚ) (7327059705874,7330357983136), powerIntervalFromScaled (898501209802545943/1000000000000000000:ℚ) (8552610553717,8554545753781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (26974641358718,27098275269273), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27411747003908,27539424244350)⟩,⟨powerIntervalFromScaled (170228463780995993/200000000000000000:ℚ) (7902147397932,7904840191508), powerIntervalFromScaled (938835263423245943/1000000000000000000:ℚ) (9119221779483,9120438539286)⟩⟩])

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790)⟩,⟨powerIntervalFromScaled (491413886818480573/1000000000000000000:ℚ) (3542071293639,3547394975566), powerIntervalFromScaled (114124581053141847/200000000000000000:ℚ) (4406235713683,4411464399903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668)⟩,⟨powerIntervalFromScaled (824561835169280573/1000000000000000000:ℚ) (7544256105132,7547333109052), powerIntervalFromScaled (183260698350701847/200000000000000000:ℚ) (8801282287393,8802908657086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27411747003908,27539424244350), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27852643341709,27984431818031)⟩,⟨powerIntervalFromScaled (864526081802480573/1000000000000000000:ℚ) (8084321639779,8086809794675), powerIntervalFromScaled (190722395857961847/200000000000000000:ℚ) (9329654651620,9330591459023)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404)⟩,⟨powerIntervalFromScaled (498050117343288219/1000000000000000000:ℚ) (3612164651733,3617491104692), powerIntervalFromScaled (578507733412834173/1000000000000000000:ℚ) (4495460890116,4500664891046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826)⟩,⟨powerIntervalFromScaled (840648384220388219/1000000000000000000:ℚ) (7760227739746,7763075753654), powerIntervalFromScaled (933870508455034173/1000000000000000000:ℚ) (9048860176520,9050168985327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27852643341709,27984431818031), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28297335113590,28433303100815)⟩,⟨powerIntervalFromScaled (877611974453588219/1000000000000000000:ℚ) (8263702591616,8265983446576), powerIntervalFromScaled (968092830253934173/1000000000000000000:ℚ) (9537337331067,9537991118482)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24819435167929,24923625171197)⟩,⟨powerIntervalFromScaled (20173099528781123/40000000000000000:ℚ) (3678865044283,3684192305809), powerIntervalFromScaled (586034180869280667/1000000000000000000:ℚ) (4581155112719,4586332992648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325)⟩,⟨powerIntervalFromScaled (34259797536073123/40000000000000000:ℚ) (7974847827930,7977459676342), powerIntervalFromScaled (951200552782080667/1000000000000000000:ℚ) (9295210602841,9296193707006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28297335113590,28433303100815), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28745827032273,28886043172593)⟩,⟨powerIntervalFromScaled (35615932655769123/40000000000000000:ℚ) (8440172106371,8442243533187), powerIntervalFromScaled (982275981008880667/1000000000000000000:ℚ) (9742143082221,9742511369015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24819435167929,24923625171197), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771)⟩,⟨powerIntervalFromScaled (510244270721133433/1000000000000000000:ℚ) (3742085308553,3747411720485), powerIntervalFromScaled (296600180590814189/500000000000000000:ℚ) (4663220226428,4668370917237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945)⟩,⟨powerIntervalFromScaled (872099966196333433/1000000000000000000:ℚ) (8187992832615,8190361874423), powerIntervalFromScaled (484145974749514189/500000000000000000:ℚ) (9540203115283,9540852951302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28745827032273,28886043172593), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29198123782117,29342657083047)⟩,⟨powerIntervalFromScaled (902883457155533433/1000000000000000000:ℚ) (8613615325281,8615475718123), powerIntervalFromScaled (498079814604614189/500000000000000000:ℚ) (9943948407940,9944029290118)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25594686268659,25705774011172)⟩,⟨powerIntervalFromScaled (257899382784309271/500000000000000000:ℚ) (3801742869901,3807067062280), powerIntervalFromScaled (9375069065934867/15625000000000000:ℚ) (4741562477115,4746685262494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123)⟩,⟨powerIntervalFromScaled (443730982013959271/500000000000000000:ℚ) (8399542338017,8401662459546), powerIntervalFromScaled (30785720441091609/31250000000000000:ℚ) (9783710313890,9784019891876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29198123782117,29342657083047), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29654230019494,29803149852051)⟩,⟨powerIntervalFromScaled (457532887608309271/500000000000000000:ℚ) (8783920592966,8785568857588), powerIntervalFromScaled (31554437634616609/31250000000000000:ℚ) (10142425107269,10142632967519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25594686268659,25705774011172), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199)⟩,⟨powerIntervalFromScaled (65123662740939859/125000000000000000:ℚ) (3857759660779,3863080535498), powerIntervalFromScaled (303222267532433289/500000000000000000:ℚ) (4816092431698,4821186931109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516)⟩,⟨powerIntervalFromScaled (112822431910639859/125000000000000000:ℚ) (8609378935960,8611244543910), powerIntervalFromScaled (500876125898283289/500000000000000000:ℚ) (10025570639520,10025607742604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29654230019494,29803149852051), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30114150373149,30267526470058)⟩,⟨powerIntervalFromScaled (115867959626377359/125000000000000000:ℚ) (8950979379034,8952414921859), powerIntervalFromScaled (511510683225383289/500000000000000000:ℚ) (10337582115829,10338079500695)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26382809051829,26501020973714)⟩,⟨powerIntervalFromScaled (525814236458339121/1000000000000000000:ℚ) (3910062050511,3915378764714), powerIntervalFromScaled (1196326001865029/1953125000000000:ℚ) (4886724907671,4891791060087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556)⟩,⟨powerIntervalFromScaled (917450989394139121/1000000000000000000:ℚ) (8817388121020,8818994135299), powerIntervalFromScaled (15908093067798357/15625000000000000:ℚ) (10265384142906,10265773790097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30114150373149,30267526470058), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30577889444563,30735791898475)⟩,⟨powerIntervalFromScaled (938515595981939121/1000000000000000000:ℚ) (9114686205645,9115908922734), powerIntervalFromScaled (32374875169718589/31250000000000000:ℚ) (10529386610519,10530173757290)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26382809051829,26501020973714), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952)⟩,⟨powerIntervalFromScaled (106054390482510717/200000000000000000:ℚ) (3958580785025,3963892734283), powerIntervalFromScaled (19319555946363637/31250000000000000:ℚ) (4953378911346,4958416958749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995)⟩,⟨powerIntervalFromScaled (186415028187670717/200000000000000000:ℚ) (9023458193653,9024800040109), powerIntervalFromScaled (8079989134280753/7812500000000000:ℚ) (10503342096585,10504089597918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30577889444563,30735791898475), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31045451808306,31207951070043)⟩,⟨powerIntervalFromScaled (189955998337190717/200000000000000000:ℚ) (9274938580599,9275948846513), powerIntervalFromScaled (8192689372599503/7812500000000000:ℚ) (10717727820085,10718804431960)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27589194514553,27718522467144)⟩,⟨powerIntervalFromScaled (497866666433129311/1000000000000000000:ℚ) (3610221185372,3615547588208), powerIntervalFromScaled (664475773180564937/1000000000000000000:ℚ) (5503922479243,5508680307702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856)⟩,⟨powerIntervalFromScaled (909956316481529311/1000000000000000000:ℚ) (8712363804437,8714101785206), powerIntervalFromScaled (1101684302551764937/1000000000000000000:ℚ) (11517267059358,11519625002394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31045451808306,31207951070043), powerIntervalFromScaled (10333319167/6046464000:ℚ) (31992064578545,32163970232424)⟩,⟨powerIntervalFromScaled (924241156599929311/1000000000000000000:ℚ) (8912882120896,8914366573980), powerIntervalFromScaled (1109020549708564937/1000000000000000000:ℚ) (11629313706097,11631857782720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27589194514553,27718522467144), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (251769725727537231/500000000000000000:ℚ) (3670470622419,3675797879107), powerIntervalFromScaled (674695940592457823/1000000000000000000:ℚ) (5628025651624,5632709012804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (468281427551787231/500000000000000000:ℚ) (9086995371539,9088254388570), powerIntervalFromScaled (1133592399917457823/1000000000000000000:ℚ) (12007073431084,12010256509272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (31992064578545,32163970232424), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (471913228927137231/500000000000000000:ℚ) (9190131139543,9191254340013), powerIntervalFromScaled (1133592399917457823/1000000000000000000:ℚ) (12007073431084,12010256509272)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T13Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T13Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T13Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T13Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T13Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T13Pack4Fast.wy smallRowParametersB7T13Pack4Fast.wz smallRowParametersB7T13Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6506587273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3856411273129/8000000000000:ℚ)):ℝ)*|v|^p+(((23363/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7054351273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4214255273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-1901/200000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T12Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T13Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
