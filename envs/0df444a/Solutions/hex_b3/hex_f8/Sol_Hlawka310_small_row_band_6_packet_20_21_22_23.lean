-- Prove2me | solution 1 for Hlawka310.small_row_band_6_packet_20_21_22_23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:35:22.361812+00:00
-- url     : https://prove2.me/submissions/5060d907-6877-47f6-b30c-1b2a9572694b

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

def smallRowParametersB6T20Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7552168273129/8000000000000:ℚ),(5519400273129/8000000000000:ℚ),(-4359/20000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722)⟩,⟨powerIntervalFromScaled (772971149768988151/1000000000000000000:ℚ) (6860993811631,6864764259499), powerIntervalFromScaled (190237944284991719/200000000000000000:ℚ) (9294063671017,9295055981870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136), powerIntervalFromScaled (1776981197/6424368000:ℚ) (614921610757,622875475768)⟩,⟨powerIntervalFromScaled (813074746864388151/1000000000000000000:ℚ) (7387954462935,7391216844410), powerIntervalFromScaled (194111448033231719/200000000000000000:ℚ) (9572214644670,9572824974461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257)⟩,⟨powerIntervalFromScaled (646142606615488151/1000000000000000000:ℚ) (5278584082952,5283504754170), powerIntervalFromScaled (170636765992251719/200000000000000000:ℚ) (7927165055817,7929850860613)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1204279097207,1216083591860)⟩,⟨powerIntervalFromScaled (870532344432782913/1000000000000000000:ℚ) (8164085724576,8166501070406), powerIntervalFromScaled (915242174271479593/1000000000000000000:ℚ) (8784734247891,8786394316499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (614921610757,622875475768), powerIntervalFromScaled (310303069/1027898880:ℚ) (743435715752,752393551365)⟩,⟨powerIntervalFromScaled (916901348482282913/1000000000000000000:ℚ) (8808041982908,8809672414444), powerIntervalFromScaled (955066536774179593/1000000000000000000:ℚ) (9349533418812,9350450510137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756)⟩,⟨powerIntervalFromScaled (737445478743182913/1000000000000000000:ℚ) (6404625909483,6408788835586), powerIntervalFromScaled (788896921552479593/1000000000000000000:ℚ) (7068779853465,7072356765851)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1204279097207,1216083591860), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665)⟩,⟨powerIntervalFromScaled (436377466106290517/500000000000000000:ℚ) (8194597773691,8196977554033), powerIntervalFromScaled (114611771543014613/125000000000000000:ℚ) (8807941131933,8809571691900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (743435715752,752393551365), powerIntervalFromScaled (1401204777/4282912000:ℚ) (885185994980,895131642503)⟩,⟨powerIntervalFromScaled (462926234864390517/500000000000000000:ℚ) (8934121966865,8935590529532), powerIntervalFromScaled (120372313811202113/125000000000000000:ℚ) (9463062016059,9463823666185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659)⟩,⟨powerIntervalFromScaled (366873912056590517/500000000000000000:ℚ) (6357699351222,6361900003010), powerIntervalFromScaled (98029307959127113/125000000000000000:ℚ) (7007745090613,7011379786776)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1524607758724,1537879733797)⟩,⟨powerIntervalFromScaled (441238428358971109/500000000000000000:ℚ) (8328484369011,8330706140240), powerIntervalFromScaled (90551044411313707/100000000000000000:ℚ) (8648419236347,8650250825443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (885185994980,895131642503), powerIntervalFromScaled (17464109261/51394944000:ℚ) (961082152652,971512185013)⟩,⟨powerIntervalFromScaled (469556805798171109/500000000000000000:ℚ) (9121949053910,9123171678147), powerIntervalFromScaled (95832242895043707/100000000000000000:ℚ) (9396199574903,9397053013444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2939619324976,2956251409956)⟩,⟨powerIntervalFromScaled (370319844551021109/500000000000000000:ℚ) (6445251116477,6449380977995), powerIntervalFromScaled (76687054525243707/100000000000000000:ℚ) (6781919638112,6785761343331)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1524607758724,1537879733797), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023)⟩,⟨powerIntervalFromScaled (880433796864372819/1000000000000000000:ℚ) (8300291182214,8302546488514), powerIntervalFromScaled (90333060958356269/100000000000000000:ℚ) (8617978304059,8619847770215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17464109261/51394944000:ℚ) (961082152652,971512185013), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1040354817177,1051261113539)⟩,⟨powerIntervalFromScaled (940727065212772819/1000000000000000000:ℚ) (9144885807792,9146078010666), powerIntervalFromScaled (95968317019076269/100000000000000000:ℚ) (9415724624472,9416551330533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2939619324976,2956251409956), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432)⟩,⟨powerIntervalFromScaled (735854919623472819/1000000000000000000:ℚ) (6384426902020,6388606128348), powerIntervalFromScaled (76182945295836269/100000000000000000:ℚ) (6716797833379,6720697214804)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1760923806710,1775073803959)⟩,⟨powerIntervalFromScaled (175473230755087291/200000000000000000:ℚ) (8258016130383,8260321460229), powerIntervalFromScaled (450065595653248639/500000000000000000:ℚ) (8573360664679,8575285364543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1040354817177,1051261113539), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1123025022712,1134398173751)⟩,⟨powerIntervalFromScaled (188286743359247291/200000000000000000:ℚ) (9154937260080,9156116105146), powerIntervalFromScaled (480071437835498639/500000000000000000:ℚ) (9422323759758,9423141417357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3230518932593,3247384463884)⟩,⟨powerIntervalFromScaled (146027017556587291/200000000000000000:ℚ) (6311956097193,6316193037615), powerIntervalFromScaled (377928207395698639/500000000000000000:ℚ) (6639894864106,6643861170565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1760923806710,1775073803959), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531)⟩,⟨powerIntervalFromScaled (54579776862290511/62500000000000000:ℚ) (8201762193428,8204133598759), powerIntervalFromScaled (895915013893230903/1000000000000000000:ℚ) (8514675820385,8516672652987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1123025022712,1134398173751), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916)⟩,⟨powerIntervalFromScaled (58827284047384261/62500000000000000:ℚ) (9152132322346,9153314896632), powerIntervalFromScaled (959704892293030903/1000000000000000000:ℚ) (9416036415297,9416862693995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3230518932593,3247384463884), powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862)⟩,⟨powerIntervalFromScaled (45217738910221761/62500000000000000:ℚ) (6228013949591,6232316223115), powerIntervalFromScaled (748955501304930903/1000000000000000000:ℚ) (6551395226498,6555436942951)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (15/64:ℚ) (429247217480,435520273002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2015694330123,2030626691471)⟩,⟨powerIntervalFromScaled (173633485042308469/200000000000000000:ℚ) (8131659307713,8134112268378), powerIntervalFromScaled (22267131164387447/25000000000000000:ℚ) (8442060350187,8444145622476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1298639145311,1310912776753)⟩,⟨powerIntervalFromScaled (188027763336668469/200000000000000000:ℚ) (9136521192831,9137724499537), powerIntervalFromScaled (23959322548132447/25000000000000000:ℚ) (9396923574140,9397776022481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3536270128856,3553250847723)⟩,⟨powerIntervalFromScaled (143181001917268469/200000000000000000:ℚ) (6132800368652,6137174751103), powerIntervalFromScaled (18528277024074947/25000000000000000:ℚ) (6451508039878,6455632775711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (429247217480,435520273002), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2015694330123,2030626691471), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363)⟩,⟨powerIntervalFromScaled (431021130348768731/500000000000000000:ℚ) (8047864709554,8050413998345), powerIntervalFromScaled (884445431238370461/1000000000000000000:ℚ) (8355678297598,8357867590633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1298639145311,1310912776753), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1391622194753,1404327022829)⟩,⟨powerIntervalFromScaled (469072056025468731/500000000000000000:ℚ) (9108175480349,9109416332334), powerIntervalFromScaled (956150949719570461/1000000000000000000:ℚ) (9365067960415,9365963900159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3536270128856,3553250847723), powerIntervalFromScaled (649651937/1027898880:ℚ) (3694748217400,3711739980151)⟩,⟨powerIntervalFromScaled (353701408159368731/500000000000000000:ℚ) (6026540418608,6030992730707), powerIntervalFromScaled (732387851365070461/1000000000000000000:ℚ) (6340467566303,6344681944747)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (13/64:ℚ) (314663617340,319719332196)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363), powerIntervalFromScaled (52103442127/102789888000:ℚ) (2289115828932,2304722322638)⟩,⟨powerIntervalFromScaled (854904404855563691/1000000000000000000:ℚ) (7950563383249,7953222931547), powerIntervalFromScaled (43859975854219277/50000000000000000:ℚ) (8255721674456,8258029710298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1391622194753,1404327022829), powerIntervalFromScaled (21362020883/51394944000:ℚ) (1488081116761,1501202870923)⟩,⟨powerIntervalFromScaled (935256350027063691/1000000000000000000:ℚ) (9067188414280,9068483328330), powerIntervalFromScaled (47652173953044277/50000000000000000:ℚ) (9320574334084,9321530755233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3694748217400,3711739980151), powerIntervalFromScaled (649651937/1007744000:ℚ) (3856978526793,3873949150189)⟩,⟨powerIntervalFromScaled (697981722100463691/1000000000000000000:ℚ) (5909484919384,5914019915893), powerIntervalFromScaled (36136543839809277/50000000000000000:ℚ) (6218533845132,6222843393927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (314663617340,319719332196), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (52103442127/102789888000:ℚ) (2289115828932,2304722322638), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854)⟩,⟨powerIntervalFromScaled (211689427010547319/250000000000000000:ℚ) (7839968627221,7842751391296), powerIntervalFromScaled (10861898795822463/12500000000000000:ℚ) (8142411099756,8144851609115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21362020883/51394944000:ℚ) (1488081116761,1501202870923), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721)⟩,⟨powerIntervalFromScaled (232869955888872319/250000000000000000:ℚ) (9013675153519,9015040245396), powerIntervalFromScaled (11863192186036213/12500000000000000:ℚ) (9263569907157,9264603363761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1007744000:ℚ) (3856978526793,3873949150189), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822)⟩,⟨powerIntervalFromScaled (171911638561347319/250000000000000000:ℚ) (5781911170118,5786532430177), powerIntervalFromScaled (8902070423496213/12500000000000000:ℚ) (6085993461284,6090402504702)⟩⟩]))

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2734625065162,2751013560931)⟩,⟨powerIntervalFromScaled (164451727850966097/200000000000000000:ℚ) (7510355646860,7513492030270), powerIntervalFromScaled (864321340243594781/1000000000000000000:ℚ) (8079011299372,8081524930539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1798493855379,1812769383566)⟩,⟨powerIntervalFromScaled (183216611398266097/200000000000000000:ℚ) (8796544351331,8798189413982), powerIntervalFromScaled (948805863303394781/1000000000000000000:ℚ) (9260007164654,9261045418998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822), powerIntervalFromScaled (5846867433/8565824000:ℚ) (4366308301923,4383013988090)⟩,⟨powerIntervalFromScaled (131811719307786097/200000000000000000:ℚ) (5433661268337,5438496850443), powerIntervalFromScaled (705311913316694781/1000000000000000000:ℚ) (6000498612381,6004969608470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2734625065162,2751013560931), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699)⟩,⟨powerIntervalFromScaled (40000586286789423/50000000000000000:ℚ) (7214953770112,7218389185495), powerIntervalFromScaled (210463556101602149/250000000000000000:ℚ) (7773638616642,7776494192048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1798493855379,1812769383566), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734)⟩,⟨powerIntervalFromScaled (45171193716614423/50000000000000000:ℚ) (8619280031034,8621147880679), powerIntervalFromScaled (233866836346177149/250000000000000000:ℚ) (9070181167349,9071472143065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/8565824000:ℚ) (4366308301923,4383013988090), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270)⟩,⟨powerIntervalFromScaled (31655641448934423/50000000000000000:ℚ) (5123588263339,5128587342802), powerIntervalFromScaled (169671475182577149/250000000000000000:ℚ) (5672019673347,5676711954854)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (411071353781112769/500000000000000000:ℚ) (7508806568484,7511944564752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (462688058888362769/500000000000000000:ℚ) (8927398091770,8928875352684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (327602537007462769/500000000000000000:ℚ) (5387244922947,5392106658121)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213)⟩,⟨powerIntervalFromScaled (2819805520787/10000000000000:ℚ) (1569245847831,1573489789420), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913)⟩,⟨powerIntervalFromScaled (5394085097087/10000000000000:ℚ) (4053271182449,4058612665544), powerIntervalFromScaled (175507593152131531/200000000000000000:ℚ) (8260382057290,8262684595875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517)⟩,⟨powerIntervalFromScaled (1031587477483/10000000000000:ℚ) (360409230204,362160065459), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534964130493011849/1000000000000000000:ℚ) (4004506884505,4009854883293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (216632940961569097/1000000000000000000:ℚ) (1067061719281,1070549496851), powerIntervalFromScaled (793179407772111849/1000000000000000000:ℚ) (7124987882605,7128510901567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (355600869557511849/1000000000000000000:ℚ) (2203308086112,2208173713320)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16805104937422,16845540032468)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61255850493155673/200000000000000000:ℚ) (1770961214721,1775437557212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779)⟩,⟨powerIntervalFromScaled (36642567480624327/200000000000000000:ℚ) (835087110782,838116212981), powerIntervalFromScaled (56969438278275791/100000000000000000:ℚ) (4390492145884,4395765692304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86431506392755673/200000000000000000:ℚ) (2930608921992,2935859136031)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16805104937422,16845540032468), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18496126066672,18548861647585)⟩,⟨powerIntervalFromScaled (50826215953682113/1000000000000000000:ℚ) (127954139643,128770049828), powerIntervalFromScaled (6410387869827139/20000000000000000:ℚ) (1892706007281,1897306110783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13174619829415,13191446940580)⟩,⟨powerIntervalFromScaled (4304441544182861/20000000000000000:ℚ) (1056910283705,1060379662158), powerIntervalFromScaled (435603333170617887/1000000000000000000:ℚ) (2964857223410,2970118468307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393)⟩,⟨powerIntervalFromScaled (175802649915682113/1000000000000000000:ℚ) (786140457440,789061516170), powerIntervalFromScaled (8611482189443139/20000000000000000:ℚ) (2914913348889,2920158312927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18496126066672,18548861647585), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418)⟩,⟨powerIntervalFromScaled (23226532996372221/200000000000000000:ℚ) (428610599744,430583911638), powerIntervalFromScaled (406288808747237637/1000000000000000000:ℚ) (2677564167940,2682714314312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13174619829415,13191446940580), powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452)⟩,⟨powerIntervalFromScaled (177946535949362363/1000000000000000000:ℚ) (800205185343,803157734416), powerIntervalFromScaled (83203591748767779/200000000000000000:ℚ) (2771884169365,2777075525850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702)⟩,⟨powerIntervalFromScaled (45070824053492221/200000000000000000:ℚ) (1130488629900,1134088223394), powerIntervalFromScaled (498485841875637637/1000000000000000000:ℚ) (3611414065961,3616782009811)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22140844779292,22222468973039)⟩,⟨powerIntervalFromScaled (179635196867501519/1000000000000000000:ℚ) (811338871132,814316091530), powerIntervalFromScaled (98101440058319511/200000000000000000:ℚ) (3527164043753,3532528361569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474)⟩,⟨powerIntervalFromScaled (28896321952980489/200000000000000000:ℚ) (589979485120,592419608910), powerIntervalFromScaled (400435000137498481/1000000000000000000:ℚ) (2621314205635,2626437478461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966)⟩,⟨powerIntervalFromScaled (271098148223001519/1000000000000000000:ℚ) (1481443659422,1485574879238), powerIntervalFromScaled (112558097796859511/200000000000000000:ℚ) (4312871718395,4318164357861)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22140844779292,22222468973039), powerIntervalFromScaled (25246459837/17131648000:ℚ) (23107177832710,23196951802867)⟩,⟨powerIntervalFromScaled (152552921665146059/500000000000000000:ℚ) (1761044023664,1765509757513), powerIntervalFromScaled (14792917603756821/31250000000000000:ℚ) (3348383653871,3353730465106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16546157360129,16584777029709)⟩,⟨powerIntervalFromScaled (5870128562361929/31250000000000000:ℚ) (866149327089,869244803918), powerIntervalFromScaled (162548167507953941/500000000000000000:ℚ) (1932376454772,1937014379287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904)⟩,⟨powerIntervalFromScaled (188393218874746059/500000000000000000:ℚ) (2397966263139,2402965063767), powerIntervalFromScaled (8358158765998723/15625000000000000:ℚ) (4004047281032,4009395337128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (23107177832710,23196951802867), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852)⟩,⟨powerIntervalFromScaled (33789076710313411/100000000000000000:ℚ) (2044641709532,2049380301236), powerIntervalFromScaled (255874849684113263/500000000000000000:ℚ) (3752857195741,3758224814486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16546157360129,16584777029709), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745)⟩,⟨powerIntervalFromScaled (88133396021236737/500000000000000000:ℚ) (789178712701,792106604877), powerIntervalFromScaled (31821128015496589/100000000000000000:ℚ) (1872799556826,1877380226152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904), powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475)⟩,⟨powerIntervalFromScaled (39891513063773411/100000000000000000:ℚ) (2606771517726,2611887557736), powerIntervalFromScaled (281021093515263263/500000000000000000:ℚ) (4304484918510,4309779499683)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25106523341219,25213749928617)⟩,⟨powerIntervalFromScaled (74039017400411129/200000000000000000:ℚ) (2336845640246,2341805201681), powerIntervalFromScaled (27483787339513587/50000000000000000:ℚ) (4166635838927,4171958886018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18010745703841,18059873813021)⟩,⟨powerIntervalFromScaled (8285593238466413/50000000000000000:ℚ) (721013234088,723783572400), powerIntervalFromScaled (62472989784708871/200000000000000000:ℚ) (1822676749587,1827207109798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946)⟩,⟨powerIntervalFromScaled (84010006299071129/200000000000000000:ℚ) (2811275102846,2816482274480), powerIntervalFromScaled (29409380791158587/50000000000000000:ℚ) (4600555385098,4605767324668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25106523341219,25213749928617), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854)⟩,⟨powerIntervalFromScaled (201005246895392527/500000000000000000:ℚ) (2636416123982,2641546783170), powerIntervalFromScaled (587141997847357179/1000000000000000000:ℚ) (4588595639212,4593811467890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18010745703841,18059873813021), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603)⟩,⟨powerIntervalFromScaled (156190573277742821/1000000000000000000:ℚ) (661221345112,663845747984), powerIntervalFromScaled (153783634973507473/500000000000000000:ℚ) (1781867297955,1786355213339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748)⟩,⟨powerIntervalFromScaled (220090263699942527/500000000000000000:ℚ) (3010544824832,3015819887686), powerIntervalFromScaled (613346499836757179/1000000000000000000:ℚ) (4891269379743,4896373115834)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27195229288840,27321482760713)⟩,⟨powerIntervalFromScaled (433329002291906231/1000000000000000000:ℚ) (2942238198648,2947492223430), powerIntervalFromScaled (156034830825322973/250000000000000000:ℚ) (5017697592151,5022746321385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392)⟩,⟨powerIntervalFromScaled (36928438782702027/250000000000000000:ℚ) (609387575849,611879088446), powerIntervalFromScaled (303827823719193769/1000000000000000000:ℚ) (1750262778696,1754716887094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830)⟩,⟨powerIntervalFromScaled (459296376032306231/1000000000000000000:ℚ) (3203720361867,3209042847245), powerIntervalFromScaled (159376829428247973/250000000000000000:ℚ) (5175699474463,5180672944772)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27195229288840,27321482760713), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (232071464441887231/500000000000000000:ℚ) (3253297950539,3258629824576), powerIntervalFromScaled (330329472789133809/500000000000000000:ℚ) (5452974747512,5457799276988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (70145935983516191/500000000000000000:ℚ) (565119318504,567492249147), powerIntervalFromScaled (150577932934812769/500000000000000000:ℚ) (1727790234380,1732219798199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (238693840643787231/500000000000000000:ℚ) (3390006033103,3395358136869), powerIntervalFromScaled (330329472789133809/500000000000000000:ℚ) (5452974747512,5457799276988)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T20Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T20Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (120138137/321218400:ℚ) (1183451973639,1195148397452)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577)⟩,⟨powerIntervalFromScaled (61644505091392221/200000000000000000:ℚ) (1787423695292,1791917469290), powerIntervalFromScaled (11642554194175139/20000000000000000:ℚ) (4531379501477,4536613305049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1183451973639,1195148397452), powerIntervalFromScaled (1434252433/3212184000:ℚ) (1738283637666,1752356203684)⟩,⟨powerIntervalFromScaled (69332887589252221/200000000000000000:ℚ) (2122776813520,2127580126529), powerIntervalFromScaled (12053360627379139/20000000000000000:ℚ) (4767190267745,4772343357178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460), powerIntervalFromScaled (649651937/2141456000:ℚ) (751412358047,760428906559)⟩,⟨powerIntervalFromScaled (89171433531752221/200000000000000000:ℚ) (3067512768214,3072803645571), powerIntervalFromScaled (13796830842611139/20000000000000000:ℚ) (5808931596623,5813534925248)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (41506074721934209/100000000000000000:ℚ) (2762558655299,2767746148536), powerIntervalFromScaled (132989793782235673/200000000000000000:ℚ) (5504854836283,5509649183430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/3212184000:ℚ) (1738283637666,1752356203684), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (47656955343904209/100000000000000000:ℚ) (3381510093876,3386861178176), powerIntervalFromScaled (140655377090475673/200000000000000000:ℚ) (5975187017931,5979676016277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (751412358047,760428906559), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (57754198405414209/100000000000000000:ℚ) (4479252855450,4484502118458), powerIntervalFromScaled (160392802682855673/200000000000000000:ℚ) (7240726445113,7244136462492)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007)⟩,⟨powerIntervalFromScaled (519690506040488151/1000000000000000000:ℚ) (3838355056601,3843718689597), powerIntervalFromScaled (79722101681659323/125000000000000000:ℚ) (5178900665602,5183872537729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (713423611/1284873600:ℚ) (2789567967032,2806028492876)⟩,⟨powerIntervalFromScaled (594759445153588151/1000000000000000000:ℚ) (4675948823382,4681135207559), powerIntervalFromScaled (87399972001484323/125000000000000000:ℚ) (5924578099975,5929102623478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066)⟩,⟨powerIntervalFromScaled (692798044534588151/1000000000000000000:ℚ) (5845389257132,5849968101394), powerIntervalFromScaled (99982782215246823/125000000000000000:ℚ) (7212981801438,7216419154603)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107)⟩,⟨powerIntervalFromScaled (555459342629309201/1000000000000000000:ℚ) (4230928994825,4236239579637), powerIntervalFromScaled (614028684394264319/1000000000000000000:ℚ) (4899230289181,4904330700871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2789567967032,2806028492876), powerIntervalFromScaled (2455702391/4282912000:ℚ) (2990937809227,3007620366122)⟩,⟨powerIntervalFromScaled (637823258927809201/1000000000000000000:ℚ) (5179452429031,5184424025400), powerIntervalFromScaled (689045545555864319/1000000000000000000:ℚ) (5799128226305,5803738081911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2036809179165,2051799426794)⟩,⟨powerIntervalFromScaled (733405352860609201/1000000000000000000:ℚ) (6353358612102,6357562728096), powerIntervalFromScaled (786869848842964319/1000000000000000000:ℚ) (7042223505994,7045825654967)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3955706188986,3972648471649)⟩,⟨powerIntervalFromScaled (284646276001149379/500000000000000000:ℚ) (4385962368326,4391237084297), powerIntervalFromScaled (11992057598027881/20000000000000000:ℚ) (4731761378522,4736927701288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (2990937809227,3007620366122), powerIntervalFromScaled (14967085409/25697472000:ℚ) (3094465412614,3111237498268)⟩,⟨powerIntervalFromScaled (327716824670199379/500000000000000000:ℚ) (5389994634983,5394854837038), powerIntervalFromScaled (13638742455871881/20000000000000000:ℚ) (5711814789695,5716481707385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2036809179165,2051799426794), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2154914959797,2170210631252)⟩,⟨powerIntervalFromScaled (374768168020999379/500000000000000000:ℚ) (6558829553240,6562865001643), powerIntervalFromScaled (15546999715995881/20000000000000000:ℚ) (6917929465380,6921647782795)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3955706188986,3972648471649), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688)⟩,⟨powerIntervalFromScaled (567966526547491451/1000000000000000000:ℚ) (4371024787496,4376303311855), powerIntervalFromScaled (119578618607791719/200000000000000000:ℚ) (4712034992692,4717208516205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14967085409/25697472000:ℚ) (3094465412614,3111237498268), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835)⟩,⟨powerIntervalFromScaled (657971622332791451/1000000000000000000:ℚ) (5420555719384,5425398744514), powerIntervalFromScaled (136803434135231719/200000000000000000:ℚ) (5737320816569,5741971265070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2154914959797,2170210631252), powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257)⟩,⟨powerIntervalFromScaled (750426109890591451/1000000000000000000:ℚ) (6570223283165,6574249101432), powerIntervalFromScaled (155594443191571719/200000000000000000:ℚ) (6926032064900,6929742907925)⟩⟩])))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4246905926622,4263699533383)⟩,⟨powerIntervalFromScaled (565770750280482913/1000000000000000000:ℚ) (4346325021071,4351609679323), powerIntervalFromScaled (595313673064550771/1000000000000000000:ℚ) (4682324756909,4687508898223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835), powerIntervalFromScaled (1028855169/1713164800:ℚ) (3307231303338,3324137800414)⟩,⟨powerIntervalFromScaled (659726923577382913/1000000000000000000:ℚ) (5441724196856,5446555176892), powerIntervalFromScaled (685315396815350771/1000000000000000000:ℚ) (5753258181159,5757898255000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2401933105124,2417772680442)⟩,⟨powerIntervalFromScaled (750363435574582913/1000000000000000000:ℚ) (6569420521304,6573447019020), powerIntervalFromScaled (777643111632450771/1000000000000000000:ℚ) (6921746137604,6925460935982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4246905926622,4263699533383), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430)⟩,⟨powerIntervalFromScaled (281354184703812257/500000000000000000:ℚ) (4311951088326,4317243942099), powerIntervalFromScaled (591868105187679593/1000000000000000000:ℚ) (4642730976974,4647928840787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1028855169/1713164800:ℚ) (3307231303338,3324137800414), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3416479524546,3433430245904)⟩,⟨powerIntervalFromScaled (330351478480112257/500000000000000000:ℚ) (5453506196030,5458330419960), powerIntervalFromScaled (685835567516079593/1000000000000000000:ℚ) (5759647857804,5764283754113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2401933105124,2417772680442), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756)⟩,⟨powerIntervalFromScaled (374675378337512257/500000000000000000:ℚ) (6556453961638,6560491414292), powerIntervalFromScaled (776365387337479593/1000000000000000000:ℚ) (6905114287518,6908844398289)⟩⟩])

private theorem secondLRLRLLChecked : secondLRLRLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (43/128:ℚ) (937520805680,947803546936)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430), powerIntervalFromScaled (141889406971/205579776000:ℚ) (4472640577555,4489255296580)⟩,⟨powerIntervalFromScaled (283220052160540517/500000000000000000:ℚ) (4353849732075,4359132543278), powerIntervalFromScaled (7278714919564651/12500000000000000:ℚ) (4533309704977,4538542919252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3416479524546,3433430245904), powerIntervalFromScaled (10521422753/17131648000:ℚ) (3471822096484,3488789042294)⟩,⟨powerIntervalFromScaled (333243364874840517/500000000000000000:ℚ) (5523489090339,5528272422319), powerIntervalFromScaled (8503984547620901/12500000000000000:ℚ) (5691994991289,5696674592012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756), powerIntervalFromScaled (649651937/1209292800:ℚ) (2596712790158,2612897806957)⟩,⟨powerIntervalFromScaled (377037926641690517/500000000000000000:ℚ) (6617024386865,6621010346732), powerIntervalFromScaled (9610988723405901/12500000000000000:ℚ) (6807921846286,6811740267203)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/128:ℚ) (937520805680,947803546936), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (141889406971/205579776000:ℚ) (4472640577555,4489255296580), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4549287651568,4565829563991)⟩,⟨powerIntervalFromScaled (70528023177059277/125000000000000000:ℚ) (4328954687811,4334243537279), powerIntervalFromScaled (579965507026954017/1000000000000000000:ℚ) (4506777633527,4512018842937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10521422753/17131648000:ℚ) (3471822096484,3488789042294), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3527644448687,3544623640161)⟩,⟨powerIntervalFromScaled (83293097224934277/125000000000000000:ℚ) (5521768112509,5526552465646), powerIntervalFromScaled (680047355134054017/1000000000000000000:ℚ) (5688673225514,5693354942060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1209292800:ℚ) (2596712790158,2612897806957), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2663461892366,2679749505864)⟩,⟨powerIntervalFromScaled (94104023903646777/125000000000000000:ℚ) (6601064951061,6605064557229), powerIntervalFromScaled (767558285766654017/1000000000000000000:ℚ) (6790819405517,6794653157547)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (41/128:ℚ) (845464418455,855144675722)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4549287651568,4565829563991), powerIntervalFromScaled (144120195097/205579776000:ℚ) (4626637383756,4643099795059)⟩,⟨powerIntervalFromScaled (561793832900576577/1000000000000000000:ℚ) (4301702563354,4306997783435), powerIntervalFromScaled (115483811567689621/200000000000000000:ℚ) (4477858162956,4483107827492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3527644448687,3544623640161), powerIntervalFromScaled (6406002077/10278988800:ℚ) (3583947181069,3600934599425)⟩,⟨powerIntervalFromScaled (666010352463976577/1000000000000000000:ℚ) (5517714322884,5522501078283), powerIntervalFromScaled (135916675625309621/200000000000000000:ℚ) (5682996040874,5687681367001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2663461892366,2679749505864), powerIntervalFromScaled (18839906173/34263296000:ℚ) (2731125306722,2747509042817)⟩,⟨powerIntervalFromScaled (751352908124776577/1000000000000000000:ℚ) (6582097769595,6586113520747), powerIntervalFromScaled (153200326751729621/200000000000000000:ℚ) (6770680694054,6774532418527)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/128:ℚ) (845464418455,855144675722), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (144120195097/205579776000:ℚ) (4626637383756,4643099795059), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487)⟩,⟨powerIntervalFromScaled (279574752257402891/500000000000000000:ℚ) (4272113018989,4277414871010), powerIntervalFromScaled (71832292961152113/125000000000000000:ℚ) (4446571974213,4451830479139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6406002077/10278988800:ℚ) (3583947181069,3600934599425), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574)⟩,⟨powerIntervalFromScaled (332741971203052891/500000000000000000:ℚ) (5511335269101,5516125795914), powerIntervalFromScaled (84865920494739613/125000000000000000:ℚ) (5674972167170,5679662580816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/34263296000:ℚ) (2731125306722,2747509042817), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659)⟩,⟨powerIntervalFromScaled (374819190098802891/500000000000000000:ℚ) (6560135931087,6564170276785), powerIntervalFromScaled (95526193924077113/125000000000000000:ℚ) (6747519626294,6751391912538)⟩⟩]))

private theorem secondLRLRLRChecked : secondLRLRLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) true)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split secondLRLRLL secondLRLRLR

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLRLLChecked secondLRLRLRChecked

private def secondLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (39/128:ℚ) (758515680315,767584182551)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487), powerIntervalFromScaled (146350983223/205579776000:ℚ) (4783448531494,4799731605372)⟩,⟨powerIntervalFromScaled (278145834780221109/500000000000000000:ℚ) (4240207143207,4245515811457), powerIntervalFromScaled (114336774992991553/200000000000000000:ℚ) (4412941174347,4418208824193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574), powerIntervalFromScaled (32495752511/51394944000:ℚ) (3697996167894,3714987824707)⟩,⟨powerIntervalFromScaled (332383023813471109/500000000000000000:ℚ) (5502639562183,5507435212724), powerIntervalFromScaled (135615971251151553/200000000000000000:ℚ) (5664611401094,5669308359497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659), powerIntervalFromScaled (57819022393/102789888000:ℚ) (2869202249736,2885758338081)⟩,⟨powerIntervalFromScaled (373844498144771109/500000000000000000:ℚ) (6535193998105,6539249331581), powerIntervalFromScaled (152436492410111553/200000000000000000:ℚ) (6721351595262,6725246973385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (758515680315,767584182551), powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549)⟩ ![
    ⟨⟨powerIntervalFromScaled (146350983223/205579776000:ℚ) (4783448531494,4799731605372), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4862911786675,4879094899275)⟩,⟨powerIntervalFromScaled (553220809390406281/1000000000000000000:ℚ) (4206007464239,4211323049988), powerIntervalFromScaled (56849617529903707/100000000000000000:ℚ) (4376989307997,4382266320593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/51394944000:ℚ) (3697996167894,3714987824707), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3755743604176,3772731193580)⟩,⟨powerIntervalFromScaled (663857179959906281/1000000000000000000:ℚ) (5491636876164,5496438981055), powerIntervalFromScaled (67704141165903707/100000000000000000:ℚ) (5651924606346,5656629541208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57819022393/102789888000:ℚ) (2869202249736,2885758338081), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2939619324976,2956251409956)⟩,⟨powerIntervalFromScaled (745505158322306281/1000000000000000000:ℚ) (6507288013146,6511366664112), powerIntervalFromScaled (75992080347483707/100000000000000000:ℚ) (6692193478823,6696114412535)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549), powerIntervalFromScaled (37/128:ℚ) (676631336345,685081420487)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4862911786675,4879094899275), powerIntervalFromScaled (8740104197/12092928000:ℚ) (4943081379463,4959157586309)⟩,⟨powerIntervalFromScaled (549937417935772819/1000000000000000000:ℚ) (4169537963081,4174860478644), powerIntervalFromScaled (113019156432842139/200000000000000000:ℚ) (4338741370355,4344027870907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3755743604176,3772731193580), powerIntervalFromScaled (10987164879/17131648000:ℚ) (3813973784412,3830953129649)⟩,⟨powerIntervalFromScaled (662757863601772819/1000000000000000000:ℚ) (5478337948566,5483147811926), powerIntervalFromScaled (135162520082822139/200000000000000000:ℚ) (5636923714630,5641638027316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2939619324976,2956251409956), powerIntervalFromScaled (59118326267/102789888000:ℚ) (3010957806224,3027658947670)⟩,⟨powerIntervalFromScaled (743087281799672819/1000000000000000000:ℚ) (6476435505822,6480539733317), powerIntervalFromScaled (151485005666822139/200000000000000000:ℚ) (6660063647137,6664012526593)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/128:ℚ) (676631336345,685081420487), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (8740104197/12092928000:ℚ) (4943081379463,4959157586309), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204)⟩,⟨powerIntervalFromScaled (546442002272701497/1000000000000000000:ℚ) (4130824088134,4136153450968), powerIntervalFromScaled (56148324750966269/100000000000000000:ℚ) (4298223821688,4303519836896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/17131648000:ℚ) (3813973784412,3830953129649), powerIntervalFromScaled (331943657/513949440:ℚ) (3872687290808,3889654176113)⟩,⟨powerIntervalFromScaled (661468635681801497/1000000000000000000:ℚ) (5462754581745,5467573476415), powerIntervalFromScaled (67439400701476269/100000000000000000:ℚ) (5619621727525,5624346784306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59118326267/102789888000:ℚ) (3010957806224,3027658947670), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432)⟩,⟨powerIntervalFromScaled (740435796349901497/1000000000000000000:ℚ) (6442655501309,6446787486564), powerIntervalFromScaled (75469560483356269/100000000000000000:ℚ) (6624981971340,6628961106019)⟩⟩]))

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (35/128:ℚ) (599766248036,607593950769)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204), powerIntervalFromScaled (6032502379/8223191040:ℚ) (5105543193838,5121384509389)⟩,⟨powerIntervalFromScaled (108547016646487291/200000000000000000:ℚ) (4089892771485,4095228798330), powerIntervalFromScaled (139414784612357079/250000000000000000:ℚ) (4255464603499,4260770055723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3872687290808,3889654176113), powerIntervalFromScaled (33427236763/51394944000:ℚ) (3931884702168,3948834872960)⟩,⟨powerIntervalFromScaled (131998009375067291/200000000000000000:ℚ) (5444899645144,5449728807952), powerIntervalFromScaled (168196557723607079/250000000000000000:ℚ) (5600032719317,5604769846653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432), powerIntervalFromScaled (20139210047/34263296000:ℚ) (3156405900982,3173223878581)⟩,⟨powerIntervalFromScaled (147510229262647291/200000000000000000:ℚ) (6405968530085,6410130369425), powerIntervalFromScaled (187933254344482079/250000000000000000:ℚ) (6586969833563,6590981445175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/128:ℚ) (599766248036,607593950769), powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096)⟩ ![
    ⟨⟨powerIntervalFromScaled (6032502379/8223191040:ℚ) (5105543193838,5121384509389), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5187837209431,5203550417062)⟩,⟨powerIntervalFromScaled (538817196059530639/1000000000000000000:ℚ) (4046772446937,4052114847998), powerIntervalFromScaled (276812019002448639/500000000000000000:ℚ) (4210493156392,4215807857861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/51394944000:ℚ) (3931884702168,3948834872960), powerIntervalFromScaled (5610017971/8565824000:ℚ) (3991566593935,4008495757000)⟩,⟨powerIntervalFromScaled (658322662065730639/1000000000000000000:ℚ) (5424787078479,5429627705540), powerIntervalFromScaled (335494943585948639/500000000000000000:ℚ) (5578171840762,5582922320629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/34263296000:ℚ) (3156405900982,3173223878581), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3230518932593,3247384463884)⟩,⟨powerIntervalFromScaled (734433791377330639/1000000000000000000:ℚ) (6366396639020,6370590336786), powerIntervalFromScaled (374268883645248639/500000000000000000:ℚ) (6546050138311,6550096353735)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5187837209431,5203550417062), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925)⟩,⟨powerIntervalFromScaled (32895729422328011/62500000000000000:ℚ) (3910326104911,3915684227266), powerIntervalFromScaled (553223673621130903/1000000000000000000:ℚ) (4206039321863,4211354901356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (3991566593935,4008495757000), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (40650298463771761/62500000000000000:ℚ) (5329601080132,5334494482446), powerIntervalFromScaled (672850735170730903/1000000000000000000:ℚ) (5600818217069,5605554862309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3230518932593,3247384463884), powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862)⟩,⟨powerIntervalFromScaled (45217738910221761/62500000000000000:ℚ) (6228013949591,6232316223115), powerIntervalFromScaled (748955501304930903/1000000000000000000:ℚ) (6551395226498,6555436942951)⟩⟩])

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (15/64:ℚ) (429247217480,435520273002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5524121336509,5539249617402)⟩,⟨powerIntervalFromScaled (103461026523688469/200000000000000000:ℚ) (3812607975102,3817973103468), powerIntervalFromScaled (13595715760089947/25000000000000000:ℚ) (4101954160280,4107288285218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4235150358682,4251951792562)⟩,⟨powerIntervalFromScaled (129206983020488469/200000000000000000:ℚ) (5277297057550,5282218407426), powerIntervalFromScaled (16701140253512447/25000000000000000:ℚ) (5542399593955,5547171653802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3536270128856,3553250847723)⟩,⟨powerIntervalFromScaled (143181001917268469/200000000000000000:ℚ) (6132800368652,6137174751103), powerIntervalFromScaled (18528277024074947/25000000000000000:ℚ) (6451508039878,6455632775711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (429247217480,435520273002), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5524121336509,5539249617402), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5696540476669,5711331958794)⟩,⟨powerIntervalFromScaled (253721809227218731/500000000000000000:ℚ) (3706749656695,3712118249996), powerIntervalFromScaled (533602730599770461/1000000000000000000:ℚ) (3989606845791,3994956663243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4235150358682,4251951792562), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121)⟩,⟨powerIntervalFromScaled (320459673960868731/500000000000000000:ℚ) (5216275292674,5221228292727), powerIntervalFromScaled (662499828382470461/1000000000000000000:ℚ) (5475217858693,5480029535474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3536270128856,3553250847723), powerIntervalFromScaled (649651937/1027898880:ℚ) (3694748217400,3711739980151)⟩,⟨powerIntervalFromScaled (353701408159368731/500000000000000000:ℚ) (6026540418608,6030992730707), powerIntervalFromScaled (732387851365070461/1000000000000000000:ℚ) (6340467566303,6344681944747)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5696540476669,5711331958794), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312)⟩,⟨powerIntervalFromScaled (478977220988163691/1000000000000000000:ℚ) (3406532057156,3411886055069), powerIntervalFromScaled (6602617986151213/12500000000000000:ℚ) (3930752280162,3936108485074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217)⟩,⟨powerIntervalFromScaled (622213556897663691/1000000000000000000:ℚ) (4995064212601,5000123133908), powerIntervalFromScaled (8273463775671213/12500000000000000:ℚ) (5467690342960,5472506384121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3694748217400,3711739980151), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822)⟩,⟨powerIntervalFromScaled (681387620737163691/1000000000000000000:ℚ) (5705082676488,5709753913432), powerIntervalFromScaled (9104858310237463/12500000000000000:ℚ) (6289880986867,6294135267126)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954)⟩,⟨powerIntervalFromScaled (83402330930506097/200000000000000000:ℚ) (2781575642390,2786770965227), powerIntervalFromScaled (127579999969902149/250000000000000000:ℚ) (3737528632646,3742896667555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217), powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250)⟩,⟨powerIntervalFromScaled (116170045684586097/200000000000000000:ℚ) (4516839003422,4522077207685), powerIntervalFromScaled (163450277437027149/250000000000000000:ℚ) (5370365278222,5375236379887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270)⟩,⟨powerIntervalFromScaled (124647955824186097/200000000000000000:ℚ) (5007121290844,5012174801272), powerIntervalFromScaled (178254839964102149/250000000000000000:ℚ) (6096669810430,6101070993945)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (224276854927512769/500000000000000000:ℚ) (3094692058318,3099989935168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (306378812312362769/500000000000000000:ℚ) (4884400660770,4889507249995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (327602537007462769/500000000000000000:ℚ) (5387244922947,5392106658121)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274)⟩,⟨powerIntervalFromScaled (1122262710363/5000000000000:ℚ) (1123878123120,1127466310720), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517)⟩,⟨powerIntervalFromScaled (1031587477483/10000000000000:ℚ) (360409230204,362160065459), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539), powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259109768905230903/1000000000000000000:ℚ) (1386591402901,1390592292214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807)⟩,⟨powerIntervalFromScaled (125034662255069097/1000000000000000000:ℚ) (477517129882,479640021695), powerIntervalFromScaled (360427304375517087/1000000000000000000:ℚ) (2247194615219,2252092382620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12585918272602,12599326703293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (238822460379917087/1000000000000000000:ℚ) (1230685277729,1234451020964)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520)⟩,⟨powerIntervalFromScaled (123254352324009201/1000000000000000000:ℚ) (467603104746,469696292427), powerIntervalFromScaled (59558209077911719/200000000000000000:ℚ) (1699621459115,1704019653554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075)⟩,⟨powerIntervalFromScaled (24159898910988281/200000000000000000:ℚ) (454041201183,456093255742), powerIntervalFromScaled (258733257152090799/1000000000000000000:ℚ) (1383644740096,1387641432074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12585918272602,12599326703293), powerIntervalFromScaled (14941994551/12848736000:ℚ) (13854282612289,13875208701401)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25120916415531719/200000000000000000:ℚ) (480704725641,482837103776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (176498026396588151/1000000000000000000:ℚ) (790693746703,793625040004), powerIntervalFromScaled (45830886161846823/125000000000000000:ℚ) (2304153014660,2309090633747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (10996457912515677/125000000000000000:ℚ) (285504277745,286988723493), powerIntervalFromScaled (239594875564111849/1000000000000000000:ℚ) (1236512757921,1240287788055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/12848736000:ℚ) (13854282612289,13875208701401), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (5410555670088151/1000000000000000000:ℚ) (4828550852,4882619374), powerIntervalFromScaled (25816296860496823/125000000000000000:ℚ) (995054493980,998408630713)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443)⟩,⟨powerIntervalFromScaled (262539269523747921/1000000000000000000:ℚ) (1413522520248,1417561349932), powerIntervalFromScaled (73313091752655673/200000000000000000:ℚ) (2303402556219,2308339663709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12702036227340,12716109006754)⟩,⟨powerIntervalFromScaled (21332770021124327/200000000000000000:ℚ) (378464583389,380276020515), powerIntervalFromScaled (189212300579552079/1000000000000000000:ℚ) (875394275764,878509190400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (31832944913/25697472000:ℚ) (15880005882013,15914042850494)⟩,⟨powerIntervalFromScaled (103505777120447921/1000000000000000000:ℚ) (362184348354,363941199316), powerIntervalFromScaled (42625906853675673/200000000000000000:ℚ) (1041910715170,1045352646289)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011)⟩,⟨powerIntervalFromScaled (143626180747078563/500000000000000000:ℚ) (1612351486634,1616648116618), powerIntervalFromScaled (15821493048611971/40000000000000000:ℚ) (2574543253764,2579642842220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12702036227340,12716109006754), powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506)⟩,⟨powerIntervalFromScaled (3868072793408029/40000000000000000:ℚ) (327890221629,329528521582), powerIntervalFromScaled (91456990053221437/500000000000000000:ℚ) (833095020534,836119809016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/25697472000:ℚ) (15880005882013,15914042850494), powerIntervalFromScaled (649651937/513949440:ℚ) (16588317358754,16627231323105)⟩,⟨powerIntervalFromScaled (67441492680428563/500000000000000000:ℚ) (533530882609,535816117443), powerIntervalFromScaled (9968635308987971/40000000000000000:ℚ) (1309823031716,1313711525981)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332)⟩,⟨powerIntervalFromScaled (77669616373645279/250000000000000000:ℚ) (1808298065994,1812813625066), powerIntervalFromScaled (423251004312259183/1000000000000000000:ℚ) (2842671659494,2847890859363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13609092072635,13628521126109)⟩,⟨powerIntervalFromScaled (88398472710040817/1000000000000000000:ℚ) (287533007418,289025016858), powerIntervalFromScaled (44573615397929721/250000000000000000:ℚ) (802495146102,805452787930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16588317358754,16627231323105), powerIntervalFromScaled (649651937/503872000:ℚ) (17313254236198,17357305667332)⟩,⟨powerIntervalFromScaled (41350203726245279/250000000000000000:ℚ) (719034150338,721799777702), powerIntervalFromScaled (284479981412259183/1000000000000000000:ℚ) (1589636672853,1593905750943)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122)⟩,⟨powerIntervalFromScaled (177271746633399331/500000000000000000:ℚ) (2193730057661,2198588501700), powerIntervalFromScaled (104042911780507789/250000000000000000:ℚ) (2773382385582,2778574358456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13609092072635,13628521126109), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13841112150636,13861957309243)⟩,⟨powerIntervalFromScaled (26333388691467211/250000000000000000:ℚ) (371579155304,373367633870), powerIntervalFromScaled (76814476862900669/500000000000000000:ℚ) (645416756061,648001291427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17313254236198,17357305667332), powerIntervalFromScaled (66914149511/51394944000:ℚ) (17681973722565,17728692872687)⟩,⟨powerIntervalFromScaled (108393631315249331/500000000000000000:ℚ) (1068173955125,1071663739983), powerIntervalFromScaled (70335000394632789/250000000000000000:ℚ) (1564033540475,1568270994779)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908)⟩,⟨powerIntervalFromScaled (36574845233594209/100000000000000000:ℚ) (2295895789893,2300827760268), powerIntervalFromScaled (428587987267583147/1000000000000000000:ℚ) (2895263795648,2900502013249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13841112150636,13861957309243), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860)⟩,⟨powerIntervalFromScaled (102873509837216853/1000000000000000000:ℚ) (358952254792,360698142937), powerIntervalFromScaled (15217145064795791/100000000000000000:ℚ) (636478484566,639040223282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66914149511/51394944000:ℚ) (17681973722565,17728692872687), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448)⟩,⟨powerIntervalFromScaled (23191470654494209/100000000000000000:ℚ) (1178959249823,1182640771324), powerIntervalFromScaled (297805525921583147/1000000000000000000:ℚ) (1699742369418,1704140699954)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999)⟩,⟨powerIntervalFromScaled (75324596196347669/200000000000000000:ℚ) (2396444523243,2401442374758), powerIntervalFromScaled (8813533630655139/20000000000000000:ℚ) (3015510490702,3020786994178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14311478172898,14335249433663)⟩,⟨powerIntervalFromScaled (2016836558016861/20000000000000000:ℚ) (348628799057,350339384311), powerIntervalFromScaled (30228604869632331/200000000000000000:ℚ) (630195351297,632740955476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448), powerIntervalFromScaled (4547563559/3426329600:ℚ) (18431947360515,18484202506252)⟩,⟨powerIntervalFromScaled (49363981127087669/200000000000000000:ℚ) (1291441417997,1295302039057), powerIntervalFromScaled (6281069587161139/20000000000000000:ℚ) (1837108936795,1841653986708)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317)⟩,⟨powerIntervalFromScaled (193582471812584777/500000000000000000:ℚ) (2495210274688,2500266842499), powerIntervalFromScaled (226217692339779763/500000000000000000:ℚ) (3133949611803,3139256984778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14311478172898,14335249433663), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268)⟩,⟨powerIntervalFromScaled (49620499962670237/500000000000000000:ℚ) (340562076277,342244765235), powerIntervalFromScaled (75272972962815223/500000000000000000:ℚ) (626556584763,629092803083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3426329600:ℚ) (18431947360515,18484202506252), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18813214381892,18868338828294)⟩,⟨powerIntervalFromScaled (130750486418034777/500000000000000000:ℚ) (1405351708356,1409379106903), powerIntervalFromScaled (165040891038629763/500000000000000000:ℚ) (1975882725279,1980560761844)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (85/128:ℚ) (4113328878855,4130202498758)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20197935359094,20263778807312)⟩,⟨powerIntervalFromScaled (204644409374979549/500000000000000000:ℚ) (2706537721686,2711701035176), powerIntervalFromScaled (223296210331173427/500000000000000000:ℚ) (3074916087302,3080208905920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14669798099293,14695846897119)⟩,⟨powerIntervalFromScaled (55100385178476573/500000000000000000:ℚ) (396964425843,398836649509), powerIntervalFromScaled (69232935726470451/500000000000000000:ℚ) (554391082062,556734525988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18813214381892,18868338828294), powerIntervalFromScaled (46125287527/34263296000:ℚ) (19005420733090,19062005377854)⟩,⟨powerIntervalFromScaled (143936316303379549/500000000000000000:ℚ) (1617447469311,1621750216054), powerIntervalFromScaled (163207538858273427/500000000000000000:ℚ) (1943854828962,1948503473892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4113328878855,4130202498758), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20197935359094,20263778807312), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803)⟩,⟨powerIntervalFromScaled (414428164990685147/1000000000000000000:ℚ) (2756401262248,2761586179520), powerIntervalFromScaled (90420256268140101/200000000000000000:ℚ) (3130564481898,3135871064423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14669798099293,14695846897119), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14790296069240,14817119983459)⟩,⟨powerIntervalFromScaled (21966797198739899/200000000000000000:ℚ) (395033008293,396898945742), powerIntervalFromScaled (138385560989414853/1000000000000000000:ℚ) (553920732615,556262876874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46125287527/34263296000:ℚ) (19005420733090,19062005377854), powerIntervalFromScaled (69512757259/51394944000:ℚ) (19198676699012,19256738658285)⟩,⟨powerIntervalFromScaled (295176702390285147/1000000000000000000:ℚ) (1677836758211,1682210225899), powerIntervalFromScaled (66825576297780101/200000000000000000:ℚ) (2011416173831,2016125932788)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20541385086941,20609956928101)⟩,⟨powerIntervalFromScaled (209741693018493349/500000000000000000:ℚ) (2805728700147,2810933693912), powerIntervalFromScaled (457526183225170927/1000000000000000000:ℚ) (3185672424135,3190991214785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14790296069240,14817119983459), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14911323571915,14938930613268)⟩,⟨powerIntervalFromScaled (109576448258129073/1000000000000000000:ℚ) (393678645676,395540166821), powerIntervalFromScaled (69207077429006651/500000000000000000:ℚ) (554088182117,556430789139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (19198676699012,19256738658285), powerIntervalFromScaled (27935033291/20557977600:ℚ) (19392983066554,19452539519318)⟩,⟨powerIntervalFromScaled (151211954059593349/500000000000000000:ℚ) (1738443665791,1742884918178), powerIntervalFromScaled (341784442346870927/1000000000000000000:ℚ) (2079202884688,2083970632134)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20541385086941,20609956928101), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819)⟩,⟨powerIntervalFromScaled (424454230905582113/1000000000000000000:ℚ) (2854501939086,2859725539690), powerIntervalFromScaled (92573370849820559/200000000000000000:ℚ) (3240221047827,3245550553145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14911323571915,14938930613268), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437)⟩,⟨powerIntervalFromScaled (21885689417819441/200000000000000000:ℚ) (392900990123,394759972410), powerIntervalFromScaled (138551920597017887/1000000000000000000:ℚ) (554895181069,557240017270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/20557977600:ℚ) (19392983066554,19452539519318), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393)⟩,⟨powerIntervalFromScaled (309614028866882113/1000000000000000000:ℚ) (1799241423525,1803747574275), powerIntervalFromScaled (69876904101300559/200000000000000000:ℚ) (2147188481462,2152011147283)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20887946710793,20959298828883)⟩,⟨powerIntervalFromScaled (214670225666678393/500000000000000000:ℚ) (2902703293987,2907944088664), powerIntervalFromScaled (468123025293737637/1000000000000000000:ℚ) (3294191887546,3299530675657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437), powerIntervalFromScaled (48865293/40309760:ℚ) (15154968453487,15184165881785)⟩,⟨powerIntervalFromScaled (109390269416062363/1000000000000000000:ℚ) (392700468784,394558796052), powerIntervalFromScaled (69399561483821607/500000000000000000:ℚ) (556344165228,558692999665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393), powerIntervalFromScaled (140974470329/102789888000:ℚ) (19784750138690,19847347365689)⟩,⟨powerIntervalFromScaled (158373423138578393/500000000000000000:ℚ) (1860204052986,1864772266292), powerIntervalFromScaled (356927878974337637/1000000000000000000:ℚ) (2215347199205,2220221769145)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20887946710793,20959298828883), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543)⟩,⟨powerIntervalFromScaled (10853545042945847/25000000000000000:ℚ) (2950315480831,2955572112942), powerIntervalFromScaled (118323607530920569/250000000000000000:ℚ) (3347566869057,3352913568913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15154968453487,15184165881785), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15277586468886,15307591207060)⟩,⟨powerIntervalFromScaled (27365549806154431/250000000000000000:ℚ) (393078294101,394937855440), powerIntervalFromScaled (3478900600319153/25000000000000000:ℚ) (558438259708,560792862709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140974470329/102789888000:ℚ) (19784750138690,19847347365689), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19982212401765,20046356034152)⟩,⟨powerIntervalFromScaled (8095553612688347/25000000000000000:ℚ) (1921306320703,1925933811814), powerIntervalFromScaled (91103570871145569/250000000000000000:ℚ) (2283653950062,2288577466078)⟩⟩])

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21237624089666,21311808678387)⟩,⟨powerIntervalFromScaled (109714509765324573/250000000000000000:ℚ) (2997321607122,3002592775376), powerIntervalFromScaled (119595201331233163/250000000000000000:ℚ) (3400328300326,3405681600928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15277586468886,15307591207060), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15400735290031,15431555448949)⟩,⟨powerIntervalFromScaled (27411129404716837/250000000000000000:ℚ) (394036471831,395899160436), powerIntervalFromScaled (34905720778550427/250000000000000000:ℚ) (561181281493,563543423283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19982212401765,20046356034152), powerIntervalFromScaled (47424591401/34263296000:ℚ) (20180728183476,20246435649521)⟩,⟨powerIntervalFromScaled (82709927543424573/250000000000000000:ℚ) (1982523696969,1987207732615), powerIntervalFromScaled (92960875609583163/250000000000000000:ℚ) (2352084288378,2357053848922)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932), powerIntervalFromScaled (183/256:ℚ) (4826564785736,4842794368817)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21237624089666,21311808678387), powerIntervalFromScaled (583819816889/411159552000:ℚ) (21325530720956,21400431618734)⟩,⟨powerIntervalFromScaled (449955330789475727/1000000000000000000:ℚ) (3108849368281,3114150752953), powerIntervalFromScaled (474499764183616869/1000000000000000000:ℚ) (3360046290668,3365394660573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15400735290031,15431555448949), powerIntervalFromScaled (25154170493/20557977600:ℚ) (15462508851473,15493739770112)⟩,⟨powerIntervalFromScaled (116169420678583131/1000000000000000000:ℚ) (428809071321,430783006138), powerIntervalFromScaled (133733549174024273/1000000000000000000:ℚ) (526892508379,529158971236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47424591401/34263296000:ℚ) (20180728183476,20246435649521), powerIntervalFromScaled (285197200343/205579776000:ℚ) (20280381385104,20346877322905)⟩,⟨powerIntervalFromScaled (344265740170475727/1000000000000000000:ℚ) (2101322882884,2106108849766), powerIntervalFromScaled (369144334600716869/1000000000000000000:ℚ) (2327148414319,2332101537306)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4826564785736,4842794368817), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (583819816889/411159552000:ℚ) (21325530720956,21400431618734), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350)⟩,⟨powerIntervalFromScaled (226139793022062461/500000000000000000:ℚ) (3132370918360,3137677923363), powerIntervalFromScaled (59618550451542127/125000000000000000:ℚ) (3385443466723,3390795026871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25154170493/20557977600:ℚ) (15462508851473,15493739770112), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084)⟩,⟨powerIntervalFromScaled (14546373689282873/125000000000000000:ℚ) (429898009449,431875359618), powerIntervalFromScaled (67011300452087539/500000000000000000:ℚ) (528559401320,530830589253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (285197200343/205579776000:ℚ) (20280381385104,20346877322905), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20380298255563,20447587045354)⟩,⟨powerIntervalFromScaled (173882326229462461/500000000000000000:ℚ) (2132640164850,2137451346282), powerIntervalFromScaled (46597727526592127/125000000000000000:ℚ) (2360772481230,2365747678139)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (185/256:ℚ) (4941763142172,4957841155536)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350), powerIntervalFromScaled (117210121003/82231910400:ℚ) (21501929145424,21578272524596)⟩,⟨powerIntervalFromScaled (28411403085410051/62500000000000000:ℚ) (3155731238888,3161043570695), powerIntervalFromScaled (3835004940179421/8000000000000000:ℚ) (3410678064828,3416032519570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084), powerIntervalFromScaled (126236594591/102789888000:ℚ) (15586454472987,15618513025280)⟩,⟨powerIntervalFromScaled (932802659273379/8000000000000000:ℚ) (431138054146,433119288684), powerIntervalFromScaled (8396204125002449/62500000000000000:ℚ) (530387445363,532663806343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20380298255563,20447587045354), powerIntervalFromScaled (95498834739/68526592000:ℚ) (20480478890857,20548564920569)⟩,⟨powerIntervalFromScaled (21953064767978801/62500000000000000:ℚ) (2163972716550,2168808453119), powerIntervalFromScaled (3011238856957821/8000000000000000:ℚ) (2394414323166,2399410906246)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4941763142172,4957841155536), powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067)⟩ ![
    ⟨⟨powerIntervalFromScaled (117210121003/82231910400:ℚ) (21501929145424,21578272524596), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21590421057647,21667490618729)⟩,⟨powerIntervalFromScaled (456863891233498477/1000000000000000000:ℚ) (3178928348807,3184245720594), powerIntervalFromScaled (120445343523326433/250000000000000000:ℚ) (3435748020867,3441105081667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126236594591/102789888000:ℚ) (15586454472987,15618513025280), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15648626611631,15681102044050)⟩,⟨powerIntervalFromScaled (29214370843648567/250000000000000000:ℚ) (432529799010,434515386896), powerIntervalFromScaled (134683576010201523/1000000000000000000:ℚ) (532377342883,534659324454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95498834739/68526592000:ℚ) (20480478890857,20548564920569), powerIntervalFromScaled (8445475181/6046464000:ℚ) (20580923386812,20649811052058)⟩,⟨powerIntervalFromScaled (354718865776798477/1000000000000000000:ℚ) (2195317720338,2200177359278), powerIntervalFromScaled (95003354356551433/250000000000000000:ℚ) (2428071094561,2433088383083)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067), powerIntervalFromScaled (187/256:ℚ) (5058427868245,5074339787460)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21590421057647,21667490618729), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21679108182402,21756907225909)⟩,⟨powerIntervalFromScaled (22956194113631163/50000000000000000:ℚ) (3201960289427,3207282421027), powerIntervalFromScaled (484165641666773867/1000000000000000000:ℚ) (3460651292918,3466010678299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15648626611631,15681102044050), powerIntervalFromScaled (42234112239/34263296000:ℚ) (15710931687816,15743826046680)⟩,⟨powerIntervalFromScaled (117142476256126133/1000000000000000000:ℚ) (434073886300,436064296393), powerIntervalFromScaled (6752778116448837/50000000000000000:ℚ) (534529840395,536817889586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6046464000:ℚ) (20580923386812,20649811052058), powerIntervalFromScaled (287795808091/205579776000:ℚ) (20681631839067,20751325543132)⟩,⟨powerIntervalFromScaled (17908705759456163/50000000000000000:ℚ) (2226672393936,2231555289138), powerIntervalFromScaled (383607473389073867/1000000000000000000:ℚ) (2461739983810,2466777304073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5058427868245,5074339787460), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21679108182402,21756907225909), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192)⟩,⟨powerIntervalFromScaled (461362393261563117/1000000000000000000:ℚ) (3224825124216,3230151742063), powerIntervalFromScaled (97305677749015919/200000000000000000:ℚ) (3485385861023,3490747296517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42234112239/34263296000:ℚ) (15710931687816,15743826046680), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15773369740674,15806685075391)⟩,⟨powerIntervalFromScaled (23491068947004081/200000000000000000:ℚ) (435771006852,437766707809), powerIntervalFromScaled (135455256197036883/1000000000000000000:ℚ) (536845728419,539140291652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (287795808091/205579776000:ℚ) (20681631839067,20751325543132), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20782604343082,20853108496911)⟩,⟨powerIntervalFromScaled (361614758928063117/1000000000000000000:ℚ) (2258033989589,2262939501608), powerIntervalFromScaled (77437399483395919/200000000000000000:ℚ) (2495418212491,2500474897823)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (189/256:ℚ) (5176561646935,5192292764602)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192), powerIntervalFromScaled (590512181267/411159552000:ℚ) (21857068306555,21936336235532)⟩,⟨powerIntervalFromScaled (231789697562998531/500000000000000000:ℚ) (3247520938572,3252851775646), powerIntervalFromScaled (488869583988521829/1000000000000000000:ℚ) (3509949726976,3515312945069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15773369740674,15806685075391), powerIntervalFromScaled (127168078843/102789888000:ℚ) (15835940809281,15869679172340)⟩,⟨powerIntervalFromScaled (117796122330678171/1000000000000000000:ℚ) (437621899966,439623360160), powerIntervalFromScaled (67941344352001469/500000000000000000:ℚ) (539325841329,541627364331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20782604343082,20853108496911), powerIntervalFromScaled (57819022393/41115955200:ℚ) (20883840994135,20955160016320)⟩,⟨powerIntervalFromScaled (182520385768398531/500000000000000000:ℚ) (2289399793256,2294327289314), powerIntervalFromScaled (390751962067321829/1000000000000000000:ℚ) (2529103034603,2534178425368)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5176561646935,5192292764602), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (21857068306555,21936336235532), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21946341424242,22026348765787)⟩,⟨powerIntervalFromScaled (232887429469019049/500000000000000000:ℚ) (3270045839610,3275380635389), powerIntervalFromScaled (98237839243097397/200000000000000000:ℚ) (3534340914128,3539705654209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127168078843/102789888000:ℚ) (15835940809281,15869679172340), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15898644932651,15932808379620)⟩,⟨powerIntervalFromScaled (23632968480242603/200000000000000000:ℚ) (439627353254,441635040690), powerIntervalFromScaled (68168945394680951/500000000000000000:ℚ) (541971057177,544279984885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57819022393/41115955200:ℚ) (20883840994135,20955160016320), powerIntervalFromScaled (144872381951/102789888000:ℚ) (20985341887324,21057480204092)⟩,⟨powerIntervalFromScaled (184226063848019049/500000000000000000:ℚ) (2320767123823,2325715977814), powerIntervalFromScaled (78860468009197397/200000000000000000:ℚ) (2562791735850,2567885179444)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (191/256:ℚ) (5296167137510,5311702564614)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21946341424242,22026348765787), powerIntervalFromScaled (592742969393/411159552000:ℚ) (22035809991038,22116560064711)⟩,⟨powerIntervalFromScaled (233974377957621917/500000000000000000:ℚ) (3292397955967,3297736456368), powerIntervalFromScaled (493487194398829757/1000000000000000000:ℚ) (3558557467172,3563923475477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15898644932651,15932808379620), powerIntervalFromScaled (127633820969/102789888000:ℚ) (15961482149737,15996072739258)⟩,⟨powerIntervalFromScaled (118561538146470243/1000000000000000000:ℚ) (441788202472,443802584702), powerIntervalFromScaled (68410446621928083/500000000000000000:ℚ) (544782297489,547099073959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (20985341887324,21057480204092), powerIntervalFromScaled (96798138613/68526592000:ℚ) (21087107117568,21160069162769)⟩,⟨powerIntervalFromScaled (185924401111721917/500000000000000000:ℚ) (2352133332358,2357102924850), powerIntervalFromScaled (397838104204629757/1000000000000000000:ℚ) (2596481632930,2601592483787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5296167137510,5311702564614), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (22035809991038,22116560064711), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960)⟩,⟨powerIntervalFromScaled (94020211483692221/200000000000000000:ℚ) (3314575437587,3319917394915), powerIntervalFromScaled (49576354766613481/100000000000000000:ℚ) (3582597451961,3587964481519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127633820969/102789888000:ℚ) (15961482149737,15996072739258), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221)⟩,⟨powerIntervalFromScaled (11898624260776519/100000000000000000:ℚ) (444105331304,446126875341), powerIntervalFromScaled (27466345342327779/200000000000000000:ℚ) (547760527048,550085595361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96798138613/68526592000:ℚ) (21087107117568,21160069162769), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702)⟩,⟨powerIntervalFromScaled (75046154014292221/200000000000000000:ℚ) (2383495801384,2388485519618), powerIntervalFromScaled (40135922754033481/100000000000000000:ℚ) (2630170072878,2635297692464)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (193/256:ℚ) (5417246975982,5432571643221)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960), powerIntervalFromScaled (594973757519/411159552000:ℚ) (22215333707505,22297579223090)⟩,⟨powerIntervalFromScaled (472231734950911051/1000000000000000000:ℚ) (3336576455542,3341921628431), powerIntervalFromScaled (99603645059339511/200000000000000000:ℚ) (3606458955306,3611826765888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221), powerIntervalFromScaled (8539970873/6852659200:ℚ) (16087556020578,16123007083408)⟩,⟨powerIntervalFromScaled (23887797734300489/200000000000000000:ℚ) (446579671136,448608843365), powerIntervalFromScaled (137870421690988949/1000000000000000000:ℚ) (550906753644,553240555810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702), powerIntervalFromScaled (291693719713/205579776000:ℚ) (21291430968005,21366053802052)⟩,⟨powerIntervalFromScaled (378598006326411051/1000000000000000000:ℚ) (2414851944183,2419861182073), powerIntervalFromScaled (80973136638579511/200000000000000000:ℚ) (2663854432399,2668998189211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5417246975982,5432571643221), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (22215333707505,22297579223090), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22305388974718,22388387209559)⟩,⟨powerIntervalFromScaled (474340760156935889/1000000000000000000:ℚ) (3358399201835,3363747355198), powerIntervalFromScaled (250125598360692921/500000000000000000:ℚ) (3630140084808,3635508442870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8539970873/6852659200:ℚ) (16087556020578,16123007083408), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16150792751943,16186677151660)⟩,⟨powerIntervalFromScaled (59959904534257079/500000000000000000:ℚ) (449212200783,451249466875), powerIntervalFromScaled (138437008535764111/1000000000000000000:ℚ) (554222027814,556565004677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291693719713/205579776000:ℚ) (21291430968005,21366053802052), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21393989777146,21469449686792)⟩,⟨powerIntervalFromScaled (381950486206935889/1000000000000000000:ℚ) (2446199204123,2451227362255), powerIntervalFromScaled (204178722222342921/500000000000000000:ℚ) (2697532117262,2702691386824)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (195/256:ℚ) (5539803775552,5554902434640)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22305388974718,22388387209559), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22395639926124,22479394218725)⟩,⟨powerIntervalFromScaled (5955351310248523/12500000000000000:ℚ) (3380041889217,3385392794188), powerIntervalFromScaled (1962743873123959/3906250000000000:ℚ) (3653638968664,3659007647290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16150792751943,16186677151660), powerIntervalFromScaled (7562665013/6046464000:ℚ) (16214162732246,16250482539750)⟩,⟨powerIntervalFromScaled (3763398011805203/31250000000000000:ℚ) (452003946210,454049771030), powerIntervalFromScaled (1737893968220227/12500000000000000:ℚ) (557707442557,560060033696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21393989777146,21469449686792), powerIntervalFromScaled (292993023587/205579776000:ℚ) (21496813301240,21573114750706)⟩,⟨powerIntervalFromScaled (4816102313283523/12500000000000000:ℚ) (2477535054017,2482581539644), powerIntervalFromScaled (12869827647432297/31250000000000000:ℚ) (2731200561678,2736374726536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5539803775552,5554902434640), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22395639926124,22479394218725), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850)⟩,⟨powerIntervalFromScaled (478493740861396977/1000000000000000000:ℚ) (3401502751014,3406856184892), powerIntervalFromScaled (985648241054251/1953125000000000:ℚ) (3676953755507,3682322534357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562665013/6046464000:ℚ) (16214162732246,16250482539750), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16277666000145,16314423289390)⟩,⟨powerIntervalFromScaled (945045336142371/7812500000000000:ℚ) (454955980208,457010827724), powerIntervalFromScaled (139653978526403023/1000000000000000000:ℚ) (561364133029,563726776660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (292993023587/205579776000:ℚ) (21496813301240,21573114750706), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21599901634318,21677049095389)⟩,⟨powerIntervalFromScaled (388611078372996977/1000000000000000000:ℚ) (2508856995495,2513921222533), powerIntervalFromScaled (12978024299177391/31250000000000000:ℚ) (2764857227727,2770045677444)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (197/256:ℚ) (5663840127038,5678697351991)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850), powerIntervalFromScaled (599435333771/411159552000:ℚ) (22576729115582,22662005558094)⟩,⟨powerIntervalFromScaled (480537640339626921/1000000000000000000:ℚ) (3422780040948,3428135787141), powerIntervalFromScaled (253409785147767951/500000000000000000:ℚ) (3700082614225,3705451279477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16277666000145,16314423289390), powerIntervalFromScaled (129031047347/102789888000:ℚ) (16341302594237,16378499442231)⟩,⟨powerIntervalFromScaled (60765520645382049/500000000000000000:ℚ) (458069422054,460133755243), powerIntervalFromScaled (140304421672173079/1000000000000000000:ℚ) (565193276220,567566409097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21599901634318,21677049095389), powerIntervalFromScaled (98097442487/68526592000:ℚ) (21703254870241,21781252822252)⟩,⟨powerIntervalFromScaled (391919141745126921/1000000000000000000:ℚ) (2540162558399,2545243947423), powerIntervalFromScaled (209372148355667951/500000000000000000:ℚ) (2798499604798,2803701735948)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5663840127038,5678697351991), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (599435333771/411159552000:ℚ) (22576729115582,22662005558094), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22667567470439,22753610014524)⟩,⟨powerIntervalFromScaled (482559775448212689/1000000000000000000:ℚ) (3443872032973,3449229880945), powerIntervalFromScaled (254482707083225889/500000000000000000:ℚ) (3723023733807,3728392078101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129031047347/102789888000:ℚ) (16341302594237,16378499442231), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16405072553063,16442711039859)⟩,⟨powerIntervalFromScaled (61062241650024111/500000000000000000:ℚ) (461345437149,463419717902), powerIntervalFromScaled (140982876686287311/1000000000000000000:ℚ) (569196090613,571580147925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98097442487/68526592000:ℚ) (21703254870241,21781252822252), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21806873102691,21885726032518)⟩,⟨powerIntervalFromScaled (395212350914112689/1000000000000000000:ℚ) (2571449300218,2576547278452), powerIntervalFromScaled (211088507982925889/500000000000000000:ℚ) (2832125209039,2837340425196)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (199/256:ℚ) (5789358599298,5803958787692)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22667567470439,22753610014524), powerIntervalFromScaled (601666121897/411159552000:ℚ) (22758601743100,22845413746105)⟩,⟨powerIntervalFromScaled (121140029628665213/250000000000000000:ℚ) (3464777021112,3470136766319), powerIntervalFromScaled (102217880239003463/200000000000000000:ℚ) (3745775323174,3751143145558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16405072553063,16442711039859), powerIntervalFromScaled (43165596491/34263296000:ℚ) (16468975915105,16507058123800)⟩,⟨powerIntervalFromScaled (24549232207096537/200000000000000000:ℚ) (464785236624,466869925652), powerIntervalFromScaled (35422343305734787/250000000000000000:ℚ) (573373835831,575769251101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21806873102691,21885726032518), powerIntervalFromScaled (59118326267/41115955200:ℚ) (21910756425178,21990468827225)⟩,⟨powerIntervalFromScaled (99622670434965213/250000000000000000:ℚ) (2602714805507,2607828806821), powerIntervalFromScaled (85118981861403463/200000000000000000:ℚ) (2865731582835,2870959294566)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5789358599298,5803958787692), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (601666121897/411159552000:ℚ) (22758601743100,22845413746105), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710)⟩,⟨powerIntervalFromScaled (121634660499926307/250000000000000000:ℚ) (3485493319299,3490854763140), powerIntervalFromScaled (256595750843381919/500000000000000000:ℚ) (3768335611039,3773702716909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43165596491/34263296000:ℚ) (16468975915105,16507058123800), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515)⟩,⟨powerIntervalFromScaled (61698053166368081/500000000000000000:ℚ) (468390076934,470485633668), powerIntervalFromScaled (35605985199948693/250000000000000000:ℚ) (577727812253,580135017233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59118326267/41115955200:ℚ) (21910756425178,21990468827225), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226)⟩,⟨powerIntervalFromScaled (100438527551876307/250000000000000000:ℚ) (2633956685365,2639086150263), powerIntervalFromScaled (214498975419181919/500000000000000000:ℚ) (2899316294304,2904555919163)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (201/256:ℚ) (5916361739630,5930689113844)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710), powerIntervalFromScaled (603896910023/411159552000:ℚ) (22941258274438,23029619286111)⟩,⟨powerIntervalFromScaled (122123829623681491/250000000000000000:ℚ) (3506019261219,3511382210973), powerIntervalFromScaled (25763584304366549/50000000000000000:ℚ) (3790702845739,3796069046783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515), powerIntervalFromScaled (129962531599/102789888000:ℚ) (16597183002471,16636158916406)⟩,⟨powerIntervalFromScaled (6203717544158451/50000000000000000:ℚ) (472161259423,474268141916), powerIntervalFromScaled (35796652200118509/250000000000000000:ℚ) (582259360636,584678785206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226), powerIntervalFromScaled (296890935209/205579776000:ℚ) (22119318713446,22200763573193)⟩,⟨powerIntervalFromScaled (101250653106281491/250000000000000000:ℚ) (2665172576904,2670316952515), powerIntervalFromScaled (21619305739776549/50000000000000000:ℚ) (2932876936806,2938127899316)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5916361739630,5930689113844), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (603896910023/411159552000:ℚ) (22941258274438,23029619286111), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23032880649195,23122021219986)⟩,⟨powerIntervalFromScaled (490430120722136767/1000000000000000000:ℚ) (3526353200168,3531717468939), powerIntervalFromScaled (51732992498226453/100000000000000000:ℚ) (3812875295101,3818240409241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129962531599/102789888000:ℚ) (16597183002471,16636158916406), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16661486804469,16700912707812)⟩,⟨powerIntervalFromScaled (12478092623513547/100000000000000000:ℚ) (476100129875,478218794699), powerIntervalFromScaled (143977406474563233/1000000000000000000:ℚ) (586969861706,589401933761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296890935209/205579776000:ℚ) (22119318713446,22200763573193), powerIntervalFromScaled (148770293573/102789888000:ℚ) (22223997865386,22306315725610)⟩,⟨powerIntervalFromScaled (408236164622936767/1000000000000000000:ℚ) (2696360142746,2701518882814), powerIntervalFromScaled (43575937554466453/100000000000000000:ℚ) (2966411128463,2971672860112)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (203/256:ℚ) (6044852074174,6058890682605)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23032880649195,23122021219986), powerIntervalFromScaled (606127698149/411159552000:ℚ) (23124699173911,23214622679917)⟩,⟨powerIntervalFromScaled (98468604306563351/200000000000000000:ℚ) (3546493508901,3551858915559), powerIntervalFromScaled (259683094547562449/500000000000000000:ℚ) (3834851246292,3840215097629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16661486804469,16700912707812), powerIntervalFromScaled (5217130949/4111595520:ℚ) (16725924163028,16765802151011)⟩,⟨powerIntervalFromScaled (62757931897737551/500000000000000000:ℚ) (480208078040,482338980185), powerIntervalFromScaled (28959272587956649/200000000000000000:ℚ) (591860735741,594305881088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (22223997865386,22306315725610), powerIntervalFromScaled (5846867433/4030976000:ℚ) (22328942479683,22412137864783)⟩,⟨powerIntervalFromScaled (82290948630383351/200000000000000000:ℚ) (2727517070534,2732689635410), powerIntervalFromScaled (219558853790862449/500000000000000000:ℚ) (2999916511711,3005188450935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6044852074174,6058890682605), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (606127698149/411159552000:ℚ) (23124699173911,23214622679917), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389)⟩,⟨powerIntervalFromScaled (9884679878109443/20000000000000000:ℚ) (3566438579491,3571804948614), powerIntervalFromScaled (260690224643186097/500000000000000000:ℚ) (3856629005688,3861991424441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5217130949/4111595520:ℚ) (16725924163028,16765802151011), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16790495116342,16830827287220)⟩,⟨powerIntervalFromScaled (63139597415263903/500000000000000000:ℚ) (484486537151,486630129920), powerIntervalFromScaled (2912870143656557/20000000000000000:ℚ) (596933442138,599392084388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4030976000:ℚ) (22328942479683,22412137864783), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22434152648992,22518230090834)⟩,⟨powerIntervalFromScaled (8293166489653443/20000000000000000:ℚ) (2758641072466,2763826929089), powerIntervalFromScaled (221230542765436097/500000000000000000:ℚ) (3033390752846,3038672345020)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (205/256:ℚ) (6174832108290,6188565826555)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389), powerIntervalFromScaled (24334339451/16446382080:ℚ) (23308924904393,23400424427792)⟩,⟨powerIntervalFromScaled (99220602189083841/200000000000000000:ℚ) (3586186823196,3591553985012), powerIntervalFromScaled (261686338275993731/500000000000000000:ℚ) (3878206898733,3883567721181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16790495116342,16830827287220), powerIntervalFromScaled (43631338617/34263296000:ℚ) (16855199702547,16895988157594)⟩,⟨powerIntervalFromScaled (63535475233906269/500000000000000000:ℚ) (488936983415,491093718317), powerIntervalFromScaled (29303773612116159/200000000000000000:ℚ) (602189478977,604662039432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22434152648992,22518230090834), powerIntervalFromScaled (299489542957/205579776000:ℚ) (22539628465795,22624592503706)⟩,⟨powerIntervalFromScaled (83569377040883841/200000000000000000:ℚ) (2789729884834,2794928506725), powerIntervalFromScaled (222894742071693731/500000000000000000:ℚ) (3066831541605,3072122239026)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6174832108290,6188565826555), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (24334339451/16446382080:ℚ) (23308924904393,23400424427792), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23401332225520,23493624840422)⟩,⟨powerIntervalFromScaled (49795004588340759/100000000000000000:ℚ) (3605736670323,3611104460651), powerIntervalFromScaled (52534284202244499/100000000000000000:ℚ) (3899583269816,3904942338240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43631338617/34263296000:ℚ) (16855199702547,16895988157594), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16920037959719,16961284803228)⟩,⟨powerIntervalFromScaled (12789116169695501/100000000000000000:ℚ) (493560935496,495731262140), powerIntervalFromScaled (14742247430119241/100000000000000000:ℚ) (607630382561,610117280104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (299489542957/205579776000:ℚ) (22539628465795,22624592503706), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22645370022408,22731225203161)⟩,⟨powerIntervalFromScaled (42102040202360759/100000000000000000:ℚ) (2820781267585,2825992134829), powerIntervalFromScaled (44910287829634499/100000000000000000:ℚ) (3100236590744,3105535852619)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (207/256:ℚ) (6306304326933,6319716859048)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23401332225520,23493624840422), powerIntervalFromScaled (610589274401/411159552000:ℚ) (23493935927330,23587025028480)⟩,⟨powerIntervalFromScaled (62471884009252011/125000000000000000:ℚ) (3625086570097,3630454830286), powerIntervalFromScaled (527290916961146313/1000000000000000000:ℚ) (3920756482136,3926113644761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16920037959719,16961284803228), powerIntervalFromScaled (131359757977/102789888000:ℚ) (16985009925882,17026717265155)⟩,⟨powerIntervalFromScaled (128739859371353687/1000000000000000000:ℚ) (498359953981,500544319965), powerIntervalFromScaled (18544294313260489/125000000000000000:ℚ) (613257726960,615759377939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22645370022408,22731225203161), powerIntervalFromScaled (300788846831/205579776000:ℚ) (22751377410978,22838128288779)⟩,⟨powerIntervalFromScaled (53022356470352011/125000000000000000:ℚ) (2851793003894,2857015603129), powerIntervalFromScaled (452401242991046313/1000000000000000000:ℚ) (3133603635633,3138910928065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6306304326933,6319716859048), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (610589274401/411159552000:ℚ) (23493935927330,23587025028480), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071)⟩,⟨powerIntervalFromScaled (501578062995201519/1000000000000000000:ℚ) (3644234990541,3649603567413), powerIntervalFromScaled (529216872763192523/1000000000000000000:ℚ) (3941724917583,3947080028518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131359757977/102789888000:ℚ) (16985009925882,17026717265155), powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351)⟩,⟨powerIntervalFromScaled (129617074208807477/1000000000000000000:ℚ) (503335640833,505534491631), powerIntervalFromScaled (149314537149598481/1000000000000000000:ℚ) (619073123526,621589941646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300788846831/205579776000:ℚ) (22751377410978,22838128288779), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966)⟩,⟨powerIntervalFromScaled (427322211360001519/1000000000000000000:ℚ) (2882762899755,2887996724153), powerIntervalFromScaled (455684553352692523/1000000000000000000:ℚ) (3166930433874,3172245229844)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (209/256:ℚ) (6439271195018,6452346074556)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071), powerIntervalFromScaled (612820062527/411159552000:ℚ) (23679732702748,23774424979208)⟩,⟨powerIntervalFromScaled (125839748061648609/250000000000000000:ℚ) (3663180418346,3668549164138), powerIntervalFromScaled (8298760639911223/15625000000000000:ℚ) (3962486976618,3967839895795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351), powerIntervalFromScaled (131825500103/102789888000:ℚ) (17115355136979,17157989801728)⟩,⟨powerIntervalFromScaled (2039419324901277/15625000000000000:ℚ) (508489638832,510703417687), powerIntervalFromScaled (37575762645426391/250000000000000000:ℚ) (625078220424,627610616626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966), powerIntervalFromScaled (20139210047/13705318400:ℚ) (22964190051739,23052746015946)⟩,⟨powerIntervalFromScaled (107612614466698609/250000000000000000:ℚ) (2913688783573,2918933332830), powerIntervalFromScaled (1792784314953587/3906250000000000:ℚ) (3200214764917,3205536544269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6439271195018,6452346074556), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (612820062527/411159552000:ℚ) (23679732702748,23774424979208), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23772925891011,23868424865809)⟩,⟨powerIntervalFromScaled (505117833548696973/1000000000000000000:ℚ) (3681921358763,3687290131060), powerIntervalFromScaled (266501156594957579/500000000000000000:ℚ) (3983041078159,3988391671276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131825500103/102789888000:ℚ) (17115355136979,17157989801728), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17180728457675,17223829958139)⟩,⟨powerIntervalFromScaled (65728588788542421/500000000000000000:ℚ) (513823631007,516052778809), powerIntervalFromScaled (151319923028203027/1000000000000000000:ℚ) (631274702134,633823084481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/13705318400:ℚ) (22964190051739,23052746015946), powerIntervalFromScaled (151368901321/102789888000:ℚ) (23070995487389,23160460855768)⟩,⟨powerIntervalFromScaled (433563568447796973/1000000000000000000:ℚ) (2944568505782,2949823286098), powerIntervalFromScaled (231102956092907579/500000000000000000:ℚ) (3233454429699,3238782679125)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (211/256:ℚ) (6573735157770,6586455749005)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23772925891011,23868424865809), powerIntervalFromScaled (615050850653/411159552000:ℚ) (23866315689266,23962624775699)⟩,⟨powerIntervalFromScaled (101370912148311031/200000000000000000:ℚ) (3700456335477,3705824997159), powerIntervalFromScaled (267430870626544557/500000000000000000:ℚ) (4003385659461,4008733797920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17180728457675,17223829958139), powerIntervalFromScaled (44097080743/34263296000:ℚ) (17246235638880,17289806094378)⟩,⟨powerIntervalFromScaled (66210063439505443/500000000000000000:ℚ) (519339340057,521584295233), powerIntervalFromScaled (30473036518408969/200000000000000000:ℚ) (637664288958,640229062517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (23070995487389,23160460855768), powerIntervalFromScaled (303387454579/205579776000:ℚ) (23178067121917,23268446478303)⟩,⟨powerIntervalFromScaled (87332304075871031/200000000000000000:ℚ) (2975399938471,2980664462533), powerIntervalFromScaled (232721955756744557/500000000000000000:ℚ) (3266647250281,3271981463301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6573735157770,6586455749005), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (615050850653/411159552000:ℚ) (23866315689266,23962624775699), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23959902154621,24057024770609)⟩,⟨powerIntervalFromScaled (508569147783843977/1000000000000000000:ℚ) (3718783890502,3724152309681), powerIntervalFromScaled (53669893705433487/100000000000000000:ℚ) (4023519176015,4028864736861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44097080743/34263296000:ℚ) (17246235638880,17289806094378), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17311876718337,17355918251179)⟩,⟨powerIntervalFromScaled (13341171488866513/100000000000000000:ℚ) (525038527763,527299726153), powerIntervalFromScaled (153438857254756023/1000000000000000000:ℚ) (644248736517,646830303237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (303387454579/205579776000:ℚ) (23178067121917,23268446478303), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23285405046637,23376702982247)⟩,⟨powerIntervalFromScaled (439744291048943977/1000000000000000000:ℚ) (3006180975020,3011454761985), powerIntervalFromScaled (46866675821813487/100000000000000000:ℚ) (3299791069514,3305130746459)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (213/256:ℚ) (6709698641068,6722048140097)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23959902154621,24057024770609), powerIntervalFromScaled (617281638779/411159552000:ℚ) (24053685344099,24151624912179)⟩,⟨powerIntervalFromScaled (510261568751501407/1000000000000000000:ℚ) (3736902584072,3742270634031), powerIntervalFromScaled (3365711703936993/6250000000000000:ℚ) (4043440101434,4048782967299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17311876718337,17355918251179), powerIntervalFromScaled (26551396871/20557977600:ℚ) (17377651733728,17422166469217)⟩,⟨powerIntervalFromScaled (840199822914257/6250000000000000:ℚ) (530922994392,533200869136), powerIntervalFromScaled (154540974876898593/1000000000000000000:ℚ) (651029835240,653628593835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23285405046637,23376702982247), powerIntervalFromScaled (304686758453/205579776000:ℚ) (23393009352704,23485230466120)⟩,⟨powerIntervalFromScaled (442811857953101407/1000000000000000000:ℚ) (3036909529738,3042192105217), powerIntervalFromScaled (1474607587575059/3125000000000000:ℚ) (3332883750694,3338228398690)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6709698641068,6722048140097), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (617281638779/411159552000:ℚ) (24053685344099,24151624912179), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24147665314633,24246425261954)⟩,⟨powerIntervalFromScaled (127982949459312943/250000000000000000:ℚ) (3754810994536,3760178553669), powerIntervalFromScaled (135076630035200677/250000000000000000:ℚ) (4063146927356,4068486986393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26551396871/20557977600:ℚ) (17377651733728,17422166469217), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17443560722683,17488550789106)⟩,⟨powerIntervalFromScaled (33870231785999323/250000000000000000:ℚ) (536994578101,539289559513), powerIntervalFromScaled (38917890799962057/250000000000000000:ℚ) (658009409855,660625755681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304686758453/205579776000:ℚ) (23393009352704,23485230466120), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23500880131106,23594029028268)⟩,⟨powerIntervalFromScaled (111466049674437943/250000000000000000:ℚ) (3067583537538,3072874433575), powerIntervalFromScaled (118766724193050677/250000000000000000:ℚ) (3365923177249,3371272310196)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24147665314633,24246425261954), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846)⟩,⟨powerIntervalFromScaled (252893948432196059/500000000000000000:ℚ) (3689069025370,3694437771091), powerIntervalFromScaled (275798473458632131/500000000000000000:ℚ) (4187958230675,4193277303957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17443560722683,17488550789106), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603)⟩,⟨powerIntervalFromScaled (64946473303517869/500000000000000000:ℚ) (504903658256,507107058798), powerIntervalFromScaled (82311281165303941/500000000000000000:ℚ) (714089995215,716843818824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23500880131106,23594029028268), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904)⟩,⟨powerIntervalFromScaled (220554689255846059/500000000000000000:ℚ) (3019843171057,3025120921770), powerIntervalFromScaled (244589120861532131/500000000000000000:ℚ) (3513192240788,3518555675421)⟩⟩])

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24525554143023,24627629970815)⟩,⟨powerIntervalFromScaled (508933217780904749/1000000000000000000:ℚ) (3722679192240,3728047542883), powerIntervalFromScaled (277555318682263263/500000000000000000:ℚ) (4227043805614,4232355184172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17708537164771,17755449897413)⟩,⟨powerIntervalFromScaled (66053684987836737/500000000000000000:ℚ) (517545846369,519785671046), powerIntervalFromScaled (167110287685295251/1000000000000000000:ℚ) (729932061565,732723531759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23935029782154,24031936020455)⟩,⟨powerIntervalFromScaled (447053781968304749/1000000000000000000:ℚ) (3079564452530,3084858476726), powerIntervalFromScaled (247770621164263263/500000000000000000:ℚ) (3580247486071,3585614426199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24525554143023,24627629970815), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24715680717547,24819435167932)⟩,⟨powerIntervalFromScaled (25599461966630249/50000000000000000:ℚ) (3755427371392,3760794911411), powerIntervalFromScaled (55853475958359097/100000000000000000:ℚ) (4265243402150,4270546751203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17708537164771,17755449897413), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17841830201483,17889717114343)⟩,⟨powerIntervalFromScaled (13443704577530903/100000000000000000:ℚ) (530952311822,533230269411), powerIntervalFromScaled (8485622924629751/50000000000000000:ℚ) (746620153230,749450737069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23935029782154,24031936020455), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470)⟩,⟨powerIntervalFromScaled (22646840162285249/50000000000000000:ℚ) (3139032149014,3144340698781), powerIntervalFromScaled (50184309583739097/100000000000000000:ℚ) (3647052426008,3652421037075)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24715680717547,24819435167932), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24906596000783,25012042910815)⟩,⟨powerIntervalFromScaled (128738940244554751/250000000000000000:ℚ) (3787303155965,3792669506969), powerIntervalFromScaled (280934548058533191/500000000000000000:ℚ) (4302545690329,4307840717081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17841830201483,17889717114343), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17975660179828,18024529869269)⟩,⟨powerIntervalFromScaled (68441104018766809/500000000000000000:ℚ) (545139499763,547457271992), powerIntervalFromScaled (43107322657045249/250000000000000000:ℚ) (764170428240,767041558483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24373450227612,24474188087772)⟩,⟨powerIntervalFromScaled (114689567193229751/250000000000000000:ℚ) (3198230695601,3203552072881), powerIntervalFromScaled (254041806906383191/500000000000000000:ℚ) (3713591015381,3718959516671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24906596000783,25012042910815), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640)⟩,⟨powerIntervalFromScaled (51783258391043411/100000000000000000:ℚ) (3818296419646,3823661239394), powerIntervalFromScaled (565113431383392647/1000000000000000000:ℚ) (4338939616005,4344226068642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17975660179828,18024529869269), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140)⟩,⟨powerIntervalFromScaled (139443088866607353/1000000000000000000:ℚ) (560124400240,562483639675), powerIntervalFromScaled (17526099818506589/100000000000000000:ℚ) (782599520631,785512593654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24373450227612,24474188087772), powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475)⟩,⟨powerIntervalFromScaled (46451800659333411/100000000000000000:ℚ) (3257144824069,3262477380311), powerIntervalFromScaled (514262609566892647/1000000000000000000:ℚ) (3779847493827,3785214158112)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640), powerIntervalFromScaled (315890880799/205579776000:ℚ) (25290794490770,25399667977149)⟩,⟨powerIntervalFromScaled (20824780441015913/40000000000000000:ℚ) (3848397314128,3853760295513), powerIntervalFromScaled (28413377582173587/50000000000000000:ℚ) (4374414398313,4379692064998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18244932149784,18295793275990)⟩,⟨powerIntervalFromScaled (7105995923621413/50000000000000000:ℚ) (575924527312,578326855193), powerIntervalFromScaled (7128311740176087/40000000000000000:ℚ) (801924524471,804880898160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24816147213676,24920791442006)⟩,⟨powerIntervalFromScaled (18808633853415913/40000000000000000:ℚ) (3315759554312,3321101690115), powerIntervalFromScaled (26018994906458587/50000000000000000:ℚ) (3845806377995,3851169531160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (25290794490770,25399667977149), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25484078592866,25594686268662)⟩,⟨powerIntervalFromScaled (65414543361802939/125000000000000000:ℚ) (3877596266746,3882957136779), powerIntervalFromScaled (571331244969503023/1000000000000000000:ℚ) (4408959527321,4414228235177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18244932149784,18295793275990), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18380374733430,18432244566938)⟩,⟨powerIntervalFromScaled (144912925202896977/1000000000000000000:ℚ) (592557898352,595004902390), powerIntervalFromScaled (22658735900522061/125000000000000000:ℚ) (822162977982,825163969597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24816147213676,24920791442006), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123)⟩,⟨powerIntervalFromScaled (59481452398127939/125000000000000000:ℚ) (3374060186253,3379410350989), powerIntervalFromScaled (526435296215603023/1000000000000000000:ℚ) (3911452454128,3916810474797)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25484078592866,25594686268662), powerIntervalFromScaled (12724866757/8223191040:ℚ) (25678153194382,25790509042085)⟩,⟨powerIntervalFromScaled (65740362216849227/125000000000000000:ℚ) (3905883978261,3911242497038), powerIntervalFromScaled (574304301213756849/1000000000000000000:ℚ) (4442564761818,4447824375905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18380374733430,18432244566938), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18516355442789,18569242674197)⟩,⟨powerIntervalFromScaled (147822335575043151/1000000000000000000:ℚ) (610043013650,612536245775), powerIntervalFromScaled (23055936026100773/125000000000000000:ℚ) (843332847841,846379731859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25263126446292,25371752251941)⟩,⟨powerIntervalFromScaled (60178144732261727/125000000000000000:ℚ) (3432032292195,3437388983629), powerIntervalFromScaled (532428622199356849/1000000000000000000:ℚ) (3976770771044,3982122090188)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (12724866757/8223191040:ℚ) (25678153194382,25790509042085), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916)⟩,⟨powerIntervalFromScaled (105687794276491129/200000000000000000:ℚ) (3933251420806,3938607380476), powerIntervalFromScaled (577186511978839701/1000000000000000000:ℚ) (4475220127245,4480470549533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18516355442789,18569242674197), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077)⟩,⟨powerIntervalFromScaled (150848374305060299/1000000000000000000:ℚ) (628398836364,630939810451), powerIntervalFromScaled (37548160755368871/200000000000000000:ℚ) (865452513688,868546519618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25263126446292,25371752251941), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946)⟩,⟨powerIntervalFromScaled (97387259314691129/200000000000000000:ℚ) (3489661709585,3495023473477), powerIntervalFromScaled (538359696081839701/1000000000000000000:ℚ) (4041746633479,4047089734018)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26265124432591,26382809051832)⟩,⟨powerIntervalFromScaled (513633233158488091/1000000000000000000:ℚ) (3773081835823,3778448765837), powerIntervalFromScaled (599801580245157179/1000000000000000000:ℚ) (4734055542131,4739221019664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18927529259897,18983521062467)⟩,⟨powerIntervalFromScaled (140127218691342821/1000000000000000000:ℚ) (564149270288,566519547072), powerIntervalFromScaled (208381183634211909/1000000000000000000:ℚ) (1008126924449,1011505872843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451)⟩,⟨powerIntervalFromScaled (475153726921088091/1000000000000000000:ℚ) (3366823237704,3372172486190), powerIntervalFromScaled (567158383707057179/1000000000000000000:ℚ) (4361929029714,4367209836628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26265124432591,26382809051832), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641)⟩,⟨powerIntervalFromScaled (258935301463992527/500000000000000000:ℚ) (3818706549958,3824071346977), powerIntervalFromScaled (151317812332869357/250000000000000000:ℚ) (4797345445024,4802486968454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18927529259897,18983521062467), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777)⟩,⟨powerIntervalFromScaled (36663697088730643/250000000000000000:ℚ) (603006908803,605481627805), powerIntervalFromScaled (107944457170707473/500000000000000000:ℚ) (1061704477770,1065182563197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748)⟩,⟨powerIntervalFromScaled (242760924427242527/500000000000000000:ℚ) (3474842018916,3480202611900), powerIntervalFromScaled (144731595860544357/250000000000000000:ℚ) (4494969417710,4500214112244)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27058846551964,27183834136658)⟩,⟨powerIntervalFromScaled (52174213984478831/100000000000000000:ℚ) (3860543659401,3865905801596), powerIntervalFromScaled (152593615223947973/250000000000000000:ℚ) (4856634340403,4861752319517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19483312510228,19543566823601)⟩,⟨powerIntervalFromScaled (38413067602477027/250000000000000000:ℚ) (645560068055,648144967452), powerIntervalFromScaled (22386366697901169/100000000000000000:ℚ) (1119567031541,1123147750122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748), powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160)⟩,⟨powerIntervalFromScaled (49563686436128831/100000000000000000:ℚ) (3581258236523,3586625215392), powerIntervalFromScaled (147610714961497973/250000000000000000:ℚ) (4626384307244,4631587693192)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27058846551964,27183834136658), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27460469975055,27589194514556)⟩,⟨powerIntervalFromScaled (525246386658406231/1000000000000000000:ℚ) (3898535860008,3903895018366), powerIntervalFromScaled (123021923913004949/200000000000000000:ℚ) (4911852896062,4916947998030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19483312510228,19543566823601), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635)⟩,⟨powerIntervalFromScaled (32224277645415051/200000000000000000:ℚ) (691981508492,694681932781), powerIntervalFromScaled (232307017515193769/1000000000000000000:ℚ) (1181878049329,1185564410217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830)⟩,⟨powerIntervalFromScaled (505497522326606231/1000000000000000000:ℚ) (3685971017715,3691339777437), powerIntervalFromScaled (120341287718484949/200000000000000000:ℚ) (4756066590589,4761223876390)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27460469975055,27589194514556), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27865272938003,27997791791634)⟩,⟨powerIntervalFromScaled (8255967325376223/15625000000000000:ℚ) (3932630078987,3937986099846), powerIntervalFromScaled (309737577466533809/500000000000000000:ℚ) (4962935811256,4968008943473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20047743002728,20112401847846)⟩,⟨powerIntervalFromScaled (84531919722866191/500000000000000000:ℚ) (742449305236,745270165005), powerIntervalFromScaled (7538141202813179/31250000000000000:ℚ) (1248805826561,1252600316069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299)⟩,⟨powerIntervalFromScaled (16096956018949321/31250000000000000:ℚ) (3788883100195,3794249382061), powerIntervalFromScaled (306357884249783809/500000000000000000:ℚ) (4883912561630,4889019353067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27865272938003,27997791791634), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (265573646900037231/500000000000000000:ℚ) (3962777448649,3968130336035), powerIntervalFromScaled (623469520779802483/1000000000000000000:ℚ) (5009821784025,5014874076743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20047743002728,20112401847846), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (125302849863712769/500000000000000000:ℚ) (1320523125309,1324427670970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (262225432676687231/500000000000000000:ℚ) (3889900682347,3895260566495), powerIntervalFromScaled (623469520779802483/1000000000000000000:ℚ) (5009821784025,5014874076743)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T20Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T20Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T20Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T20Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T20Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T20Pack4Fast.wy smallRowParametersB6T20Pack4Fast.wz smallRowParametersB6T20Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T21Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7871870273129/8000000000000:ℚ),(4919742273129/8000000000000:ℚ),(-19299/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (379754819/3212184000:ℚ) (97222155988,99320344881)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (195313779517235673/200000000000000000:ℚ) (9659078757606,9659567369815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (97222155988,99320344881), powerIntervalFromScaled (3002232961/12848736000:ℚ) (426409864210,432654677113)⟩,⟨powerIntervalFromScaled (832096826729888151/1000000000000000000:ℚ) (7642181048043,7645178483086), powerIntervalFromScaled (196748299267751719/200000000000000000:ℚ) (9763041915657,9763383355723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136), powerIntervalFromScaled (1776981197/6424368000:ℚ) (614921610757,622875475768)⟩,⟨powerIntervalFromScaled (813074746864388151/1000000000000000000:ℚ) (7387954462935,7391216844410), powerIntervalFromScaled (194111448033231719/200000000000000000:ℚ) (9572214644670,9572824974461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722)⟩,⟨powerIntervalFromScaled (772971149768988151/1000000000000000000:ℚ) (6860993811631,6864764259499), powerIntervalFromScaled (190237944284991719/200000000000000000:ℚ) (9294063671017,9295055981870)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (426409864210,432654677113), powerIntervalFromScaled (7487679607/25697472000:ℚ) (688448356634,696990404317)⟩,⟨powerIntervalFromScaled (922441663187082913/1000000000000000000:ℚ) (8886012587910,8887543223974), powerIntervalFromScaled (124335136955477113/125000000000000000:ℚ) (9922282296914,9922395193371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (614921610757,622875475768), powerIntervalFromScaled (1401204777/4282912000:ℚ) (885185994980,895131642503)⟩,⟨powerIntervalFromScaled (902627539368482913/1000000000000000000:ℚ) (8608167322965,8610048963389), powerIntervalFromScaled (121978740123639613/125000000000000000:ℚ) (9648387698135,9648891352696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665)⟩,⟨powerIntervalFromScaled (849530001852282913/1000000000000000000:ℚ) (7877548609905,7880289758707), powerIntervalFromScaled (117000694810802113/125000000000000000:ℚ) (9077816584279,9079097505605)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (688448356634,696990404317), powerIntervalFromScaled (968151347/3023232000:ℚ) (845033174169,854710503392)⟩,⟨powerIntervalFromScaled (475396889879221109/500000000000000000:ℚ) (9288404391030,9289404349071), powerIntervalFromScaled (98694654979256269/100000000000000000:ℚ) (9809611245677,9809886237500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (885185994980,895131642503), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1040354817177,1051261113539)⟩,⟨powerIntervalFromScaled (465569359371871109/500000000000000000:ℚ) (9008846647143,9010218048454), powerIntervalFromScaled (96727278595796269/100000000000000000:ℚ) (9524861669442,9525537869380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023)⟩,⟨powerIntervalFromScaled (435422725197671109/500000000000000000:ℚ) (8168381914461,8170792262595), powerIntervalFromScaled (91446080112066269/100000000000000000:ℚ) (8773764451394,8775438437548)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (845033174169,854710503392), powerIntervalFromScaled (747574441/2141456000:ℚ) (1019040108431,1029821192529)⟩,⟨powerIntervalFromScaled (190378282983687291/200000000000000000:ℚ) (9304095807259,9305074549705), powerIntervalFromScaled (987504077147330903/1000000000000000000:ℚ) (9817719259050,9817982648867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1040354817177,1051261113539), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916)⟩,⟨powerIntervalFromScaled (186555856335947291/200000000000000000:ℚ) (9032077120973,9033418132386), powerIntervalFromScaled (967971912846530903/1000000000000000000:ℚ) (9534934967663,9535597183835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531)⟩,⟨powerIntervalFromScaled (172963833343647291/200000000000000000:ℚ) (8085819811156,8088325624398), powerIntervalFromScaled (907960228482030903/1000000000000000000:ℚ) (8682670470370,8684459254764)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1019040108431,1029821192529), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1210726869529,1222564481756)⟩,⟨powerIntervalFromScaled (189794729236608469/200000000000000000:ℚ) (9262402866210,9263437894620), powerIntervalFromScaled (984110853407570461/1000000000000000000:ℚ) (9768405086734,9768738890721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1391622194753,1404327022829)⟩,⟨powerIntervalFromScaled (186159478415148469/200000000000000000:ℚ) (9004015819916,9005393529921), powerIntervalFromScaled (965103545643970461/1000000000000000000:ℚ) (9493627849489,9494347309555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363)⟩,⟨powerIntervalFromScaled (170939108144468469/200000000000000000:ℚ) (7947721848403,7950384590695), powerIntervalFromScaled (897415890294170461/1000000000000000000:ℚ) (8535551849537,8537523089574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1210726869529,1222564481756), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1420334016362,1433166087128)⟩,⟨powerIntervalFromScaled (942060028406563691/1000000000000000000:ℚ) (9163848872413,9165015861011), powerIntervalFromScaled (12209884995076213/12500000000000000:ℚ) (9662289831113,9662773921966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1391622194753,1404327022829), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721)⟩,⟨powerIntervalFromScaled (925220890047263691/1000000000000000000:ℚ) (8925207343960,8926687437310), powerIntervalFromScaled (11983765838546213/12500000000000000:ℚ) (9401634171794,9402480175553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854)⟩,⟨powerIntervalFromScaled (840498774533963691/1000000000000000000:ℚ) (7755334772696,7758210295625), powerIntervalFromScaled (11035716313839963/12500000000000000:ℚ) (8333737703651,8335953210794)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1420334016362,1433166087128), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1894199489000,1908778570148)⟩,⟨powerIntervalFromScaled (181296427666626097/200000000000000000:ℚ) (8661999683379,8663814324214), powerIntervalFromScaled (243320832321602149/250000000000000000:ℚ) (9611573892738,9612129212332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734)⟩,⟨powerIntervalFromScaled (178710164894906097/200000000000000000:ℚ) (8481824607380,8483861562258), powerIntervalFromScaled (239128327460777149/250000000000000000:ℚ) (9370260697065,9371149558090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699)⟩,⟨powerIntervalFromScaled (158027735175606097/200000000000000000:ℚ) (7085063489047,7088624855114), powerIntervalFromScaled (218007196695827149/250000000000000000:ℚ) (8184625168978,8187016591834)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1894199489000,1908778570148), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (469135025550112769/500000000000000000:ℚ) (9109964310346,9111202796733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (462688058888362769/500000000000000000:ℚ) (8927398091770,8928875352684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (411071353781112769/500000000000000000:ℚ) (7508806568484,7511944564752)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (306420629/377904000:ℚ) (6344424428845,6357741465671)⟩,⟨powerIntervalFromScaled (4919158534329/10000000000000:ℚ) (3541992848113,3547358014999), powerIntervalFromScaled (175507593152131531/200000000000000000:ℚ) (8260382057290,8262684595875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913)⟩,⟨powerIntervalFromScaled (5394085097087/10000000000000:ℚ) (4053271182449,4058612665544), powerIntervalFromScaled (175507593152131531/200000000000000000:ℚ) (8260382057290,8262684595875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213)⟩,⟨powerIntervalFromScaled (2819805520787/10000000000000:ℚ) (1569245847831,1573489789420), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6344424428845,6357741465671), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (90635485769569097/1000000000000000000:ℚ) (298240063274,299771648061), powerIntervalFromScaled (745575262674311849/1000000000000000000:ℚ) (6508183248326,6512261153961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (216632940961569097/1000000000000000000:ℚ) (1067061719281,1070549496851), powerIntervalFromScaled (793179407772111849/1000000000000000000:ℚ) (7124987882605,7128510901567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534964130493011849/1000000000000000000:ℚ) (4004506884505,4009854883293)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13706400097464,13726420832774)⟩,⟨powerIntervalFromScaled (1126533500724327/200000000000000000:ℚ) (5121274538,5178176409), powerIntervalFromScaled (44399204521885791/100000000000000000:ℚ) (3048758063063,3054043905868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779)⟩,⟨powerIntervalFromScaled (36642567480624327/200000000000000000:ℚ) (835087110782,838116212981), powerIntervalFromScaled (56969438278275791/100000000000000000:ℚ) (4390492145884,4395765692304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16805104937422,16845540032468)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61255850493155673/200000000000000000:ℚ) (1770961214721,1775437557212)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13706400097464,13726420832774), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72567986387787779/200000000000000000:ℚ) (2269234952166,2274148387381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779), powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452)⟩,⟨powerIntervalFromScaled (1690128992438861/20000000000000000:ℚ) (269202819515,270625709544), powerIntervalFromScaled (107879799413487779/200000000000000000:ℚ) (4053166609214,4058508107200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16805104937422,16845540032468), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9994577901493139/20000000000000000:ℚ) (3624596572960,3629964823113)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570), powerIntervalFromScaled (34185525937/25697472000:ℚ) (18524053510389,18576998477816)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (164652402851798481/1000000000000000000:ℚ) (714279369736,717033646381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474)⟩,⟨powerIntervalFromScaled (28896321952980489/200000000000000000:ℚ) (589979485120,592419608910), powerIntervalFromScaled (400435000137498481/1000000000000000000:ℚ) (2621314205635,2626437478461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22140844779292,22222468973039)⟩,⟨powerIntervalFromScaled (179635196867501519/1000000000000000000:ℚ) (811338871132,814316091530), powerIntervalFromScaled (98101440058319511/200000000000000000:ℚ) (3527164043753,3532528361569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (34185525937/25697472000:ℚ) (18524053510389,18576998477816), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20303845588592,20370527511613)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5960341693588071/31250000000000000:ℚ) (885692104043,888828502284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745)⟩,⟨powerIntervalFromScaled (3591757790374429/31250000000000000:ℚ) (422166160990,424119172955), powerIntervalFromScaled (38894471658486589/100000000000000000:ℚ) (2512008777232,2517074757791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22140844779292,22222468973039), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852)⟩,⟨powerIntervalFromScaled (24125746176133411/100000000000000000:ℚ) (1249085637537,1252880567909), powerIntervalFromScaled (8954378783104973/15625000000000000:ℚ) (4428719122603,4433982528452)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20303845588592,20370527511613), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22171603404598,22253484018462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12682457788738587/50000000000000000:ℚ) (1344050419086,1347989814557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603)⟩,⟨powerIntervalFromScaled (4470524720556413/50000000000000000:ℚ) (292361517680,293871445200), powerIntervalFromScaled (190815220599457473/500000000000000000:ℚ) (2443201112615,2448227486661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854)⟩,⟨powerIntervalFromScaled (150464797363342527/500000000000000000:ℚ) (1725891401950,1730318872385), powerIntervalFromScaled (32696103835698587/50000000000000000:ℚ) (5371818985255,5376689283299)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22171603404598,22253484018462), powerIntervalFromScaled (25262373433/17131648000:ℚ) (23138650043306,23228692657306)⟩,⟨powerIntervalFromScaled (36522071921806231/1000000000000000000:ℚ) (78899054659,79458167407), powerIntervalFromScaled (53715078240147973/250000000000000000:ℚ) (1054312271324,1057776918132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392)⟩,⟨powerIntervalFromScaled (36928438782702027/250000000000000000:ℚ) (609387575849,611879088446), powerIntervalFromScaled (303827823719193769/1000000000000000000:ℚ) (1750262778696,1754716887094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27195229288840,27321482760713)⟩,⟨powerIntervalFromScaled (433329002291906231/1000000000000000000:ℚ) (2942238198648,2947492223430), powerIntervalFromScaled (156034830825322973/250000000000000000:ℚ) (5017697592151,5022746321385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/17131648000:ℚ) (23138650043306,23228692657306), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (29242502165187231/500000000000000000:ℚ) (157120121810,158074668785), powerIntervalFromScaled (121172471586083809/500000000000000000:ℚ) (1257331179050,1261139059907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (70145935983516191/500000000000000000:ℚ) (565119318504,567492249147), powerIntervalFromScaled (150577932934812769/500000000000000000:ℚ) (1727790234380,1732219798199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27195229288840,27321482760713), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (232071464441887231/500000000000000000:ℚ) (3253297950539,3258629824576), powerIntervalFromScaled (330329472789133809/500000000000000000:ℚ) (5452974747512,5457799276988)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T21Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T21Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (49037531/100380750:ℚ) (2112835114460,2128025483750)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85046753483119511/200000000000000000:ℚ) (2862174737692,2867401154235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (120138137/321218400:ℚ) (1183451973639,1195148397452)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2112835114460,2128025483750), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (29767095842352221/200000000000000000:ℚ) (616169512866,618678768108), powerIntervalFromScaled (133164347554595673/200000000000000000:ℚ) (5515428415627,5520216523733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1183451973639,1195148397452), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (55874455493052221/200000000000000000:ℚ) (1548056087955,1552273498176), powerIntervalFromScaled (151752010371015673/200000000000000000:ℚ) (6677244237333,6681178201556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (43572694249112221/200000000000000000:ℚ) (1075940652118,1079444406721), powerIntervalFromScaled (147643946038975673/200000000000000000:ℚ) (6414465674482,6418620626436)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4190237839219,4207067789446)⟩,⟨powerIntervalFromScaled (454655515496588151/1000000000000000000:ℚ) (3156473322669,3161785819547), powerIntervalFromScaled (71097082097234323/125000000000000000:ℚ) (4380148929428,4385425136386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (713423611/1284873600:ℚ) (2789567967032,2806028492876)⟩,⟨powerIntervalFromScaled (594759445153588151/1000000000000000000:ℚ) (4675948823382,4681135207559), powerIntervalFromScaled (87399972001484323/125000000000000000:ℚ) (5924578099975,5929102623478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007)⟩,⟨powerIntervalFromScaled (519690506040488151/1000000000000000000:ℚ) (3838355056601,3843718689597), powerIntervalFromScaled (79722101681659323/125000000000000000:ℚ) (5178900665602,5183872537729)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4190237839219,4207067789446), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4697981509802,4714365312550)⟩,⟨powerIntervalFromScaled (467148764285009201/1000000000000000000:ℚ) (3284166799650,3289503961652), powerIntervalFromScaled (114887985603131719/200000000000000000:ℚ) (4444099712021,4449358901870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2789567967032,2806028492876), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835)⟩,⟨powerIntervalFromScaled (616911120156509201/1000000000000000000:ℚ) (4932912720661,4937998858580), powerIntervalFromScaled (142901383046871719/200000000000000000:ℚ) (6115286713324,6119674125972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688)⟩,⟨powerIntervalFromScaled (526906024371209201/1000000000000000000:ℚ) (3916570290916,3921927843592), powerIntervalFromScaled (127898010814551719/200000000000000000:ℚ) (5199265945765,5204227583143)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4697981509802,4714365312550), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4963626742077,4979674584640)⟩,⟨powerIntervalFromScaled (494173245154782913/1000000000000000000:ℚ) (3565797280641,3571163621354), powerIntervalFromScaled (546760546869679593/1000000000000000000:ℚ) (4134347430089,4139676191563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3416479524546,3433430245904)⟩,⟨powerIntervalFromScaled (648797679028382913/1000000000000000000:ℚ) (5310346340321,5315250118409), powerIntervalFromScaled (696569206735379593/1000000000000000000:ℚ) (5891997387346,5896544448016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430)⟩,⟨powerIntervalFromScaled (550803091475782913/1000000000000000000:ℚ) (4179143470517,4184464205826), powerIntervalFromScaled (606567482984579593/1000000000000000000:ℚ) (4812383190506,4817518842854)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4963626742077,4979674584640), powerIntervalFromScaled (190739977/256974720:ℚ) (5237166412568,5252799943539)⟩,⟨powerIntervalFromScaled (245042819812590517/500000000000000000:ℚ) (3522730129773,3528094176072), powerIntervalFromScaled (67619925982139613/125000000000000000:ℚ) (4070331742239,4075670743243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3416479524546,3433430245904), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574)⟩,⟨powerIntervalFromScaled (324796693160840517/500000000000000000:ℚ) (5319877011355,5324775666360), powerIntervalFromScaled (86959266201277113/125000000000000000:ℚ) (5880924450210,5885479110695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487)⟩,⟨powerIntervalFromScaled (271629474215190517/500000000000000000:ℚ) (4095669393000,4101004515418), powerIntervalFromScaled (74706569920714613/125000000000000000:ℚ) (4709261967999,4714436494113)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5237166412568,5252799943539), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5518633770428,5533772368186)⟩,⟨powerIntervalFromScaled (241443796639521109/500000000000000000:ℚ) (3447295215619,3452653386904), powerIntervalFromScaled (53207474419916269/100000000000000000:ℚ) (3972904527313,3978256286939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574), powerIntervalFromScaled (331943657/513949440:ℚ) (3872687290808,3889654176113)⟩,⟨powerIntervalFromScaled (323649706243171109/500000000000000000:ℚ) (5292415375543,5297328724567), powerIntervalFromScaled (69171829646516269/100000000000000000:ℚ) (5832066141459,5836653971837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204)⟩,⟨powerIntervalFromScaled (266136389538621109/500000000000000000:ℚ) (3975067982548,3980419496367), powerIntervalFromScaled (58532231517436269/100000000000000000:ℚ) (4567805673176,4573028154171)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096)⟩ ![
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5518633770428,5533772368186), powerIntervalFromScaled (19772610889/25697472000:ℚ) (5662350539222,5677210738295)⟩,⟨powerIntervalFromScaled (97430492068367291/200000000000000000:ℚ) (3491928294723,3497290229596), powerIntervalFromScaled (256157490172948639/500000000000000000:ℚ) (3758923345899,3764290774715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3872687290808,3889654176113), powerIntervalFromScaled (5610017971/8565824000:ℚ) (3991566593935,4008495757000)⟩,⟨powerIntervalFromScaled (130804791694267291/200000000000000000:ℚ) (5373043434510,5377913055224), powerIntervalFromScaled (338454814153948639/500000000000000000:ℚ) (5650315238071,5655021181813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5187837209431,5203550417062)⟩,⟨powerIntervalFromScaled (106903698493027291/200000000000000000:ℚ) (3999627599451,4004976202709), powerIntervalFromScaled (280891267931448639/500000000000000000:ℚ) (4301576014185,4306871263263)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (19772610889/25697472000:ℚ) (5662350539222,5677210738295), powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387)⟩,⟨powerIntervalFromScaled (30066786025690511/62500000000000000:ℚ) (3428314028545,3433670344486), powerIntervalFromScaled (505772340642030903/1000000000000000000:ℚ) (3688903035062,3694271781630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (3991566593935,4008495757000), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (40650298463771761/62500000000000000:ℚ) (5329601080132,5334494482446), powerIntervalFromScaled (672850735170730903/1000000000000000000:ℚ) (5600818217069,5605554862309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5187837209431,5203550417062), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925)⟩,⟨powerIntervalFromScaled (32895729422328011/62500000000000000:ℚ) (3910326104911,3915684227266), powerIntervalFromScaled (553223673621130903/1000000000000000000:ℚ) (4206039321863,4211354901356)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6105481237313,6119379212143)⟩,⟨powerIntervalFromScaled (91858434628868469/200000000000000000:ℚ) (3203677473274,3208999950048), powerIntervalFromScaled (505208724497370461/1000000000000000000:ℚ) (3682890649055,3688259418933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121)⟩,⟨powerIntervalFromScaled (126714525589308469/200000000000000000:ℚ) (5129032881495,5134029321301), powerIntervalFromScaled (674776253859170461/1000000000000000000:ℚ) (5624282174731,5629004345122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5696540476669,5711331958794)⟩,⟨powerIntervalFromScaled (100019379695848469/200000000000000000:ℚ) (3628502142702,3633870470166), powerIntervalFromScaled (550559274122270461/1000000000000000000:ℚ) (4176437367352,4181758607461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6105481237313,6119379212143), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6410924621700,6424072551195)⟩,⟨powerIntervalFromScaled (442969381999863691/1000000000000000000:ℚ) (3038490153704,3043773168945), powerIntervalFromScaled (6091442035346213/12500000000000000:ℚ) (3493636716402,3498998778733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217)⟩,⟨powerIntervalFromScaled (622213556897663691/1000000000000000000:ℚ) (4995064212601,5000123133908), powerIntervalFromScaled (8273463775671213/12500000000000000:ℚ) (5467690342960,5472506384121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5696540476669,5711331958794), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312)⟩,⟨powerIntervalFromScaled (478977220988163691/1000000000000000000:ℚ) (3406532057156,3411886055069), powerIntervalFromScaled (6602617986151213/12500000000000000:ℚ) (3930752280162,3936108485074)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6410924621700,6424072551195), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7046004444368,7057382182758)⟩,⟨powerIntervalFromScaled (78324355414426097/200000000000000000:ℚ) (2537343452144,2542423318877), powerIntervalFromScaled (118556067188152149/250000000000000000:ℚ) (3357192654418,3362540648408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217), powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250)⟩,⟨powerIntervalFromScaled (116170045684586097/200000000000000000:ℚ) (4516839003422,4522077207685), powerIntervalFromScaled (163450277437027149/250000000000000000:ℚ) (5370365278222,5375236379887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954)⟩,⟨powerIntervalFromScaled (83402330930506097/200000000000000000:ℚ) (2781575642390,2786770965227), powerIntervalFromScaled (127579999969902149/250000000000000000:ℚ) (3737528632646,3742896667555)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7046004444368,7057382182758), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (211544777781712769/500000000000000000:ℚ) (2841085457959,2846304062324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (306378812312362769/500000000000000000:ℚ) (4884400660770,4889507249995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (224276854927512769/500000000000000000:ℚ) (3094692058318,3099989935168)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274)⟩,⟨powerIntervalFromScaled (1122262710363/5000000000000:ℚ) (1123878123120,1127466310720), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13296008388382,13313555839747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147982978538930903/1000000000000000000:ℚ) (611013131851,613508907175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807)⟩,⟨powerIntervalFromScaled (125034662255069097/1000000000000000000:ℚ) (477517129882,479640021695), powerIntervalFromScaled (360427304375517087/1000000000000000000:ℚ) (2247194615219,2252092382620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539), powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259109768905230903/1000000000000000000:ℚ) (1386591402901,1390592292214)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13296008388382,13313555839747), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14225241221572,14248470547975)⟩,⟨powerIntervalFromScaled (12806134378209201/1000000000000000000:ℚ) (17030316124,17189390439), powerIntervalFromScaled (32586153347011719/200000000000000000:ℚ) (703379525208,706107606389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075)⟩,⟨powerIntervalFromScaled (24159898910988281/200000000000000000:ℚ) (454041201183,456093255742), powerIntervalFromScaled (258733257152090799/1000000000000000000:ℚ) (1383644740096,1387641432074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520)⟩,⟨powerIntervalFromScaled (123254352324009201/1000000000000000000:ℚ) (467603104746,469696292427), powerIntervalFromScaled (59558209077911719/200000000000000000:ℚ) (1699621459115,1704019653554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14225241221572,14248470547975), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (42506416598388151/1000000000000000000:ℚ) (98509864844,99175836962), powerIntervalFromScaled (25816296860496823/125000000000000000:ℚ) (995054493980,998408630713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (10996457912515677/125000000000000000:ℚ) (285504277745,286988723493), powerIntervalFromScaled (239594875564111849/1000000000000000000:ℚ) (1236512757921,1240287788055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (176498026396588151/1000000000000000000:ℚ) (790693746703,793625040004), powerIntervalFromScaled (45830886161846823/125000000000000000:ℚ) (2304153014660,2309090633747)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15682502181128,15715205242743)⟩,⟨powerIntervalFromScaled (103505777120447921/1000000000000000000:ℚ) (362184348354,363941199316), powerIntervalFromScaled (38649154698655673/200000000000000000:ℚ) (902828741736,906000504020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12702036227340,12716109006754)⟩,⟨powerIntervalFromScaled (21332770021124327/200000000000000000:ℚ) (378464583389,380276020515), powerIntervalFromScaled (189212300579552079/1000000000000000000:ℚ) (875394275764,878509190400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443)⟩,⟨powerIntervalFromScaled (262539269523747921/1000000000000000000:ℚ) (1413522520248,1417561349932), powerIntervalFromScaled (73313091752655673/200000000000000000:ℚ) (2303402556219,2308339663709)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15682502181128,15715205242743), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16185247558200,16221368549413)⟩,⟨powerIntervalFromScaled (57566307636178563/500000000000000000:ℚ) (423221756778,425178103660), powerIntervalFromScaled (8345184214219971/40000000000000000:ℚ) (1009885655444,1013267922962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12702036227340,12716109006754), powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506)⟩,⟨powerIntervalFromScaled (3868072793408029/40000000000000000:ℚ) (327890221629,329528521582), powerIntervalFromScaled (91456990053221437/500000000000000000:ℚ) (833095020534,836119809016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011)⟩,⟨powerIntervalFromScaled (143626180747078563/500000000000000000:ℚ) (1612351486634,1616648116618), powerIntervalFromScaled (15821493048611971/40000000000000000:ℚ) (2574543253764,2579642842220)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16185247558200,16221368549413), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16696522193808,16736193757332)⟩,⟨powerIntervalFromScaled (31273458712395279/250000000000000000:ℚ) (477847773423,479971650679), powerIntervalFromScaled (222368790412259183/1000000000000000000:ℚ) (1108646783088,1112208473474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13609092072635,13628521126109)⟩,⟨powerIntervalFromScaled (88398472710040817/1000000000000000000:ℚ) (287533007418,289025016858), powerIntervalFromScaled (44573615397929721/250000000000000000:ℚ) (802495146102,805452787930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332)⟩,⟨powerIntervalFromScaled (77669616373645279/250000000000000000:ℚ) (1808298065994,1812813625066), powerIntervalFromScaled (423251004312259183/1000000000000000000:ℚ) (2842671659494,2847890859363)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16696522193808,16736193757332), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16955364140394,16996861217982)⟩,⟨powerIntervalFromScaled (77557029195749331/500000000000000000:ℚ) (654564765773,657172445335), powerIntervalFromScaled (52039209027007789/250000000000000000:ℚ) (1006539463460,1009915412107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13609092072635,13628521126109), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13841112150636,13861957309243)⟩,⟨powerIntervalFromScaled (26333388691467211/250000000000000000:ℚ) (371579155304,373367633870), powerIntervalFromScaled (76814476862900669/500000000000000000:ℚ) (645416756061,648001291427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122)⟩,⟨powerIntervalFromScaled (177271746633399331/500000000000000000:ℚ) (2193730057661,2198588501700), powerIntervalFromScaled (104042911780507789/250000000000000000:ℚ) (2773382385582,2778574358456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16955364140394,16996861217982), powerIntervalFromScaled (826156537/642436800:ℚ) (17216345760225,17259702094864)⟩,⟨powerIntervalFromScaled (15925374832784209/100000000000000000:ℚ) (680278474678,682950216334), powerIntervalFromScaled (213343452663183147/1000000000000000000:ℚ) (1043440989188,1046885734891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13841112150636,13861957309243), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860)⟩,⟨powerIntervalFromScaled (102873509837216853/1000000000000000000:ℚ) (358952254792,360698142937), powerIntervalFromScaled (15217145064795791/100000000000000000:ℚ) (636478484566,639040223282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908)⟩,⟨powerIntervalFromScaled (36574845233594209/100000000000000000:ℚ) (2295895789893,2300827760268), powerIntervalFromScaled (428587987267583147/1000000000000000000:ℚ) (2895263795648,2900502013249)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17216345760225,17259702094864), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17479469475692,17524719002450)⟩,⟨powerIntervalFromScaled (32593510790747669/200000000000000000:ℚ) (703611873564,706340515707), powerIntervalFromScaled (4362102579557139/20000000000000000:ℚ) (1077687074945,1081193959490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14311478172898,14335249433663)⟩,⟨powerIntervalFromScaled (2016836558016861/20000000000000000:ℚ) (348628799057,350339384311), powerIntervalFromScaled (30228604869632331/200000000000000000:ℚ) (630195351297,632740955476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999)⟩,⟨powerIntervalFromScaled (75324596196347669/200000000000000000:ℚ) (2396444523243,2401442374758), powerIntervalFromScaled (8813533630655139/20000000000000000:ℚ) (3015510490702,3020786994178)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17479469475692,17524719002450), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17744737694889,17791914539962)⟩,⟨powerIntervalFromScaled (83126592176884777/500000000000000000:ℚ) (724461532049,727240059622), powerIntervalFromScaled (111219676622029763/500000000000000000:ℚ) (1109161490708,1112724081473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14311478172898,14335249433663), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268)⟩,⟨powerIntervalFromScaled (49620499962670237/500000000000000000:ℚ) (340562076277,342244765235), powerIntervalFromScaled (75272972962815223/500000000000000000:ℚ) (626556584763,629092803083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317)⟩,⟨powerIntervalFromScaled (193582471812584777/500000000000000000:ℚ) (2495210274688,2500266842499), powerIntervalFromScaled (226217692339779763/500000000000000000:ℚ) (3133949611803,3139256984778)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17744737694889,17791914539962), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18012152811794,18061291291573)⟩,⟨powerIntervalFromScaled (169108398570185147/1000000000000000000:ℚ) (742735599437,745557127776), powerIntervalFromScaled (113171834544223427/500000000000000000:ℚ) (1137758256821,1141370328284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14790296069240,14817119983459)⟩,⟨powerIntervalFromScaled (49036730861476573/500000000000000000:ℚ) (334716561723,336378861397), powerIntervalFromScaled (150382436789214853/1000000000000000000:ℚ) (625561277055,628094922699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803)⟩,⟨powerIntervalFromScaled (397372253413685147/1000000000000000000:ℚ) (2592034897522,2597143487508), powerIntervalFromScaled (231930902805723427/500000000000000000:ℚ) (3250415636274,3255746994813)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358)⟩ ![
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18012152811794,18061291291573), powerIntervalFromScaled (3983683553/3023232000:ℚ) (18146666201191,18196798426149)⟩,⟨powerIntervalFromScaled (91885759698693349/500000000000000000:ℚ) (838815147376,841852303702), powerIntervalFromScaled (216210333029970927/1000000000000000000:ℚ) (1064017753330,1067500028691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14790296069240,14817119983459), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14911323571915,14938930613268)⟩,⟨powerIntervalFromScaled (109576448258129073/1000000000000000000:ℚ) (393678645676,395540166821), powerIntervalFromScaled (69207077429006651/500000000000000000:ℚ) (554088182117,556430789139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20541385086941,20609956928101)⟩,⟨powerIntervalFromScaled (209741693018493349/500000000000000000:ℚ) (2805728700147,2810933693912), powerIntervalFromScaled (457526183225170927/1000000000000000000:ℚ) (3185672424135,3190991214785)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983683553/3023232000:ℚ) (18146666201191,18196798426149), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18281717206454,18332851826589)⟩,⟨powerIntervalFromScaled (184982342330582113/1000000000000000000:ℚ) (846912874141,849967441685), powerIntervalFromScaled (43545764485220559/200000000000000000:ℚ) (1074967954986,1078469964524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14911323571915,14938930613268), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437)⟩,⟨powerIntervalFromScaled (21885689417819441/200000000000000000:ℚ) (392900990123,394759972410), powerIntervalFromScaled (138551920597017887/1000000000000000000:ℚ) (554895181069,557240017270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20541385086941,20609956928101), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819)⟩,⟨powerIntervalFromScaled (424454230905582113/1000000000000000000:ℚ) (2854501939086,2859725539690), powerIntervalFromScaled (92573370849820559/200000000000000000:ℚ) (3240221047827,3245550553145)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18281717206454,18332851826589), powerIntervalFromScaled (68188362527/51394944000:ℚ) (18417306122941,18469451811767)⟩,⟨powerIntervalFromScaled (93042252484878393/500000000000000000:ℚ) (854305273369,857375636750), powerIntervalFromScaled (219138323582137637/1000000000000000000:ℚ) (1085163910399,1088684148284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437), powerIntervalFromScaled (48865293/40309760:ℚ) (15154968453487,15184165881785)⟩,⟨powerIntervalFromScaled (109390269416062363/1000000000000000000:ℚ) (392700468784,394558796052), powerIntervalFromScaled (69399561483821607/500000000000000000:ℚ) (556344165228,558692999665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20887946710793,20959298828883)⟩,⟨powerIntervalFromScaled (214670225666678393/500000000000000000:ℚ) (2902703293987,2907944088664), powerIntervalFromScaled (468123025293737637/1000000000000000000:ℚ) (3294191887546,3299530675657)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (68188362527/51394944000:ℚ) (18417306122941,18469451811767), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18553433245159,18606598699647)⟩,⟨powerIntervalFromScaled (4676943573315847/25000000000000000:ℚ) (860984485960,864069040852), powerIntervalFromScaled (55109637508520569/250000000000000000:ℚ) (1094596366276,1098133342865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15154968453487,15184165881785), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15277586468886,15307591207060)⟩,⟨powerIntervalFromScaled (27365549806154431/250000000000000000:ℚ) (393078294101,394937855440), powerIntervalFromScaled (3478900600319153/25000000000000000:ℚ) (558438259708,560792862709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20887946710793,20959298828883), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543)⟩,⟨powerIntervalFromScaled (10853545042945847/25000000000000000:ℚ) (2950315480831,2955572112942), powerIntervalFromScaled (118323607530920569/250000000000000000:ℚ) (3347566869057,3352913568913)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932)⟩ ![
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18553433245159,18606598699647), powerIntervalFromScaled (22884701551/17131648000:ℚ) (18690098866775,18744292807297)⟩,⟨powerIntervalFromScaled (46990448628274573/250000000000000000:ℚ) (866943282388,870040434172), powerIntervalFromScaled (55407304553983163/250000000000000000:ℚ) (1103256661128,1106808901566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15277586468886,15307591207060), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15400735290031,15431555448949)⟩,⟨powerIntervalFromScaled (27411129404716837/250000000000000000:ℚ) (394036471831,395899160436), powerIntervalFromScaled (34905720778550427/250000000000000000:ℚ) (561181281493,563543423283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21237624089666,21311808678387)⟩,⟨powerIntervalFromScaled (109714509765324573/250000000000000000:ℚ) (2997321607122,3002592775376), powerIntervalFromScaled (119595201331233163/250000000000000000:ℚ) (3400328300326,3405681600928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (22884701551/17131648000:ℚ) (18690098866775,18744292807297), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18827303280614,18882534450888)⟩,⟨powerIntervalFromScaled (94368200313012461/500000000000000000:ℚ) (872175058484,875283220879), powerIntervalFromScaled (222710047399016869/1000000000000000000:ℚ) (1111136720671,1114702763471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15400735290031,15431555448949), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084)⟩,⟨powerIntervalFromScaled (109937502881383131/1000000000000000000:ℚ) (395577806791,397445518801), powerIntervalFromScaled (70099978524187539/500000000000000000:ℚ) (564577740391,566949189685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21237624089666,21311808678387), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350)⟩,⟨powerIntervalFromScaled (221744461457562461/500000000000000000:ℚ) (3043705162908,3048989620566), powerIntervalFromScaled (483381890245216869/1000000000000000000:ℚ) (3452458863047,3457817512651)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067)⟩ ![
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18827303280614,18882534450888), powerIntervalFromScaled (69119846779/51394944000:ℚ) (18965046778670,19021323945703)⟩,⟨powerIntervalFromScaled (189401304752498477/1000000000000000000:ℚ) (876673832217,879791425888), powerIntervalFromScaled (1789446077065021/8000000000000000:ℚ) (1118229054046,1121807449639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15648626611631,15681102044050)⟩,⟨powerIntervalFromScaled (882731444257379/8000000000000000:ℚ) (397705906308,399580539628), powerIntervalFromScaled (140887500040301523/1000000000000000000:ℚ) (568632838417,571015361003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21590421057647,21667490618729)⟩,⟨powerIntervalFromScaled (448034215326298477/1000000000000000000:ℚ) (3089450012331,3094746566392), powerIntervalFromScaled (3906379415485821/8000000000000000:ℚ) (3503941604645,3509304409958)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (69119846779/51394944000:ℚ) (18965046778670,19021323945703), powerIntervalFromScaled (11558786307/8565824000:ℚ) (19103329652110,19160661606144)⟩,⟨powerIntervalFromScaled (189956252888363117/1000000000000000000:ℚ) (880434241437,883559692574), powerIntervalFromScaled (224541079690273867/1000000000000000000:ℚ) (1124526750838,1128116060100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15648626611631,15681102044050), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15773369740674,15806685075391)⟩,⟨powerIntervalFromScaled (110856573385026133/1000000000000000000:ℚ) (400425181361,402308634463), powerIntervalFromScaled (141685763815536883/1000000000000000000:ℚ) (573352467664,575747824954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21590421057647,21667490618729), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192)⟩,⟨powerIntervalFromScaled (452493680786063117/1000000000000000000:ℚ) (3134540385676,3139847896053), powerIntervalFromScaled (493127160095073867/1000000000000000000:ℚ) (3554759930740,3560125756098)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (19103329652110,19160661606144), powerIntervalFromScaled (13917117781/10278988800:ℚ) (19242152191274,19300547745730)⟩,⟨powerIntervalFromScaled (95200496746769049/500000000000000000:ℚ) (883451542556,886583281442), powerIntervalFromScaled (225290735008321829/1000000000000000000:ℚ) (1130023478836,1133622271600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15773369740674,15806685075391), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15898644932651,15932808379620)⟩,⟨powerIntervalFromScaled (111483201602678171/1000000000000000000:ℚ) (403740845468,405635016162), powerIntervalFromScaled (71297498825030951/500000000000000000:ℚ) (578743206687,581153154243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21946341424242,22026348765787)⟩,⟨powerIntervalFromScaled (228433543089969049/500000000000000000:ℚ) (3178960871876,3184278250555), powerIntervalFromScaled (497870837014021829/1000000000000000000:ℚ) (3604897598024,3610265364558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (13917117781/10278988800:ℚ) (19242152191274,19300547745730), powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112)⟩,⟨powerIntervalFromScaled (38147055488412221/200000000000000000:ℚ) (885721610143,888858069688), powerIntervalFromScaled (225929455638929757/1000000000000000000:ℚ) (1134713482566,1138320336102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15898644932651,15932808379620), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221)⟩,⟨powerIntervalFromScaled (112221582750170243/1000000000000000000:ℚ) (407658911343,409565695513), powerIntervalFromScaled (28723089684047779/200000000000000000:ℚ) (584812315472,587238601499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21946341424242,22026348765787), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960)⟩,⟨powerIntervalFromScaled (92230840147772221/200000000000000000:ℚ) (3222696411448,3228022621633), powerIntervalFromScaled (502528207523729757/1000000000000000000:ℚ) (3654338707555,3659707392340)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112), powerIntervalFromScaled (23350443677/17131648000:ℚ) (19521417424066,19581966712071)⟩,⟨powerIntervalFromScaled (190958857975335889/1000000000000000000:ℚ) (887240937427,890380551698), powerIntervalFromScaled (45291394838959511/200000000000000000:ℚ) (1138591582521,1142205080006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16150792751943,16186677151660)⟩,⟨powerIntervalFromScaled (22614396369260489/200000000000000000:ℚ) (412186185415,414107475717), powerIntervalFromScaled (144747360650164111/1000000000000000000:ℚ) (591567729038,594012092848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22305388974718,22388387209559)⟩,⟨powerIntervalFromScaled (465354795991735889/1000000000000000000:ℚ) (3265732289830,3271066345079), powerIntervalFromScaled (101419804788719511/200000000000000000:ℚ) (3703067698399,3708436333600)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (23350443677/17131648000:ℚ) (19521417424066,19581966712071), powerIntervalFromScaled (35142101047/25697472000:ℚ) (19661860694309,19723500161528)⟩,⟨powerIntervalFromScaled (191071490655596977/1000000000000000000:ℚ) (888006637695,891147840423), powerIntervalFromScaled (7089782056251047/31250000000000000:ℚ) (1141653175124,1145271904087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16150792751943,16186677151660), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16277666000145,16314423289390)⟩,⟨powerIntervalFromScaled (3563583169180203/31250000000000000:ℚ) (417330260298,419267944816), powerIntervalFromScaled (145990976556703023/1000000000000000000:ℚ) (599018049747,601482220190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22305388974718,22388387209559), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850)⟩,⟨powerIntervalFromScaled (469468645720796977/1000000000000000000:ℚ) (3308054131114,3313395094459), powerIntervalFromScaled (15986970032257297/31250000000000000:ℚ) (3751069341648,3756437013644)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (35142101047/25697472000:ℚ) (19661860694309,19723500161528), powerIntervalFromScaled (70517073157/51394944000:ℚ) (19802844783521,19865583335546)⟩,⟨powerIntervalFromScaled (191072933320912689/1000000000000000000:ℚ) (888016446588,891157669658), powerIntervalFromScaled (113588674020367951/500000000000000000:ℚ) (1143894233384,1147516784137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16277666000145,16314423289390), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16405072553063,16442711039859)⟩,⟨powerIntervalFromScaled (57554940763982049/500000000000000000:ℚ) (423099505315,425055466167), powerIntervalFromScaled (147346536095487311/1000000000000000000:ℚ) (607172538426,609658232277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22667567470439,22753610014524)⟩,⟨powerIntervalFromScaled (473495525916312689/1000000000000000000:ℚ) (3349647892113,3354994875169), powerIntervalFromScaled (257990007969267951/500000000000000000:ℚ) (3798328734748,3803694583248)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (70517073157/51394944000:ℚ) (19802844783521,19865583335546), powerIntervalFromScaled (1179165737/856582400:ℚ) (19944369978005,20008216543337)⟩,⟨powerIntervalFromScaled (47740736510451307/250000000000000000:ℚ) (887268725293,890408397227), powerIntervalFromScaled (45473936183643463/200000000000000000:ℚ) (1145311308253,1148936272304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16405072553063,16442711039859), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515)⟩,⟨powerIntervalFromScaled (23259579972796537/200000000000000000:ℚ) (429503055219,431479167118), powerIntervalFromScaled (37203569250998693/250000000000000000:ℚ) (616041104349,618550024671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22667567470439,22753610014524), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710)⟩,⟨powerIntervalFromScaled (119358803683401307/250000000000000000:ℚ) (3390499856775,3395852018841), powerIntervalFromScaled (104057941631103463/200000000000000000:ℚ) (3844831296149,3850194513303)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19944369978005,20008216543337), powerIntervalFromScaled (70982815283/51394944000:ℚ) (20086436563272,20151400093266)⟩,⟨powerIntervalFromScaled (190741291078836767/1000000000000000000:ℚ) (885762464644,888899009069), powerIntervalFromScaled (11372488340141549/50000000000000000:ℚ) (1145901530685,1149527499138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16661486804469,16700912707812)⟩,⟨powerIntervalFromScaled (5879948587128451/50000000000000000:ℚ) (436550797243,438548925994), powerIntervalFromScaled (150394434843063233/1000000000000000000:ℚ) (625634294208,628168128666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23032880649195,23122021219986)⟩,⟨powerIntervalFromScaled (481287492452136767/1000000000000000000:ℚ) (3430596630922,3435953178070), powerIntervalFromScaled (26225593973741549/50000000000000000:ℚ) (3890562760253,3895922589742)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (70982815283/51394944000:ℚ) (20086436563272,20151400093266), powerIntervalFromScaled (35607843173/25697472000:ℚ) (20229044824043,20295134292858)⟩,⟨powerIntervalFromScaled (3808154656831443/20000000000000000:ℚ) (883497290154,886629124257), powerIntervalFromScaled (113708675194612449/500000000000000000:ℚ) (1145662614390,1149288176324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16661486804469,16700912707812), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16790495116342,16830827287220)⟩,⟨powerIntervalFromScaled (59506675087287551/500000000000000000:ℚ) (444253356623,446275357576), powerIntervalFromScaled (3041744860774557/20000000000000000:ℚ) (635963280152,638523699294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23032880649195,23122021219986), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389)⟩,⟨powerIntervalFromScaled (9701042828677443/20000000000000000:ℚ) (3469925137268,3475285321422), powerIntervalFromScaled (264323146971162449/500000000000000000:ℚ) (3935509172623,3940864908748)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (35607843173/25697472000:ℚ) (20229044824043,20295134292858), powerIntervalFromScaled (23816185803/17131648000:ℚ) (20372195044257,20439419448800)⟩,⟨powerIntervalFromScaled (18996203784840759/100000000000000000:ℚ) (880473467984,883599000963), powerIntervalFromScaled (113636089326393731/500000000000000000:ℚ) (1144592859297,1148216600139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16790495116342,16830827287220), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16920037959719,16961284803228)⟩,⟨powerIntervalFromScaled (60270642952206269/500000000000000000:ℚ) (452622080775,454669797211), powerIntervalFromScaled (15389293292169241/100000000000000000:ℚ) (647039846990,649628502486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23401332225520,23493624840422)⟩,⟨powerIntervalFromScaled (48872894608430759/100000000000000000:ℚ) (3508472610737,3513835728738), powerIntervalFromScaled (266346358907493731/500000000000000000:ℚ) (3979656885466,3985007872221)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (23816185803/17131648000:ℚ) (20372195044257,20439419448800), powerIntervalFromScaled (527069327/377904000:ℚ) (20515887507074,20584255866949)⟩,⟨powerIntervalFromScaled (189403974687901519/1000000000000000000:ℚ) (876691911891,879809543395), powerIntervalFromScaled (227014000808046313/1000000000000000000:ℚ) (1142691155737,1146311655619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16920037959719,16961284803228), powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351)⟩,⟨powerIntervalFromScaled (122183027451753687/1000000000000000000:ℚ) (461669022256,463744283719), powerIntervalFromScaled (155811733765898481/1000000000000000000:ℚ) (658876378664,661494901510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23401332225520,23493624840422), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071)⟩,⟨powerIntervalFromScaled (492317692814201519/1000000000000000000:ℚ) (3546226594036,3551591986706), powerIntervalFromScaled (536650919520246313/1000000000000000000:ℚ) (4022992553369,4028338183511)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20515887507074,20584255866949), powerIntervalFromScaled (12024528433/8565824000:ℚ) (20804900289291,20875583709170)⟩,⟨powerIntervalFromScaled (173526329564643977/1000000000000000000:ℚ) (771293592639,774181010667), powerIntervalFromScaled (235582572217303/976562500000000:ℚ) (1248927277848,1252721958723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17311876718337,17355918251179)⟩,⟨powerIntervalFromScaled (3460312245268179/31250000000000000:ℚ) (399756454459,401637741103), powerIntervalFromScaled (173050857242856023/1000000000000000000:ℚ) (768203743816,771084108475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23959902154621,24057024770609)⟩,⟨powerIntervalFromScaled (480611185585443977/1000000000000000000:ℚ) (3423546439896,3428902265772), powerIntervalFromScaled (17480645627950571/31250000000000000:ℚ) (4274697028194,4279998312936)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (12024528433/8565824000:ℚ) (20804900289291,20875583709170), powerIntervalFromScaled (18153228181/12848736000:ℚ) (21096085420572,21169120249937)⟩,⟨powerIntervalFromScaled (85755697165096059/500000000000000000:ℚ) (758226546848,761084011604), powerIntervalFromScaled (1501646290035743/6250000000000000:ℚ) (1241563510945,1245346557698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17311876718337,17355918251179), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603)⟩,⟨powerIntervalFromScaled (715473930798007/6250000000000000:ℚ) (419694373883,421639561672), powerIntervalFromScaled (88895481382603941/500000000000000000:ℚ) (799181911244,802132181513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23959902154621,24057024770609), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846)⟩,⟨powerIntervalFromScaled (243505790431596059/500000000000000000:ℚ) (3490451050130,3495812873810), powerIntervalFromScaled (885959475932217/1562500000000000:ℚ) (4360305329564,4365586541034)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (21096085420572,21169120249937), powerIntervalFromScaled (1461573097/1027898880:ℚ) (21389445138625,21464867906677)⟩,⟨powerIntervalFromScaled (8452118354375249/50000000000000000:ℚ) (742311356926,745131894493), powerIntervalFromScaled (119417215475363263/500000000000000000:ℚ) (1230775523128,1234541410488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17841830201483,17889717114343)⟩,⟨powerIntervalFromScaled (59340324141336737/500000000000000000:ℚ) (442437663819,444454055200), powerIntervalFromScaled (9149404890884751/50000000000000000:ℚ) (833588925850,836614784495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24715680717547,24819435167932)⟩,⟨powerIntervalFromScaled (24652770382425249/50000000000000000:ℚ) (3554003260296,3559369048495), powerIntervalFromScaled (287145578538113263/500000000000000000:ℚ) (4442416012554,4447675667712)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (1461573097/1027898880:ℚ) (21389445138625,21464867906677), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21684981669139,21762829083983)⟩,⟨powerIntervalFromScaled (16611749769463411/100000000000000000:ℚ) (723596696026,726373171984), powerIntervalFromScaled (118473856716933191/500000000000000000:ℚ) (1216577557916,1220320651267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17841830201483,17889717114343), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140)⟩,⟨powerIntervalFromScaled (61673173325216809/500000000000000000:ℚ) (468113779650,470208504856), powerIntervalFromScaled (18864399601956589/100000000000000000:ℚ) (871550424339,874657274567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24715680717547,24819435167932), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640)⟩,⟨powerIntervalFromScaled (49874105558683411/100000000000000000:ℚ) (3614119352388,3619487364812), powerIntervalFromScaled (290605086799783191/500000000000000000:ℚ) (4520934460914,4526171432579)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21684981669139,21762829083983), powerIntervalFromScaled (37005069551/25697472000:ℚ) (21982697225915,22063006173763)⟩,⟨powerIntervalFromScaled (20341883091415439/125000000000000000:ℚ) (702143878176,704868974230), powerIntervalFromScaled (11730068565243587/50000000000000000:ℚ) (1198993725547,1202708253266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18380374733430,18432244566938)⟩,⟨powerIntervalFromScaled (6423739468881413/50000000000000000:ℚ) (496859520002,499039503818), powerIntervalFromScaled (24345045308909561/125000000000000000:ℚ) (913199478422,916392410831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25484078592866,25594686268662)⟩,⟨powerIntervalFromScaled (63008367757315439/125000000000000000:ℚ) (3670720179932,3676088953157), powerIntervalFromScaled (29388469039738587/50000000000000000:ℚ) (4595770443695,4600983944694)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (37005069551/25697472000:ℚ) (21982697225915,22063006173763), powerIntervalFromScaled (18618970307/12848736000:ℚ) (22282594011011,22365401555381)⟩,⟨powerIntervalFromScaled (31778674907151129/200000000000000000:ℚ) (678027575956,680693767355), powerIntervalFromScaled (231793552543356849/1000000000000000000:ℚ) (1178058323923,1181738349553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18380374733430,18432244566938), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077)⟩,⟨powerIntervalFromScaled (134067811487043151/1000000000000000000:ℚ) (528820270701,531092197414), powerIntervalFromScaled (40267774942548871/200000000000000000:ℚ) (958676128559,961959887321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25484078592866,25594686268662), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916)⟩,⟨powerIntervalFromScaled (101806302246171129/200000000000000000:ℚ) (3723731086630,3729099417746), powerIntervalFromScaled (593967074796856849/1000000000000000000:ℚ) (4666838034830,4672027601913)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (18618970307/12848736000:ℚ) (22282594011011,22365401555381), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22888940016476,22976856649767)⟩,⟨powerIntervalFromScaled (59808780384992527/500000000000000000:ℚ) (447556795861,449588974958), powerIntervalFromScaled (259206340038657179/1000000000000000000:ℚ) (1387347509173,1391349474037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777)⟩,⟨powerIntervalFromScaled (112234671960342821/1000000000000000000:ℚ) (407728474462,409635482078), powerIntervalFromScaled (121677191577707473/500000000000000000:ℚ) (1265000338846,1268820194016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641)⟩,⟨powerIntervalFromScaled (239330016818642527/500000000000000000:ℚ) (3403232313330,3408585942400), powerIntervalFromScaled (639691365726057179/1000000000000000000:ℚ) (5201660596224,5206621022500)⟩⟩])

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22888940016476,22976856649767), powerIntervalFromScaled (6361570811/4282912000:ℚ) (23504037072178,23597213156690)⟩,⟨powerIntervalFromScaled (108255733109606231/1000000000000000000:ℚ) (386756334643,388595176551), powerIntervalFromScaled (62928090724747973/250000000000000000:ℚ) (1329062915870,1332980181308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635)⟩,⟨powerIntervalFromScaled (31330127276627027/250000000000000000:ℚ) (479115049572,481242700690), powerIntervalFromScaled (260204155307993769/1000000000000000000:ℚ) (1395167561737,1399180615279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27460469975055,27589194514556)⟩,⟨powerIntervalFromScaled (485401651515806231/1000000000000000000:ℚ) (3473583587418,3478944076732), powerIntervalFromScaled (162727624671397973/250000000000000000:ℚ) (5335664747888,5340554861671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (6361570811/4282912000:ℚ) (23504037072178,23597213156690), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (47511853608787231/500000000000000000:ℚ) (319599454886,321208326416), powerIntervalFromScaled (121172471586083809/500000000000000000:ℚ) (1257331179050,1261139059907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (70145935983516191/500000000000000000:ℚ) (565119318504,567492249147), powerIntervalFromScaled (139467714904412769/500000000000000000:ℚ) (1544516037479,1548728974127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27460469975055,27589194514556), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (245333498752637231/500000000000000000:ℚ) (3528845228935,3534209647575), powerIntervalFromScaled (330329472789133809/500000000000000000:ℚ) (5452974747512,5457799276988)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T21Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T21Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T21Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T21Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T21Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T21Pack4Fast.wy smallRowParametersB6T21Pack4Fast.wz smallRowParametersB6T21Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T22Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(8096248273129/8000000000000:ℚ),(3789384273129/8000000000000:ℚ),(-2609/31250:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (31885837/160609200:ℚ) (299423211449,304303669937)⟩,⟨powerIntervalFromScaled (14971160572337231/500000000000000000:ℚ) (59001366166,59444662662), powerIntervalFromScaled (141758771710079511/200000000000000000:ℚ) (6043885346813,6048325123567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (723704047/6424368000:ℚ) (87549845204,89482493315)⟩,⟨powerIntervalFromScaled (4377492260087231/500000000000000000:ℚ) (9763282086,9862476324), powerIntervalFromScaled (124620790270979511/200000000000000000:ℚ) (5005524923169,5010579152435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (3978399/2141456000:ℚ) (11850268,12619388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113013914307559511/200000000000000000:ℚ) (4338446963603,4343733535286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (299423211449,304303669937), powerIntervalFromScaled (12240313/200761500:ℚ) (23104322531,23759763734)⟩,⟨powerIntervalFromScaled (103904816388252221/200000000000000000:ℚ) (3836556940573,3841920686203), powerIntervalFromScaled (181507123242535673/200000000000000000:ℚ) (8676730758976,8678526980515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723704047/6424368000:ℚ) (87549845204,89482493315), powerIntervalFromScaled (379754819/3212184000:ℚ) (97222155988,99320344881)⟩,⟨powerIntervalFromScaled (102393604765312221/200000000000000000:ℚ) (3755199714347,3760567261442), powerIntervalFromScaled (177210699710095673/200000000000000000:ℚ) (8377912978835,8380075620781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (11850268,12619388), powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348)⟩,⟨powerIntervalFromScaled (95801050515972221/200000000000000000:ℚ) (3406823722342,3412177752633), powerIntervalFromScaled (175420812838435673/200000000000000000:ℚ) (8254407454241,8256717039608)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB6T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (23104322531,23759763734), powerIntervalFromScaled (306312941/1606092000:ℚ) (274446053428,279031375958)⟩,⟨powerIntervalFromScaled (847459156845388151/1000000000000000000:ℚ) (7849471780522,7852244045745), powerIntervalFromScaled (198230655936891719/200000000000000000:ℚ) (9870841221200,9871028356304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (97222155988,99320344881), powerIntervalFromScaled (3002232961/12848736000:ℚ) (426409864210,432654677113)⟩,⟨powerIntervalFromScaled (832096826729888151/1000000000000000000:ℚ) (7642181048043,7645178483086), powerIntervalFromScaled (196748299267751719/200000000000000000:ℚ) (9763041915657,9763383355723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722)⟩,⟨powerIntervalFromScaled (772971149768988151/1000000000000000000:ℚ) (6860993811631,6864764259499), powerIntervalFromScaled (190237944284991719/200000000000000000:ℚ) (9294063671017,9295055981870)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (274446053428,279031375958), powerIntervalFromScaled (821016319/3212184000:ℚ) (518067661262,525183375176)⟩,⟨powerIntervalFromScaled (939622366101182913/1000000000000000000:ℚ) (9129179507773,9130392551206), powerIntervalFromScaled (126234684590252113/125000000000000000:ℚ) (10144620911355,10144833645313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (426409864210,432654677113), powerIntervalFromScaled (7487679607/25697472000:ℚ) (688448356634,696990404317)⟩,⟨powerIntervalFromScaled (922441663187082913/1000000000000000000:ℚ) (8886012587910,8887543223974), powerIntervalFromScaled (124335136955477113/125000000000000000:ℚ) (9922282296914,9922395193371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665)⟩,⟨powerIntervalFromScaled (849530001852282913/1000000000000000000:ℚ) (7877548609905,7880289758707), powerIntervalFromScaled (117000694810802113/125000000000000000:ℚ) (9077816584279,9079097505605)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (518067661262,525183375176), powerIntervalFromScaled (74016923/256974720:ℚ) (671407451547,679816577348)⟩,⟨powerIntervalFromScaled (484141586181421109/500000000000000000:ℚ) (9539420802433,9540076786374), powerIntervalFromScaled (100398461932976269/100000000000000000:ℚ) (10058261898237,10058347234640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (688448356634,696990404317), powerIntervalFromScaled (968151347/3023232000:ℚ) (845033174169,854710503392)⟩,⟨powerIntervalFromScaled (475396889879221109/500000000000000000:ℚ) (9288404391030,9289404349071), powerIntervalFromScaled (98694654979256269/100000000000000000:ℚ) (9809611245677,9809886237500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023)⟩,⟨powerIntervalFromScaled (435422725197671109/500000000000000000:ℚ) (8168381914461,8170792262595), powerIntervalFromScaled (91446080112066269/100000000000000000:ℚ) (8773764451394,8775438437548)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (671407451547,679816577348), powerIntervalFromScaled (257351689/803046000:ℚ) (846363491089,856049849560)⟩,⟨powerIntervalFromScaled (193853709843067291/200000000000000000:ℚ) (9553626337125,9554262564866), powerIntervalFromScaled (1004866649409530903/1000000000000000000:ℚ) (10071173100784,10071277415182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (845033174169,854710503392), powerIntervalFromScaled (747574441/2141456000:ℚ) (1019040108431,1029821192529)⟩,⟨powerIntervalFromScaled (190378282983687291/200000000000000000:ℚ) (9304095807259,9305074549705), powerIntervalFromScaled (987504077147330903/1000000000000000000:ℚ) (9817719259050,9817982648867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531)⟩,⟨powerIntervalFromScaled (172963833343647291/200000000000000000:ℚ) (8085819811156,8088325624398), powerIntervalFromScaled (907960228482030903/1000000000000000000:ℚ) (8682670470370,8684459254764)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (846363491089,856049849560), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1043332146442,1054255770907)⟩,⟨powerIntervalFromScaled (193160903453588469/200000000000000000:ℚ) (9503717243054,9504422745232), powerIntervalFromScaled (1001378515141770461/1000000000000000000:ℚ) (10020144150532,10020173599735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1019040108431,1029821192529), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1210726869529,1222564481756)⟩,⟨powerIntervalFromScaled (189794729236608469/200000000000000000:ℚ) (9262402866210,9263437894620), powerIntervalFromScaled (984110853407570461/1000000000000000000:ℚ) (9768405086734,9768738890721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363)⟩,⟨powerIntervalFromScaled (170939108144468469/200000000000000000:ℚ) (7947721848403,7950384590695), powerIntervalFromScaled (897415890294170461/1000000000000000000:ℚ) (8535551849537,8537523089574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1043332146442,1054255770907), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1262677673338,1274776387652)⟩,⟨powerIntervalFromScaled (957898998354163691/1000000000000000000:ℚ) (9390126456861,9390988198295), powerIntervalFromScaled (12419128398934963/12500000000000000:ℚ) (9905492188420,9905629358789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1210726869529,1222564481756), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1420334016362,1433166087128)⟩,⟨powerIntervalFromScaled (942060028406563691/1000000000000000000:ℚ) (9163848872413,9165015861011), powerIntervalFromScaled (12209884995076213/12500000000000000:ℚ) (9662289831113,9662773921966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854)⟩,⟨powerIntervalFromScaled (840498774533963691/1000000000000000000:ℚ) (7755334772696,7758210295625), powerIntervalFromScaled (11035716313839963/12500000000000000:ℚ) (8333737703651,8335953210794)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1262677673338,1274776387652), powerIntervalFromScaled (144618763/321218400:ℚ) (1769826015113,1784006089008)⟩,⟨powerIntervalFromScaled (183791877289426097/200000000000000000:ℚ) (8836980013857,8838573524114), powerIntervalFromScaled (247262240897202149/250000000000000000:ℚ) (9840197318054,9840428492359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1420334016362,1433166087128), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1894199489000,1908778570148)⟩,⟨powerIntervalFromScaled (181296427666626097/200000000000000000:ℚ) (8661999683379,8663814324214), powerIntervalFromScaled (243320832321602149/250000000000000000:ℚ) (9611573892738,9612129212332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699)⟩,⟨powerIntervalFromScaled (158027735175606097/200000000000000000:ℚ) (7085063489047,7088624855114), powerIntervalFromScaled (218007196695827149/250000000000000000:ℚ) (8184625168978,8187016591834)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1769826015113,1784006089008), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (475353699244462769/500000000000000000:ℚ) (9287169869798,9288171495337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1894199489000,1908778570148), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (469135025550112769/500000000000000000:ℚ) (9109964310346,9111202796733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (411071353781112769/500000000000000000:ℚ) (7508806568484,7511944564752)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T22Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (674132563/803046000:ℚ) (6840543277059,6852523696024)⟩,⟨powerIntervalFromScaled (553047037997/1250000000000:ℚ) (3033155508505,3038437034729), powerIntervalFromScaled (175507593152131531/200000000000000000:ℚ) (8260382057290,8262684595875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (306420629/377904000:ℚ) (6344424428845,6357741465671)⟩,⟨powerIntervalFromScaled (4919158534329/10000000000000:ℚ) (3541992848113,3547358014999), powerIntervalFromScaled (175507593152131531/200000000000000000:ℚ) (8260382057290,8262684595875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213)⟩,⟨powerIntervalFromScaled (2819805520787/10000000000000:ℚ) (1569245847831,1573489789420), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6840543277059,6852523696024), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (695963377852911849/1000000000000000000:ℚ) (5884501999296,5889054207682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6344424428845,6357741465671), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (90635485769569097/1000000000000000000:ℚ) (298240063274,299771648061), powerIntervalFromScaled (745575262674311849/1000000000000000000:ℚ) (6508183248326,6512261153961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534964130493011849/1000000000000000000:ℚ) (4004506884505,4009854883293)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113164703386035673/200000000000000000:ℚ) (4346918061002,4352202574373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128237864238527779/200000000000000000:ℚ) (5219490089734,5224441448225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131164183112155673/200000000000000000:ℚ) (5394654377680,5399511977000)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23602643789838,23696670063719)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (127585461871919511/200000000000000000:ℚ) (5180688595940,5185659574194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20303845588592,20370527511613)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61062610829799511/200000000000000000:ℚ) (1762794006170,1767261617926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852)⟩,⟨powerIntervalFromScaled (5462371043743411/100000000000000000:ℚ) (142178999953,143063621450), powerIntervalFromScaled (137532472414579511/200000000000000000:ℚ) (5782105622816,5786726754488)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23602643789838,23696670063719), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (52442189491787231/500000000000000000:ℚ) (369263334079,371044049058), powerIntervalFromScaled (43463186186858587/50000000000000000:ℚ) (8146686046965,8149121599897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20303845588592,20370527511613), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22547486066553587/50000000000000000:ℚ) (3118905770182,3124209589424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (77095717528787231/500000000000000000:ℚ) (648876757551,651470068766), powerIntervalFromScaled (43463186186858587/50000000000000000:ℚ) (8146686046965,8149121599897)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB6T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T22Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T22Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (322836769/535364000:ℚ) (3336755667659,3353675734379)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67985366528399511/200000000000000000:ℚ) (2062691438472,2067445362362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (49037531/100380750:ℚ) (2112835114460,2128025483750)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85046753483119511/200000000000000000:ℚ) (2862174737692,2867401154235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3336755667659,3353675734379), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4268877354749,4285655930991)⟩,⟨powerIntervalFromScaled (18666893043112221/200000000000000000:ℚ) (311321888399,312901064319), powerIntervalFromScaled (7746753239339139/20000000000000000:ℚ) (2496838924662,2501896412266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2112835114460,2128025483750), powerIntervalFromScaled (120138137/214145600:ℚ) (2852782557109,2869319785530)⟩,⟨powerIntervalFromScaled (46993615952332221/200000000000000000:ℚ) (1201736547964,1205455556162), powerIntervalFromScaled (10194594345737139/20000000000000000:ℚ) (3731205694638,3736573874525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577)⟩,⟨powerIntervalFromScaled (61644505091392221/200000000000000000:ℚ) (1787423695292,1791917469290), powerIntervalFromScaled (11642554194175139/20000000000000000:ℚ) (4531379501477,4536613305049)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4268877354749,4285655930991), powerIntervalFromScaled (120138137/160609200:ℚ) (5325810736663,5341295730237)⟩,⟨powerIntervalFromScaled (18496776126474209/100000000000000000:ℚ) (846815212698,849869570932), powerIntervalFromScaled (90043502748815673/200000000000000000:ℚ) (3111499861097,3116801892029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2852782557109,2869319785530), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (34603275518554209/100000000000000000:ℚ) (2117120361400,2121919131852), powerIntervalFromScaled (118365398701615673/200000000000000000:ℚ) (4642259196296,4647457220660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (41506074721934209/100000000000000000:ℚ) (2762558655299,2767746148536), powerIntervalFromScaled (132989793782235673/200000000000000000:ℚ) (5504854836283,5509649183430)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5325810736663,5341295730237), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5901771613725,5916130971353)⟩,⟨powerIntervalFromScaled (283749197305888151/1000000000000000000:ℚ) (1583666180547,1587927938358), powerIntervalFromScaled (50945133253996823/125000000000000000:ℚ) (2689839346536,2694995126959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4190237839219,4207067789446)⟩,⟨powerIntervalFromScaled (454655515496588151/1000000000000000000:ℚ) (3156473322669,3161785819547), powerIntervalFromScaled (71097082097234323/125000000000000000:ℚ) (4380148929428,4385425136386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007)⟩,⟨powerIntervalFromScaled (519690506040488151/1000000000000000000:ℚ) (3838355056601,3843718689597), powerIntervalFromScaled (79722101681659323/125000000000000000:ℚ) (5178900665602,5183872537729)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5901771613725,5916130971353), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6201739540962,6215408562943)⟩,⟨powerIntervalFromScaled (317044439245709201/1000000000000000000:ℚ) (1862761453273,1867332205704), powerIntervalFromScaled (377825180886564319/1000000000000000000:ℚ) (2407643831095,2412648634702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4190237839219,4207067789446), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4440196768409,4456840489903)⟩,⟨powerIntervalFromScaled (492901246549709201/1000000000000000000:ℚ) (3552377716074,3557743423650), powerIntervalFromScaled (548978558337164319/1000000000000000000:ℚ) (4158906632089,4164231080410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107)⟩,⟨powerIntervalFromScaled (555459342629309201/1000000000000000000:ℚ) (4230928994825,4236239579637), powerIntervalFromScaled (614028684394264319/1000000000000000000:ℚ) (4899230289181,4904330700871)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6201739540962,6215408562943), powerIntervalFromScaled (878544601/1070728000:ℚ) (6509740852228,6522631649482)⟩,⟨powerIntervalFromScaled (157147117109499379/500000000000000000:ℚ) (1839169646169,1843716780027), powerIntervalFromScaled (74657951568271719/200000000000000000:ℚ) (2365479869846,2370458101119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4440196768409,4456840489903), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4697981509802,4714365312550)⟩,⟨powerIntervalFromScaled (247560433956099379/500000000000000000:ℚ) (3575805087214,3581171852136), powerIntervalFromScaled (109888807019331719/200000000000000000:ℚ) (4164066520867,4169390036072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688)⟩,⟨powerIntervalFromScaled (277439063999199379/500000000000000000:ℚ) (4224453870585,4229765775375), powerIntervalFromScaled (122407137624531719/200000000000000000:ℚ) (4875984066247,4881094132365)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6509740852228,6522631649482), powerIntervalFromScaled (431016251/513949440:ℚ) (6825806111792,6837828679467)⟩,⟨powerIntervalFromScaled (308357835672082913/1000000000000000000:ℚ) (1788571772724,1793066754098), powerIntervalFromScaled (365584612627079593/1000000000000000000:ℚ) (2294391342057,2299322278587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4697981509802,4714365312550), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4963626742077,4979674584640)⟩,⟨powerIntervalFromScaled (494173245154782913/1000000000000000000:ℚ) (3565797280641,3571163621354), powerIntervalFromScaled (546760546869679593/1000000000000000000:ℚ) (4134347430089,4139676191563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430)⟩,⟨powerIntervalFromScaled (550803091475782913/1000000000000000000:ℚ) (4179143470517,4184464205826), powerIntervalFromScaled (606567482984579593/1000000000000000000:ℚ) (4812383190506,4817518842854)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6825806111792,6837828679467), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6986872121049,6998426169795)⟩,⟨powerIntervalFromScaled (157761508499790517/500000000000000000:ℚ) (1849698628943,1854256357978), powerIntervalFromScaled (344648953603254017/1000000000000000000:ℚ) (2104745709555,2109534465241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4963626742077,4979674584640), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5099407678482,5115258301976)⟩,⟨powerIntervalFromScaled (251919901890740517/500000000000000000:ℚ) (3668300591969,3673669358854), powerIntervalFromScaled (530866890574754017/1000000000000000000:ℚ) (3959717261652,3965070482403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4549287651568,4565829563991)⟩,⟨powerIntervalFromScaled (279391338789990517/500000000000000000:ℚ) (4268013401173,4273316148525), powerIntervalFromScaled (587560042083354017/1000000000000000000:ℚ) (4593376034130,4598590313749)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6986872121049,6998426169795), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7149965328527,7161027578276)⟩,⟨powerIntervalFromScaled (310001054578876577/1000000000000000000:ℚ) (1802532724364,1807042301900), powerIntervalFromScaled (42329358744989613/125000000000000000:ℚ) (2051232362441,2055976579366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5099407678482,5115258301976), powerIntervalFromScaled (190739977/256974720:ℚ) (5237166412568,5252799943539)⟩,⟨powerIntervalFromScaled (500823818052576577/1000000000000000000:ℚ) (3636220750652,3641589212881), powerIntervalFromScaled (65922664277077113/125000000000000000:ℚ) (3921739871234,3927096941286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4549287651568,4565829563991), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487)⟩,⟨powerIntervalFromScaled (553997126857776577/1000000000000000000:ℚ) (4214644908040,4219958784851), powerIntervalFromScaled (72799164613502113/125000000000000000:ℚ) (4534404542024,4539637421510)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7149965328527,7161027578276), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7482247977693,7492255768789)⟩,⟨powerIntervalFromScaled (143519626609371109/500000000000000000:ℚ) (1610601820596,1614896345020), powerIntervalFromScaled (34079485260326269/100000000000000000:ℚ) (2070401687060,2075162089966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5237166412568,5252799943539), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5518633770428,5533772368186)⟩,⟨powerIntervalFromScaled (241443796639521109/500000000000000000:ℚ) (3447295215619,3452653386904), powerIntervalFromScaled (53207474419916269/100000000000000000:ℚ) (3972904527313,3978256286939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204)⟩,⟨powerIntervalFromScaled (266136389538621109/500000000000000000:ℚ) (3975067982548,3980419496367), powerIntervalFromScaled (58532231517436269/100000000000000000:ℚ) (4567805673176,4573028154171)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7482247977693,7492255768789), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7822683021414,7831540190783)⟩,⟨powerIntervalFromScaled (54343903018607291/200000000000000000:ℚ) (1486413818387,1490551617747), powerIntervalFromScaled (323782596794930903/1000000000000000000:ℚ) (1920963053359,1925590219461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5518633770428,5533772368186), powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387)⟩,⟨powerIntervalFromScaled (94522262666527291/200000000000000000:ℚ) (3340500749218,3345846473386), powerIntervalFromScaled (520144017521430903/1000000000000000000:ℚ) (3843256338553,3848619658301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925)⟩,⟨powerIntervalFromScaled (103574881535767291/200000000000000000:ℚ) (3818747594491,3824112389231), powerIntervalFromScaled (569611573038430903/1000000000000000000:ℚ) (4389558523127,4394832311158)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7822683021414,7831540190783), powerIntervalFromScaled (397992053/428291200:ℚ) (8528123690029,8534383181330)⟩,⟨powerIntervalFromScaled (43558355245128469/200000000000000000:ℚ) (1075422695802,1078925521327), powerIntervalFromScaled (3944939805219963/12500000000000000:ℚ) (1850317595836,1854875945001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6410924621700,6424072551195)⟩,⟨powerIntervalFromScaled (85764567847828469/200000000000000000:ℚ) (2897585092947,2902824117646), powerIntervalFromScaled (6463216835071213/12500000000000000:ℚ) (3809936587093,3815301856123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312)⟩,⟨powerIntervalFromScaled (92966135645488469/200000000000000000:ℚ) (3260352747439,3265685867508), powerIntervalFromScaled (7030098705382463/12500000000000000:ℚ) (4308583061726,4313876697073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8528123690029,8534383181330), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9266509475062,9269763074525)⟩,⟨powerIntervalFromScaled (34076737579086097/200000000000000000:ℚ) (750944170652,753784799712), powerIntervalFromScaled (65626090479927149/250000000000000000:ℚ) (1413247573577,1417286019729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6410924621700,6424072551195), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7046004444368,7057382182758)⟩,⟨powerIntervalFromScaled (78324355414426097/200000000000000000:ℚ) (2537343452144,2542423318877), powerIntervalFromScaled (118556067188152149/250000000000000000:ℚ) (3357192654418,3362540648408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954)⟩,⟨powerIntervalFromScaled (83402330930506097/200000000000000000:ℚ) (2781575642390,2786770965227), powerIntervalFromScaled (127579999969902149/250000000000000000:ℚ) (3737528632646,3742896667555)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9266509475062,9269763074525), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (30759739890827943/1000000000000000000:ℚ) (61372615273,61830174723), powerIntervalFromScaled (100519526247012769/500000000000000000:ℚ) (956588315304,959867974474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7046004444368,7057382182758), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (211544777781712769/500000000000000000:ℚ) (2841085457959,2846304062324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (224276854927512769/500000000000000000:ℚ) (3094692058318,3099989935168)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (390421959949/1250000000000:ℚ) (1822443016273,1826973137210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15344509812859,15374957107434)⟩,⟨powerIntervalFromScaled (109247252660371109/500000000000000000:ℚ) (1080502922049,1084014844456), powerIntervalFromScaled (354123105307630903/1000000000000000000:ℚ) (2189925729052,2194781303065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893), powerIntervalFromScaled (473147337/428291200:ℚ) (12400398953115,12412756337244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32645602237478891/500000000000000000:ℚ) (184576451227,185654193584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539), powerIntervalFromScaled (1172335571/1027898880:ℚ) (13284320573990,13301798442591)⟩,⟨powerIntervalFromScaled (1260331186321109/500000000000000000:ℚ) (1579473029,1599764316), powerIntervalFromScaled (146807238823330903/1000000000000000000:ℚ) (603924169124,606401308360)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15344509812859,15374957107434), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16346905110845,16384140712647)⟩,⟨powerIntervalFromScaled (271211684904682913/1000000000000000000:ℚ) (1482351417693,1486483841023), powerIntervalFromScaled (52544519166189613/125000000000000000:ℚ) (2814272906689,2819481248802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12400398953115,12412756337244), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13296008388382,13313555839747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14162208254939613/125000000000000000:ℚ) (413390315584,415315451836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/1027898880:ℚ) (13284320573990,13301798442591), powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410)⟩,⟨powerIntervalFromScaled (65192761017782913/1000000000000000000:ℚ) (184169455213,185245417458), powerIntervalFromScaled (28053057050727113/125000000000000000:ℚ) (1123672391910,1127260223628)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16346905110845,16384140712647), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16860896151953,16901724832785)⟩,⟨powerIntervalFromScaled (172933955125849379/500000000000000000:ℚ) (2115645030712,2120442612739), powerIntervalFromScaled (85651239043211719/200000000000000000:ℚ) (2891985337751,2897222410832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13296008388382,13313555839747), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13756411232818,13776737314347)⟩,⟨powerIntervalFromScaled (20389119002699379/500000000000000000:ℚ) (92706096979,93341098204), powerIntervalFromScaled (23151488674451719/200000000000000000:ℚ) (426586161350,428553111652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410), powerIntervalFromScaled (61962960739/51394944000:ℚ) (14976744135013,15004776398408)⟩,⟨powerIntervalFromScaled (75613227975599379/500000000000000000:ℚ) (630704338064,633251252673), powerIntervalFromScaled (47712270355671719/200000000000000000:ℚ) (1228717317128,1232479915050)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16860896151953,16901724832785), powerIntervalFromScaled (331943657/256974720:ℚ) (17383442330073,17427998780288)⟩,⟨powerIntervalFromScaled (369294910735309201/1000000000000000000:ℚ) (2328537273941,2333491322669), powerIntervalFromScaled (455422220287864319/1000000000000000000:ℚ) (3164263558653,3169577773077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13756411232818,13776737314347), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14225241221572,14248470547975)⟩,⟨powerIntervalFromScaled (58846418821809201/1000000000000000000:ℚ) (158542602203,159503694688), powerIntervalFromScaled (137469397056564319/1000000000000000000:ℚ) (548564042686,550891344046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (14976744135013,15004776398408), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520)⟩,⟨powerIntervalFromScaled (180879709041309201/1000000000000000000:ℚ) (819575289365,822570617110), powerIntervalFromScaled (272329675711064319/1000000000000000000:ℚ) (1491299464506,1495443707881)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17383442330073,17427998780288), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17914563009245,17962983454837)⟩,⟨powerIntervalFromScaled (97790027597475783/250000000000000000:ℚ) (2532968677012,2538046172359), powerIntervalFromScaled (60132560647746823/125000000000000000:ℚ) (3428229671813,3433585979168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14225241221572,14248470547975), powerIntervalFromScaled (614351017/513949440:ℚ) (14702519301224,14728778127221)⟩,⟨powerIntervalFromScaled (18834999884950783/250000000000000000:ℚ) (227577888560,228836815671), powerIntervalFromScaled (19704994052546823/125000000000000000:ℚ) (670217102361,672863949771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16165764882730,16201752049821)⟩,⟨powerIntervalFromScaled (52332902334500783/250000000000000000:ℚ) (1014860816105,1018252448669), powerIntervalFromScaled (38117168085046823/125000000000000000:ℚ) (1759621387266,1764085592613)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17914563009245,17962983454837), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18183344775785,18233748779564)⟩,⟨powerIntervalFromScaled (428162526241454739/1000000000000000000:ℚ) (2891060001577,2896296750639), powerIntervalFromScaled (238923773180945103/500000000000000000:ℚ) (3394784513792,3400137177299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14702519301224,14728778127221), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14944332847134,14972154276115)⟩,⟨powerIntervalFromScaled (106958155439354739/1000000000000000000:ℚ) (379993263489,381809772816), powerIntervalFromScaled (75844048008495103/500000000000000000:ℚ) (633522990190,636077150805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16165764882730,16201752049821), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16470652278588,16508746142926)⟩,⟨powerIntervalFromScaled (253282713589954739/1000000000000000000:ℚ) (1341210698319,1345145919581), powerIntervalFromScaled (152673641349045103/500000000000000000:ℚ) (1763083133591,1767551055366)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18183344775785,18233748779564), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (438316772019688151/1000000000000000000:ℚ) (2991914933356,2997184484708), powerIntervalFromScaled (489077883528617433/1000000000000000000:ℚ) (3512137853095,3517501217794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14944332847134,14972154276115), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (114415579154588151/1000000000000000000:ℚ) (419371260327,421315423764), powerIntervalFromScaled (160176167303217433/1000000000000000000:ℚ) (686050655455,688736580457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16470652278588,16508746142926), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (267047522299988151/1000000000000000000:ℚ) (1449173188106,1453261091976), powerIntervalFromScaled (320292881714017433/1000000000000000000:ℚ) (1890749498024,1895347705029)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18727363019331,18781838203877)⟩,⟨powerIntervalFromScaled (7001073259769749/15625000000000000:ℚ) (3089797783763,3095094425983), powerIntervalFromScaled (99981813921335673/200000000000000000:ℚ) (3626508574290,3631876863057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15434321751199,15465365098400)⟩,⟨powerIntervalFromScaled (3795861590086373/31250000000000000:ℚ) (457719479954,459782748528), powerIntervalFromScaled (33652351811795673/200000000000000000:ℚ) (737301884200,740110695843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17089615470259,17132066645347)⟩,⟨powerIntervalFromScaled (4382829113844749/15625000000000000:ℚ) (1557215212552,1561444142400), powerIntervalFromScaled (66986382750735673/200000000000000000:ℚ) (2018501139855,2023217113818)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18727363019331,18781838203877), powerIntervalFromScaled (1017399767/755808000:ℚ) (19002604198121,19059167379882)⟩,⟨powerIntervalFromScaled (457415464135747921/1000000000000000000:ℚ) (3184544664177,3189863219013), powerIntervalFromScaled (510338012983403589/1000000000000000000:ℚ) (3737721637118,3743089667355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15434321751199,15465365098400), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15682502181128,15715205242743)⟩,⟨powerIntervalFromScaled (128111337322547921/1000000000000000000:ℚ) (494804521433,496978492663), powerIntervalFromScaled (175941799269503589/1000000000000000000:ℚ) (787050934081,789974042394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17089615470259,17132066645347), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443)⟩,⟨powerIntervalFromScaled (293640709228547921/1000000000000000000:ℚ) (1665079236685,1669438032544), powerIntervalFromScaled (349261484539503589/1000000000000000000:ℚ) (2146082376039,2150904173770)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19002604198121,19059167379882), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19280003193821,19338689558946)⟩,⟨powerIntervalFromScaled (93270872383433021/200000000000000000:ℚ) (3275999606603,3281335410866), powerIntervalFromScaled (20814468252351971/40000000000000000:ℚ) (3845609692252,3850972858354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15682502181128,15715205242743), powerIntervalFromScaled (125027083/100774400:ℚ) (15932809951208,15967205495158)⟩,⟨powerIntervalFromScaled (26868832043573021/200000000000000000:ℚ) (530415714370,532692155274), powerIntervalFromScaled (7328531997199971/40000000000000000:ℚ) (835090195010,838119303882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17720857736507,17767860319077)⟩,⟨powerIntervalFromScaled (61292781287933021/200000000000000000:ℚ) (1772523441436,1777001447672), powerIntervalFromScaled (14531151292875971/40000000000000000:ℚ) (2273251340975,2278167597580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19280003193821,19338689558946), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19559562324133,19620407243870)⟩,⟨powerIntervalFromScaled (237441358270828563/500000000000000000:ℚ) (3364014261354,3369363148094), powerIntervalFromScaled (105995444363611757/200000000000000000:ℚ) (3950012795571,3955367050667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15932809951208,15967205495158), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16185247558200,16221368549413)⟩,⟨powerIntervalFromScaled (70081696140178563/500000000000000000:ℚ) (564362340339,566733200249), powerIntervalFromScaled (38014670474471757/200000000000000000:ℚ) (881228375098,884355482592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17720857736507,17767860319077), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011)⟩,⟨powerIntervalFromScaled (159484085405128563/500000000000000000:ℚ) (1879320060678,1883907129668), powerIntervalFromScaled (75396214646431757/200000000000000000:ℚ) (2399778667413,2404778596603)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19559562324133,19620407243870), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19841283893776,19904322923596)⟩,⟨powerIntervalFromScaled (120749482508269071/250000000000000000:ℚ) (3448447630701,3453805909714), powerIntervalFromScaled (539181707038659183/1000000000000000000:ℚ) (4050778154848,4056119991888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16185247558200,16221368549413), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16439817483593,16477697082998)⟩,⟨powerIntervalFromScaled (36391613359944071/250000000000000000:ℚ) (596471477579,598928893302), powerIntervalFromScaled (196519122978859183/1000000000000000000:ℚ) (925289039807,928506433914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18364412114007,18416162823415)⟩,⟨powerIntervalFromScaled (82787771021194071/250000000000000000:ℚ) (1985254000298,1989940492921), powerIntervalFromScaled (390365697020559183/1000000000000000000:ℚ) (2525446373673,2530519765698)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19841283893776,19904322923596), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20125170194646,20190439073387)⟩,⟨powerIntervalFromScaled (122674367101795279/250000000000000000:ℚ) (3529165834197,3534530271933), powerIntervalFromScaled (10959447616856787/20000000000000000:ℚ) (4147759905113,4153086337335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16439817483593,16477697082998), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16696522193808,16736193757332)⟩,⟨powerIntervalFromScaled (37637706847220279/250000000000000000:ℚ) (626586306750,629122601861), powerIntervalFromScaled (4050956984746787/20000000000000000:ℚ) (967109424650,970409675406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18364412114007,18416162823415), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332)⟩,⟨powerIntervalFromScaled (85752572607570279/250000000000000000:ℚ) (2090121680593,2094898464153), powerIntervalFromScaled (8068601262746787/20000000000000000:ℚ) (2650046917457,2655184135088)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20125170194646,20190439073387), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20411223505970,20478758154980)⟩,⟨powerIntervalFromScaled (248989429237649331/500000000000000000:ℚ) (3606041902073,3611409700986), powerIntervalFromScaled (139086632451957789/250000000000000000:ℚ) (4240818909471,4246127450309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16696522193808,16736193757332), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16955364140394,16996861217982)⟩,⟨powerIntervalFromScaled (77557029195749331/500000000000000000:ℚ) (654564765773,657172445335), powerIntervalFromScaled (52039209027007789/250000000000000000:ℚ) (1006539463460,1009915412107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122)⟩,⟨powerIntervalFromScaled (177271746633399331/500000000000000000:ℚ) (2193730057661,2198588501700), powerIntervalFromScaled (104042911780507789/250000000000000000:ℚ) (2773382385582,2778574358456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20411223505970,20478758154980), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20699446094457,20769282616759)⟩,⟨powerIntervalFromScaled (50483968488544209/100000000000000000:ℚ) (3678955593682,3684324371068), powerIntervalFromScaled (564301504852683147/1000000000000000000:ℚ) (4329822582694,4335111225159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16955364140394,16996861217982), powerIntervalFromScaled (826156537/642436800:ℚ) (17216345760225,17259702094864)⟩,⟨powerIntervalFromScaled (15925374832784209/100000000000000000:ℚ) (680278474678,682950216334), powerIntervalFromScaled (213343452663183147/1000000000000000000:ℚ) (1043440989188,1046885734891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908)⟩,⟨powerIntervalFromScaled (36574845233594209/100000000000000000:ℚ) (2295895789893,2300827760268), powerIntervalFromScaled (428587987267583147/1000000000000000000:ℚ) (2895263795648,2900502013249)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20699446094457,20769282616759), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20989840214451,21062014893905)⟩,⟨powerIntervalFromScaled (102255517475387669/200000000000000000:ℚ) (3747793238432,3753161004778), powerIntervalFromScaled (11436694362467139/20000000000000000:ℚ) (4414644735265,4419911930838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17216345760225,17259702094864), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17479469475692,17524719002450)⟩,⟨powerIntervalFromScaled (32593510790747669/200000000000000000:ℚ) (703611873564,706340515707), powerIntervalFromScaled (4362102579557139/20000000000000000:ℚ) (1077687074945,1081193959490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999)⟩,⟨powerIntervalFromScaled (75324596196347669/200000000000000000:ℚ) (2396444523243,2401442374758), powerIntervalFromScaled (8813533630655139/20000000000000000:ℚ) (3015510490702,3020786994178)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20989840214451,21062014893905), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21282408108074,21356957408555)⟩,⟨powerIntervalFromScaled (258645129114834777/500000000000000000:ℚ) (3812447597050,3817812733938), powerIntervalFromScaled (289471820051679763/500000000000000000:ℚ) (4495165435957,4500410073006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17479469475692,17524719002450), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17744737694889,17791914539962)⟩,⟨powerIntervalFromScaled (83126592176884777/500000000000000000:ℚ) (724461532049,727240059622), powerIntervalFromScaled (111219676622029763/500000000000000000:ℚ) (1109161490708,1112724081473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317)⟩,⟨powerIntervalFromScaled (193582471812584777/500000000000000000:ℚ) (2495210274688,2500266842499), powerIntervalFromScaled (226217692339779763/500000000000000000:ℚ) (3133949611803,3139256984778)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21282408108074,21356957408555), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21577152005374,21654112569959)⟩,⟨powerIntervalFromScaled (522875439888685147/1000000000000000000:ℚ) (3872817741360,3878178978930), powerIntervalFromScaled (292812898463523427/500000000000000000:ℚ) (4571270891234,4576492273002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17744737694889,17791914539962), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18012152811794,18061291291573)⟩,⟨powerIntervalFromScaled (169108398570185147/1000000000000000000:ℚ) (742735599437,745557127776), powerIntervalFromScaled (113171834544223427/500000000000000000:ℚ) (1137758256821,1141370328284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803)⟩,⟨powerIntervalFromScaled (397372253413685147/1000000000000000000:ℚ) (2592034897522,2597143487508), powerIntervalFromScaled (231930902805723427/500000000000000000:ℚ) (3250415636274,3255746994813)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21577152005374,21654112569959), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21874074124461,21953482774622)⟩,⟨powerIntervalFromScaled (528030922748882113/1000000000000000000:ℚ) (3928808951013,3934165345024), powerIntervalFromScaled (591878767877270927/1000000000000000000:ℚ) (4642853340080,4648051162240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18012152811794,18061291291573), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18281717206454,18332851826589)⟩,⟨powerIntervalFromScaled (171531003390882113/1000000000000000000:ℚ) (758353372652,761211129700), powerIntervalFromScaled (229815673073970927/1000000000000000000:ℚ) (1163381279683,1167036793668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819)⟩,⟨powerIntervalFromScaled (407242870030482113/1000000000000000000:ℚ) (2686767615428,2691921993672), powerIntervalFromScaled (474953704896970927/1000000000000000000:ℚ) (3364749971826,3370098953643)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21874074124461,21953482774622), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22474461841609,22558877836937)⟩,⟨powerIntervalFromScaled (253566963197312461/500000000000000000:ℚ) (3703440574934,3708809206135), powerIntervalFromScaled (628080926099137637/1000000000000000000:ℚ) (5064123759082,5069151117106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18281717206454,18332851826589), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18827303280614,18882534450888)⟩,⟨powerIntervalFromScaled (73949117296962461/500000000000000000:ℚ) (610501304832,612995738664), powerIntervalFromScaled (260446587494237637/1000000000000000000:ℚ) (1397069644417,1401085385382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350)⟩,⟨powerIntervalFromScaled (195577090478762461/500000000000000000:ℚ) (2532912504974,2537989969800), powerIntervalFromScaled (521118430340437637/1000000000000000000:ℚ) (3853793904143,3859156519569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22474461841609,22558877836937), powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295)⟩,⟨powerIntervalFromScaled (102793248495112221/200000000000000000:ℚ) (3776661134922,3782027926557), powerIntervalFromScaled (5110916135138621/8000000000000000:ℚ) (5191827257966,5196792647224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18827303280614,18882534450888), powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112)⟩,⟨powerIntervalFromScaled (29850077275212221/200000000000000000:ℚ) (618684049813,621199855691), powerIntervalFromScaled (2125173062192221/8000000000000000:ℚ) (1438065062824,1442137814893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960)⟩,⟨powerIntervalFromScaled (81576659389972221/200000000000000000:ℚ) (2692951160728,2698108356408), powerIntervalFromScaled (4337963077270621/8000000000000000:ℚ) (4084495236511,4089832097680)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23701472241608,23796352546822)⟩,⟨powerIntervalFromScaled (129759336196201307/250000000000000000:ℚ) (3831299557966,3836663625863), powerIntervalFromScaled (129579111533979511/200000000000000000:ℚ) (5299547626926,5304457179588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112), powerIntervalFromScaled (1179165737/856582400:ℚ) (19944369978005,20008216543337)⟩,⟨powerIntervalFromScaled (37207484064651307/250000000000000000:ℚ) (616135941847,618645109531), powerIntervalFromScaled (53816391464279511/200000000000000000:ℚ) (1465352984401,1469462735783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710)⟩,⟨powerIntervalFromScaled (105806468568751307/250000000000000000:ℚ) (2842424743514,2847643850769), powerIntervalFromScaled (112400396911739511/200000000000000000:ℚ) (4304034484502,4309329169285)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23701472241608,23796352546822), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24328129404507,24428469460340)⟩,⟨powerIntervalFromScaled (522331694423001519/1000000000000000000:ℚ) (3866927226984,3872288905787), powerIntervalFromScaled (32757835175511549/50000000000000000:ℚ) (5386663093099,5391525152414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19944369978005,20008216543337), powerIntervalFromScaled (527069327/377904000:ℚ) (20515887507074,20584255866949)⟩,⟨powerIntervalFromScaled (146621468062701519/1000000000000000000:ℚ) (602806486831,605280676738), powerIntervalFromScaled (13536767208556549/50000000000000000:ℚ) (1478544117067,1482671487199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071)⟩,⟨powerIntervalFromScaled (437167669436001519/1000000000000000000:ℚ) (2980446884722,2985712959266), powerIntervalFromScaled (29018613144166549/50000000000000000:ℚ) (4511402525613,4516642357716)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24328129404507,24428469460340), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25607832543378,25719554167237)⟩,⟨powerIntervalFromScaled (45998592428283411/100000000000000000:ℚ) (3210759353310,3216083239448), powerIntervalFromScaled (22676049992413071/31250000000000000:ℚ) (6255106256961,6259387623362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20515887507074,20584255866949), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21684981669139,21762829083983)⟩,⟨powerIntervalFromScaled (7876173453953411/100000000000000000:ℚ) (242856717080,244177025002), powerIntervalFromScaled (10311284107244321/31250000000000000:ℚ) (1974825883951,1979502962823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640)⟩,⟨powerIntervalFromScaled (38584659056033411/100000000000000000:ℚ) (2482789933651,2487839435893), powerIntervalFromScaled (10534742993711223/15625000000000000:ℚ) (5617543887495,5622270229345)⟩⟩])

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25607832543378,25719554167237), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26922831978330,27046560292003)⟩,⟨powerIntervalFromScaled (226070707003342527/500000000000000000:ℚ) (3130971044271,3136277722012), powerIntervalFromScaled (36647839156443587/50000000000000000:ℚ) (6347674520184,6351883165937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21684981669139,21762829083983), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22888940016476,22976856649767)⟩,⟨powerIntervalFromScaled (29928163291392527/500000000000000000:ℚ) (162538897874,163518279699), powerIntervalFromScaled (16299320945263587/50000000000000000:ℚ) (1940121410839,1944766579767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641)⟩,⟨powerIntervalFromScaled (200594101954992527/500000000000000000:ℚ) (2628530626602,2633657444778), powerIntervalFromScaled (35323572229633587/50000000000000000:ℚ) (6014935949975,6019396608130)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26922831978330,27046560292003), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (218451598916387231/500000000000000000:ℚ) (2977809430679,2983074696523), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22888940016476,22976856649767), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (16757000823687231/500000000000000000:ℚ) (69576195702,70082093065), powerIntervalFromScaled (78660003658122973/250000000000000000:ℚ) (1842130586559,1846680708843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (205329960026787231/500000000000000000:ℚ) (2719812385230,2724981579976), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T22Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T22Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T22Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T22Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T22Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T22Pack4Fast.wy smallRowParametersB6T22Pack4Fast.wz smallRowParametersB6T22Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T23Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8549112273129/8000000000000:ℚ),(3214488273129/8000000000000:ℚ),(-31473/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (3978399/1070728000:ℚ) (53328983,56397913)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212451760956335673/200000000000000000:ℚ) (10922399405928,10923806918075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (379754819/3212184000:ℚ) (97222155988,99320344881)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (195313779517235673/200000000000000000:ℚ) (9659078757606,9659567369815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (12240313/200761500:ℚ) (23104322531,23759763734)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212451760956335673/200000000000000000:ℚ) (10922399405928,10923806918075)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (53328983,56397913), powerIntervalFromScaled (1530954473/12848736000:ℚ) (98887422732,101013644282)⟩,⟨powerIntervalFromScaled (865260930012988151/1000000000000000000:ℚ) (8091863095903,8094361962903), powerIntervalFromScaled (198691675807851719/200000000000000000:ℚ) (9904443595631,9904582280604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (97222155988,99320344881), powerIntervalFromScaled (3002232961/12848736000:ℚ) (426409864210,432654677113)⟩,⟨powerIntervalFromScaled (832096826729888151/1000000000000000000:ℚ) (7642181048043,7645178483086), powerIntervalFromScaled (196748299267751719/200000000000000000:ℚ) (9763041915657,9763383355723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (23104322531,23759763734), powerIntervalFromScaled (306312941/1606092000:ℚ) (274446053428,279031375958)⟩,⟨powerIntervalFromScaled (847459156845388151/1000000000000000000:ℚ) (7849471780522,7852244045745), powerIntervalFromScaled (198230655936891719/200000000000000000:ℚ) (9870841221200,9871028356304)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (98887422732,101013644282), powerIntervalFromScaled (1515040877/8565824000:ℚ) (233029976967,237102012482)⟩,⟨powerIntervalFromScaled (968430502370582913/1000000000000000000:ℚ) (9541544337618,9542197370231), powerIntervalFromScaled (128429167473952113/125000000000000000:ℚ) (10403275145482,10403875845634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (426409864210,432654677113), powerIntervalFromScaled (7487679607/25697472000:ℚ) (688448356634,696990404317)⟩,⟨powerIntervalFromScaled (922441663187082913/1000000000000000000:ℚ) (8886012587910,8887543223974), powerIntervalFromScaled (124335136955477113/125000000000000000:ℚ) (9922282296914,9922395193371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (274446053428,279031375958), powerIntervalFromScaled (821016319/3212184000:ℚ) (518067661262,525183375176)⟩,⟨powerIntervalFromScaled (939622366101182913/1000000000000000000:ℚ) (9129179507773,9130392551206), powerIntervalFromScaled (126234684590252113/125000000000000000:ℚ) (10144620911355,10144833645313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (233029976967,237102012482), powerIntervalFromScaled (1507084079/6424368000:ℚ) (430096933024,436378429485)⟩,⟨powerIntervalFromScaled (496313493574571109/500000000000000000:ℚ) (9892319890377,9892476075284), powerIntervalFromScaled (1048704396867530903/1000000000000000000:ℚ) (10719404052357,10720491679134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (688448356634,696990404317), powerIntervalFromScaled (747574441/2141456000:ℚ) (1019040108431,1029821192529)⟩,⟨powerIntervalFromScaled (466641355422371109/500000000000000000:ℚ) (9039209504662,9040541168083), powerIntervalFromScaled (1003162558900830903/1000000000000000000:ℚ) (10046233239699,10046300917158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (518067661262,525183375176), powerIntervalFromScaled (257351689/803046000:ℚ) (846363491089,856049849560)⟩,⟨powerIntervalFromScaled (475329922570821109/500000000000000000:ℚ) (9286490281470,9287492824845), powerIntervalFromScaled (1020200628438030903/1000000000000000000:ℚ) (10296465324184,10296904662210)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (430096933024,436378429485), powerIntervalFromScaled (265487967/1007744000:ℚ) (553232043929,560661043338)⟩,⟨powerIntervalFromScaled (203032798004968469/200000000000000000:ℚ) (10222291933990,10222620167609), powerIntervalFromScaled (1043005170948270461/1000000000000000000:ℚ) (10634410054562,10635365409586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1019040108431,1029821192529), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1210726869529,1222564481756)⟩,⟨powerIntervalFromScaled (189794729236608469/200000000000000000:ℚ) (9262402866210,9263437894620), powerIntervalFromScaled (984110853407570461/1000000000000000000:ℚ) (9768405086734,9768738890721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (846363491089,856049849560), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1043332146442,1054255770907)⟩,⟨powerIntervalFromScaled (193160903453588469/200000000000000000:ℚ) (9503717243054,9504422745232), powerIntervalFromScaled (1001378515141770461/1000000000000000000:ℚ) (10020144150532,10020173599735)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (553232043929,560661043338), powerIntervalFromScaled (7511550001/25697472000:ℚ) (693219832889,701798745723)⟩,⟨powerIntervalFromScaled (1015196762547063691/1000000000000000000:ℚ) (10222774020192,10223102973392), powerIntervalFromScaled (13031753527076213/12500000000000000:ℚ) (10627486471166,10628431095036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1210726869529,1222564481756), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1420334016362,1433166087128)⟩,⟨powerIntervalFromScaled (942060028406563691/1000000000000000000:ℚ) (9163848872413,9165015861011), powerIntervalFromScaled (12209884995076213/12500000000000000:ℚ) (9662289831113,9662773921966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1043332146442,1054255770907), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1262677673338,1274776387652)⟩,⟨powerIntervalFromScaled (957898998354163691/1000000000000000000:ℚ) (9390126456861,9390988198295), powerIntervalFromScaled (12419128398934963/12500000000000000:ℚ) (9905492188420,9905629358789)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (693219832889,701798745723), powerIntervalFromScaled (16506313687/51394944000:ℚ) (850361212565,860074646419)⟩,⟨powerIntervalFromScaled (202270506141206097/200000000000000000:ℚ) (10166274041123,10166518886923), powerIntervalFromScaled (1038287301093994781/1000000000000000000:ℚ) (10564212953186,10565059812967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1420334016362,1433166087128), powerIntervalFromScaled (7463809213/17131648000:ℚ) (1648087289905,1661837658680)⟩,⟨powerIntervalFromScaled (186235245895986097/200000000000000000:ℚ) (9009377589994,9010748297703), powerIntervalFromScaled (965575882746694781/1000000000000000000:ℚ) (9500426032932,9501136089957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1262677673338,1274776387652), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1504737453228,1517928217430)⟩,⟨powerIntervalFromScaled (189113434720986097/200000000000000000:ℚ) (9213801722370,9214902017813), powerIntervalFromScaled (981341517049094781/1000000000000000000:ℚ) (9728216239968,9728607160323)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (850361212565,860074646419), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1024933299356,1035749207611)⟩,⟨powerIntervalFromScaled (50182906222229423/50000000000000000:ℚ) (10053483974149,10053562293692), powerIntervalFromScaled (257570152416527149/250000000000000000:ℚ) (10445417779657,10446082588673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/17131648000:ℚ) (1648087289905,1661837658680), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1894199489000,1908778570148)⟩,⟨powerIntervalFromScaled (45817759409544423/50000000000000000:ℚ) (8800367478766,8802007678789), powerIntervalFromScaled (237627000483027149/250000000000000000:ℚ) (9284320384533,9285325858031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1504737453228,1517928217430), powerIntervalFromScaled (144618763/321218400:ℚ) (1769826015113,1784006089008)⟩,⟨powerIntervalFromScaled (46441621815244423/50000000000000000:ℚ) (8976221577286,8977635511070), powerIntervalFromScaled (241210746399952149/250000000000000000:ℚ) (9489878358630,9490603001844)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB6T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1024933299356,1035749207611), powerIntervalFromScaled (747574441/1606092000:ℚ) (1902428468322,1917032589500)⟩,⟨powerIntervalFromScaled (923353483287027943/1000000000000000000:ℚ) (8898865746067,8900379835323), powerIntervalFromScaled (512598335032312769/500000000000000000:ℚ) (10370207761689,10370758333350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1894199489000,1908778570148), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (469135025550112769/500000000000000000:ℚ) (9109964310346,9111202796733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1769826015113,1784006089008), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (475353699244462769/500000000000000000:ℚ) (9287169869798,9288171495337)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB6T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T23Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1902428468322,1917032589500), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4559480579645,4576012359783)⟩,⟨powerIntervalFromScaled (6700887640217/10000000000000:ℚ) (5567215681709,5571972806612), powerIntervalFromScaled (198781411761831531/200000000000000000:ℚ) (9910988384231,9911117613161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (306420629/377904000:ℚ) (6344424428845,6357741465671)⟩,⟨powerIntervalFromScaled (4919158534329/10000000000000:ℚ) (3541992848113,3547358014999), powerIntervalFromScaled (175507593152131531/200000000000000000:ℚ) (8260382057290,8262684595875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (674132563/803046000:ℚ) (6840543277059,6852523696024)⟩,⟨powerIntervalFromScaled (553047037997/1250000000000:ℚ) (3033155508505,3038437034729), powerIntervalFromScaled (175507593152131531/200000000000000000:ℚ) (8260382057290,8262684595875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4559480579645,4576012359783), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8487395034141,8493812011589)⟩,⟨powerIntervalFromScaled (333991404276869097/1000000000000000000:ℚ) (2010214347744,2014923048837), powerIntervalFromScaled (924069647594311849/1000000000000000000:ℚ) (8908965030931,8910466099670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6344424428845,6357741465671), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (90635485769569097/1000000000000000000:ℚ) (298240063274,299771648061), powerIntervalFromScaled (745575262674311849/1000000000000000000:ℚ) (6508183248326,6512261153961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6840543277059,6852523696024), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (695963377852911849/1000000000000000000:ℚ) (5884501999296,5889054207682)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8487395034141,8493812011589), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13730177151401,13750342953251)⟩,⟨powerIntervalFromScaled (648091091184327/200000000000000000:ℚ) (2280913729,2308978595), powerIntervalFromScaled (176948087654247779/200000000000000000:ℚ) (8359755947147,8361940359048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128237864238527779/200000000000000000:ℚ) (5219490089734,5224441448225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113164703386035673/200000000000000000:ℚ) (4346918061002,4352202574373)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13730177151401,13750342953251), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16858180070148,16898989570102)⟩,⟨powerIntervalFromScaled (8368148000420489/200000000000000000:ℚ) (96261120147,96915153357), powerIntervalFromScaled (59980930102776589/100000000000000000:ℚ) (4734144692202,4739310136857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20303845588592,20370527511613)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61062610829799511/200000000000000000:ℚ) (1762794006170,1767261617926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23602643789838,23696670063719)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (127585461871919511/200000000000000000:ℚ) (5180688595940,5185659574194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16858180070148,16898989570102), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (284780996492712769/500000000000000000:ℚ) (4388999572296,4394273504839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20303845588592,20370527511613), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22547486066553587/50000000000000000:ℚ) (3118905770182,3124209589424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23602643789838,23696670063719), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (52442189491787231/500000000000000000:ℚ) (369263334079,371044049058), powerIntervalFromScaled (43463186186858587/50000000000000000:ℚ) (8146686046965,8149121599897)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB6T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T23Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T23Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3002539901050,3019233303204)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67985366528399511/200000000000000000:ℚ) (2062691438472,2067445362362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (49037531/100380750:ℚ) (2112835114460,2128025483750)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85046753483119511/200000000000000000:ℚ) (2862174737692,2867401154235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (322836769/535364000:ℚ) (3336755667659,3353675734379)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67985366528399511/200000000000000000:ℚ) (2062691438472,2067445362362)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3002539901050,3019233303204), powerIntervalFromScaled (19124323/30232320:ℚ) (3701848743277,3718840257388)⟩,⟨powerIntervalFromScaled (30003206515172221/200000000000000000:ℚ) (623332732035,625860608922), powerIntervalFromScaled (8415184772557139/20000000000000000:ℚ) (2818221800578,2823431677409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2112835114460,2128025483750), powerIntervalFromScaled (120138137/214145600:ℚ) (2852782557109,2869319785530)⟩,⟨powerIntervalFromScaled (46993615952332221/200000000000000000:ℚ) (1201736547964,1205455556162), powerIntervalFromScaled (10194594345737139/20000000000000000:ℚ) (3731205694638,3736573874525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3336755667659,3353675734379), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4268877354749,4285655930991)⟩,⟨powerIntervalFromScaled (18666893043112221/200000000000000000:ℚ) (311321888399,312901064319), powerIntervalFromScaled (7746753239339139/20000000000000000:ℚ) (2496838924662,2501896412266)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3701848743277,3718840257388), powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277)⟩,⟨powerIntervalFromScaled (26937060386074209/100000000000000000:ℚ) (1467653182117,1471766018199), powerIntervalFromScaled (101384074978255673/200000000000000000:ℚ) (3701159306761,3706527961579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2852782557109,2869319785530), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (34603275518554209/100000000000000000:ℚ) (2117120361400,2121919131852), powerIntervalFromScaled (118365398701615673/200000000000000000:ℚ) (4642259196296,4647457220660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4268877354749,4285655930991), powerIntervalFromScaled (120138137/160609200:ℚ) (5325810736663,5341295730237)⟩,⟨powerIntervalFromScaled (18496776126474209/100000000000000000:ℚ) (846815212698,849869570932), powerIntervalFromScaled (90043502748815673/200000000000000000:ℚ) (3111499861097,3116801892029)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4900257036071,4916391099692)⟩,⟨powerIntervalFromScaled (383723184471988151/1000000000000000000:ℚ) (2462826393751,2467864349147), powerIntervalFromScaled (61509518446071823/125000000000000000:ℚ) (3543681501758,3549046759584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4190237839219,4207067789446)⟩,⟨powerIntervalFromScaled (454655515496588151/1000000000000000000:ℚ) (3156473322669,3161785819547), powerIntervalFromScaled (71097082097234323/125000000000000000:ℚ) (4380148929428,4385425136386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5325810736663,5341295730237), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5901771613725,5916130971353)⟩,⟨powerIntervalFromScaled (283749197305888151/1000000000000000000:ℚ) (1583666180547,1587927938358), powerIntervalFromScaled (50945133253996823/125000000000000000:ℚ) (2689839346536,2694995126959)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4900257036071,4916391099692), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5117666431385,5133489255555)⟩,⟨powerIntervalFromScaled (425236369984509201/1000000000000000000:ℚ) (2862200365094,2867426790993), powerIntervalFromScaled (477976638651964319/1000000000000000000:ℚ) (3396126300995,3401479119910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4190237839219,4207067789446), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4440196768409,4456840489903)⟩,⟨powerIntervalFromScaled (492901246549709201/1000000000000000000:ℚ) (3552377716074,3557743423650), powerIntervalFromScaled (548978558337164319/1000000000000000000:ℚ) (4158906632089,4164231080410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5901771613725,5916130971353), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6201739540962,6215408562943)⟩,⟨powerIntervalFromScaled (317044439245709201/1000000000000000000:ℚ) (1862761453273,1867332205704), powerIntervalFromScaled (377825180886564319/1000000000000000000:ℚ) (2407643831095,2412648634702)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5117666431385,5133489255555), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5340172890749,5355633176338)⟩,⟨powerIntervalFromScaled (215497040766699379/500000000000000000:ℚ) (2919073695322,2924320062933), powerIntervalFromScaled (96339413759811719/200000000000000000:ℚ) (3434868508630,3440225482531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4440196768409,4456840489903), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4697981509802,4714365312550)⟩,⟨powerIntervalFromScaled (247560433956099379/500000000000000000:ℚ) (3575805087214,3581171852136), powerIntervalFromScaled (109888807019331719/200000000000000000:ℚ) (4164066520867,4169390036072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6201739540962,6215408562943), powerIntervalFromScaled (878544601/1070728000:ℚ) (6509740852228,6522631649482)⟩,⟨powerIntervalFromScaled (157147117109499379/500000000000000000:ℚ) (1839169646169,1843716780027), powerIntervalFromScaled (74657951568271719/200000000000000000:ℚ) (2365479869846,2370458101119)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5340172890749,5355633176338), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5567793437818,5582838721503)⟩,⟨powerIntervalFromScaled (433856831468482913/1000000000000000000:ℚ) (2947482760455,2952738481848), powerIntervalFromScaled (482541408774979593/1000000000000000000:ℚ) (3443680273913,3449038103626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4697981509802,4714365312550), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4963626742077,4979674584640)⟩,⟨powerIntervalFromScaled (494173245154782913/1000000000000000000:ℚ) (3565797280641,3571163621354), powerIntervalFromScaled (546760546869679593/1000000000000000000:ℚ) (4134347430089,4139676191563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6509740852228,6522631649482), powerIntervalFromScaled (431016251/513949440:ℚ) (6825806111792,6837828679467)⟩,⟨powerIntervalFromScaled (308357835672082913/1000000000000000000:ℚ) (1788571772724,1793066754098), powerIntervalFromScaled (365584612627079593/1000000000000000000:ℚ) (2294391342057,2299322278587)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5567793437818,5582838721503), powerIntervalFromScaled (79226612579/102789888000:ℚ) (5683526739424,5698344488876)⟩,⟨powerIntervalFromScaled (222765592545740517/500000000000000000:ℚ) (3064232232156,3069522240978), powerIntervalFromScaled (470450221000654017/1000000000000000000:ℚ) (3318177685546,3323520183905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4963626742077,4979674584640), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5099407678482,5115258301976)⟩,⟨powerIntervalFromScaled (251919901890740517/500000000000000000:ℚ) (3668300591969,3673669358854), powerIntervalFromScaled (530866890574754017/1000000000000000000:ℚ) (3959717261652,3965070482403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6825806111792,6837828679467), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6986872121049,6998426169795)⟩,⟨powerIntervalFromScaled (157761508499790517/500000000000000000:ℚ) (1849698628943,1854256357978), powerIntervalFromScaled (344648953603254017/1000000000000000000:ℚ) (2104745709555,2109534465241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (79226612579/102789888000:ℚ) (5683526739424,5698344488876), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5800544823974,5815121493827)⟩,⟨powerIntervalFromScaled (444591663023776577/1000000000000000000:ℚ) (3054783538761,3060071017357), powerIntervalFromScaled (58621176015302113/125000000000000000:ℚ) (3302908961544,3308249127426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5099407678482,5115258301976), powerIntervalFromScaled (190739977/256974720:ℚ) (5237166412568,5252799943539)⟩,⟨powerIntervalFromScaled (500823818052576577/1000000000000000000:ℚ) (3636220750652,3641589212881), powerIntervalFromScaled (65922664277077113/125000000000000000:ℚ) (3921739871234,3927096941286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6986872121049,6998426169795), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7149965328527,7161027578276)⟩,⟨powerIntervalFromScaled (310001054578876577/1000000000000000000:ℚ) (1802532724364,1807042301900), powerIntervalFromScaled (42329358744989613/125000000000000000:ℚ) (2051232362441,2055976579366)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5800544823974,5815121493827), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5918849744395,5933171648061)⟩,⟨powerIntervalFromScaled (221473832645771109/500000000000000000:ℚ) (3038272228969,3043555183650), powerIntervalFromScaled (46678654605103707/100000000000000000:ℚ) (3280442062123,3285778608592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5237166412568,5252799943539), powerIntervalFromScaled (6435622921/8565824000:ℚ) (5376907078918,5392303361366)⟩,⟨powerIntervalFromScaled (248517246980521109/500000000000000000:ℚ) (3596041853691,3601409351712), powerIntervalFromScaled (52312438719163707/100000000000000000:ℚ) (3875515589069,3880876620193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7149965328527,7161027578276), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7315089402129,7325636317230)⟩,⟨powerIntervalFromScaled (151850599187321109/500000000000000000:ℚ) (1749195721294,1753648673818), powerIntervalFromScaled (33184449559573707/100000000000000000:ℚ) (1991338496911,1996030445217)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5918849744395,5933171648061), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6038443537743,6052496848330)⟩,⟨powerIntervalFromScaled (440603491733672819/1000000000000000000:ℚ) (3014777821456,3020054113123), powerIntervalFromScaled (46390641101646269/100000000000000000:ℚ) (3250872914760,3256204355332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435622921/8565824000:ℚ) (5376907078918,5392303361366), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5518633770428,5533772368186)⟩,⟨powerIntervalFromScaled (492475939748072819/1000000000000000000:ℚ) (3547894309613,3553259789198), powerIntervalFromScaled (51810067756416269/100000000000000000:ℚ) (3821188778470,3826553436556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7315089402129,7325636317230), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7482247977693,7492255768789)⟩,⟨powerIntervalFromScaled (296627599687772819/1000000000000000000:ℚ) (1689915760478,1694302989118), powerIntervalFromScaled (32428244524306269/100000000000000000:ℚ) (1925303079215,1929934347911)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6038443537743,6052496848330), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733)⟩,⟨powerIntervalFromScaled (85075108819607291/200000000000000000:ℚ) (2863570913331,2868797839045), powerIntervalFromScaled (468163040789930903/1000000000000000000:ℚ) (3294603851314,3299942705295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5518633770428,5533772368186), powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387)⟩,⟨powerIntervalFromScaled (94522262666527291/200000000000000000:ℚ) (3340500749218,3345846473386), powerIntervalFromScaled (520144017521430903/1000000000000000000:ℚ) (3843256338553,3848619658301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7482247977693,7492255768789), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7822683021414,7831540190783)⟩,⟨powerIntervalFromScaled (54343903018607291/200000000000000000:ℚ) (1486413818387,1490551617747), powerIntervalFromScaled (323782596794930903/1000000000000000000:ℚ) (1920963053359,1925590219461)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6529747641053,6542585535477)⟩,⟨powerIntervalFromScaled (83394308162188469/200000000000000000:ℚ) (2781184206540,2786379370134), powerIntervalFromScaled (457864282878270461/1000000000000000000:ℚ) (3189117013795,3194436521103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6105481237313,6119379212143)⟩,⟨powerIntervalFromScaled (91858434628868469/200000000000000000:ℚ) (3203677473274,3208999950048), powerIntervalFromScaled (505208724497370461/1000000000000000000:ℚ) (3682890649055,3688259418933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7822683021414,7831540190783), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8171298927978,8178907319193)⟩,⟨powerIntervalFromScaled (50667872487868469/200000000000000000:ℚ) (1341649570817,1345585437767), powerIntervalFromScaled (303746562109270461/1000000000000000000:ℚ) (1749577972662,1754031339364)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6529747641053,6542585535477), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6783184771441,6795328413342)⟩,⟨powerIntervalFromScaled (405843795785163691/1000000000000000000:ℚ) (2673274725231,2678422883499), powerIntervalFromScaled (5561109030671213/12500000000000000:ℚ) (3057770041791,3063058324732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6105481237313,6119379212143), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6410924621700,6424072551195)⟩,⟨powerIntervalFromScaled (442969381999863691/1000000000000000000:ℚ) (3038490153704,3043773168945), powerIntervalFromScaled (6091442035346213/12500000000000000:ℚ) (3493636716402,3498998778733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8171298927978,8178907319193), powerIntervalFromScaled (397992053/428291200:ℚ) (8528123690029,8534383181330)⟩,⟨powerIntervalFromScaled (231938318986363691/1000000000000000000:ℚ) (1179134862137,1182816675103), powerIntervalFromScaled (3509169922014963/12500000000000000:ℚ) (1559104119893,1563335415661)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6783184771441,6795328413342), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7305706806562,7316283466267)⟩,⟨powerIntervalFromScaled (73146329744246097/200000000000000000:ℚ) (2295741477394,2300673341794), powerIntervalFromScaled (109249563444627149/250000000000000000:ℚ) (2978757294981,2984022851852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6410924621700,6424072551195), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7046004444368,7057382182758)⟩,⟨powerIntervalFromScaled (78324355414426097/200000000000000000:ℚ) (2537343452144,2542423318877), powerIntervalFromScaled (118556067188152149/250000000000000000:ℚ) (3357192654418,3362540648408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8528123690029,8534383181330), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9266509475062,9269763074525)⟩,⟨powerIntervalFromScaled (34076737579086097/200000000000000000:ℚ) (750944170652,753784799712), powerIntervalFromScaled (65626090479927149/250000000000000000:ℚ) (1413247573577,1417286019729)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7305706806562,7316283466267), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (198559659672012769/500000000000000000:ℚ) (2589621549434,2594728907734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7046004444368,7057382182758), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (211544777781712769/500000000000000000:ℚ) (2841085457959,2846304062324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9266509475062,9269763074525), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (30759739890827943/1000000000000000000:ℚ) (61372615273,61830174723), powerIntervalFromScaled (100519526247012769/500000000000000000:ℚ) (956588315304,959867974474)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (195886748063/5000000000000:ℚ) (87430385071,88036771674), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (390421959949/1250000000000:ℚ) (1822443016273,1826973137210)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11549075770760,11556778808885)⟩,⟨powerIntervalFromScaled (27694724547269097/1000000000000000000:ℚ) (52636205418,53040507660), powerIntervalFromScaled (65513935194278891/500000000000000000:ℚ) (511370602273,513592692219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893), powerIntervalFromScaled (473147337/428291200:ℚ) (12400398953115,12412756337244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32645602237478891/500000000000000000:ℚ) (184576451227,185654193584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15344509812859,15374957107434)⟩,⟨powerIntervalFromScaled (109247252660371109/500000000000000000:ℚ) (1080502922049,1084014844456), powerIntervalFromScaled (354123105307630903/1000000000000000000:ℚ) (2189925729052,2194781303065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11549075770760,11556778808885), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12238710874623,12250162758702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (108331719305217087/1000000000000000000:ℚ) (387153549160,388993697315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12400398953115,12412756337244), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13296008388382,13313555839747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14162208254939613/125000000000000000:ℚ) (413390315584,415315451836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15344509812859,15374957107434), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16346905110845,16384140712647)⟩,⟨powerIntervalFromScaled (271211684904682913/1000000000000000000:ℚ) (1482351417693,1486483841023), powerIntervalFromScaled (52544519166189613/125000000000000000:ℚ) (2814272906689,2819481248802)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12238710874623,12250162758702), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12591594469145,12605035259624)⟩,⟨powerIntervalFromScaled (282552420008281/200000000000000000:ℚ) (677105827,686652167), powerIntervalFromScaled (32475756685250621/500000000000000000:ℚ) (183173265111,184244864673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13296008388382,13313555839747), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13756411232818,13776737314347)⟩,⟨powerIntervalFromScaled (20389119002699379/500000000000000000:ℚ) (92706096979,93341098204), powerIntervalFromScaled (23151488674451719/200000000000000000:ℚ) (426586161350,428553111652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16346905110845,16384140712647), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16860896151953,16901724832785)⟩,⟨powerIntervalFromScaled (172933955125849379/500000000000000000:ℚ) (2115645030712,2120442612739), powerIntervalFromScaled (85651239043211719/200000000000000000:ℚ) (2891985337751,2897222410832)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12591594469145,12605035259624), powerIntervalFromScaled (567930197/503872000:ℚ) (12949870591450,12965377788451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (57635257545490799/1000000000000000000:ℚ) (153791662906,154730820030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13756411232818,13776737314347), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14225241221572,14248470547975)⟩,⟨powerIntervalFromScaled (58846418821809201/1000000000000000000:ℚ) (158542602203,159503694688), powerIntervalFromScaled (137469397056564319/1000000000000000000:ℚ) (548564042686,550891344046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16860896151953,16901724832785), powerIntervalFromScaled (331943657/256974720:ℚ) (17383442330073,17427998780288)⟩,⟨powerIntervalFromScaled (369294910735309201/1000000000000000000:ℚ) (2328537273941,2333491322669), powerIntervalFromScaled (455422220287864319/1000000000000000000:ℚ) (3164263558653,3169577773077)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12949870591450,12965377788451), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13131034361191,13147604097207)⟩,⟨powerIntervalFromScaled (59681322628177/125000000000000000:ℚ) (138482624,140760468), powerIntervalFromScaled (7339695087649533/200000000000000000:ℚ) (79457192982,80019438337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14225241221572,14248470547975), powerIntervalFromScaled (10161559929/8565824000:ℚ) (14462822951478,14487551144032)⟩,⟨powerIntervalFromScaled (18167717514790467/200000000000000000:ℚ) (299218290976,300753463121), powerIntervalFromScaled (16689656762684323/125000000000000000:ℚ) (525646276267,527909201441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17383442330073,17427998780288), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17647929655707,17694400979977)⟩,⟨powerIntervalFromScaled (81331739684810467/200000000000000000:ℚ) (2681131159405,2686282951397), powerIntervalFromScaled (56775279711996823/125000000000000000:ℚ) (3151870574810,3157182043726)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13131034361191,13147604097207), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13313550460452,13331202437374)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8520171624574217/250000000000000000:ℚ) (71304024812,71819916178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10161559929/8565824000:ℚ) (14462822951478,14487551144032), powerIntervalFromScaled (614351017/513949440:ℚ) (14702519301224,14728778127221)⟩,⟨powerIntervalFromScaled (24774543132600783/250000000000000000:ℚ) (339845264298,341525460949), powerIntervalFromScaled (7140035316666559/50000000000000000:ℚ) (579965041618,582378285891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17647929655707,17694400979977), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17914563009245,17962983454837)⟩,⟨powerIntervalFromScaled (104402210738325783/250000000000000000:ℚ) (2787405141105,2792602825996), powerIntervalFromScaled (23311061954746559/50000000000000000:ℚ) (3274631610230,3279967184171)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13313550460452,13331202437374), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13497420272720,13516174300368)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31938728637845261/1000000000000000000:ℚ) (64844340897,65322541518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14702519301224,14728778127221), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14944332847134,14972154276115)⟩,⟨powerIntervalFromScaled (106958155439354739/1000000000000000000:ℚ) (379993263489,381809772816), powerIntervalFromScaled (75844048008495103/500000000000000000:ℚ) (633522990190,636077150805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17914563009245,17962983454837), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18183344775785,18233748779564)⟩,⟨powerIntervalFromScaled (428162526241454739/1000000000000000000:ℚ) (2891060001577,2896296750639), powerIntervalFromScaled (238923773180945103/500000000000000000:ℚ) (3394784513792,3400137177299)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13497420272720,13516174300368), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30275678286811849/1000000000000000000:ℚ) (59964829715,60413937952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14944332847134,14972154276115), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (114415579154588151/1000000000000000000:ℚ) (419371260327,421315423764), powerIntervalFromScaled (160176167303217433/1000000000000000000:ℚ) (686050655455,688736580457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18183344775785,18233748779564), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (438316772019688151/1000000000000000000:ℚ) (2991914933356,2997184484708), powerIntervalFromScaled (489077883528617433/1000000000000000000:ℚ) (3512137853095,3517501217794)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (65/128:ℚ) (2298139301019,2313765365659)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13775766211233,13796210693301)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20346489110399771/1000000000000000000:ℚ) (33526078551,33805825470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (12519891403/10278988800:ℚ) (15311028504326,15341254220446)⟩,⟨powerIntervalFromScaled (130215608397800229/1000000000000000000:ℚ) (506739576605,508948295180), powerIntervalFromScaled (31170134252715673/200000000000000000:ℚ) (659117275041,661736402498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18590550883405,18643995206068)⟩,⟨powerIntervalFromScaled (456816726140300229/1000000000000000000:ℚ) (3178448242341,3183765512325), powerIntervalFromScaled (97224953965155673/200000000000000000:ℚ) (3481156603743,3486517706892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2298139301019,2313765365659), powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056)⟩ ![
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13775766211233,13796210693301), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13869226533384,13890244521270)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (77275089498969/3906250000000000:ℚ) (32175105749,32445526012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12519891403/10278988800:ℚ) (15311028504326,15341254220446), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15434321751199,15465365098400)⟩,⟨powerIntervalFromScaled (4179493949923873/31250000000000000:ℚ) (526951630842,529218261423), powerIntervalFromScaled (159687639003388389/1000000000000000000:ℚ) (682991690835,685670108260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18590550883405,18643995206068), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18727363019331,18781838203877)⟩,⟨powerIntervalFromScaled (3607000346136437/7812500000000000:ℚ) (3228237544259,3233564811327), powerIntervalFromScaled (491334949551088389/1000000000000000000:ℚ) (3535875323686,3541240151287)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056), powerIntervalFromScaled (67/128:ℚ) (2454351089635,2470290563616)⟩ ![
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13869226533384,13890244521270), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13963026310522,13984622836919)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (604360725937897/31250000000000000:ℚ) (31126785567,31389911355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15434321751199,15465365098400), powerIntervalFromScaled (21021733047/17131648000:ℚ) (15558146205294,15590015326065)⟩,⟨powerIntervalFromScaled (2143280914866989/15625000000000000:ℚ) (546816957129,549139400969), powerIntervalFromScaled (163422807601703589/1000000000000000000:ℚ) (706489267895,709224847690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18727363019331,18781838203877), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18864714026980,18920228823467)⟩,⟨powerIntervalFromScaled (7288657896323239/15625000000000000:ℚ) (3277230268339,3282566279090), powerIntervalFromScaled (496444157341903589/1000000000000000000:ℚ) (3589795136867,3595162426358)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2454351089635,2470290563616), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13963026310522,13984622836919), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14057165712175,14079345823047)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19018206745152079/1000000000000000000:ℚ) (30373078106,30630927466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21021733047/17131648000:ℚ) (15558146205294,15590015326065), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15682502181128,15715205242743)⟩,⟨powerIntervalFromScaled (140493782732047921/1000000000000000000:ℚ) (566309587371,568685771028), powerIntervalFromScaled (33411161249450137/200000000000000000:ℚ) (729583942051,732374590426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18864714026980,18920228823467), powerIntervalFromScaled (1017399767/755808000:ℚ) (19002604198121,19059167379882)⟩,⟨powerIntervalFromScaled (471150564900647921/1000000000000000000:ℚ) (3325406719008,3330750285914), powerIntervalFromScaled (100290403992230137/200000000000000000:ℚ) (3642895330031,3648263889531)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (69/128:ℚ) (2616115372510,2632331019542)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14057165712175,14079345823047), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14151644907430,14174413661978)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9409382762615899/500000000000000000:ℚ) (29908231176,30162812663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15682502181128,15715205242743), powerIntervalFromScaled (63530941267/51394944000:ℚ) (15807389992241,15840935186697)⟩,⟨powerIntervalFromScaled (71857440685034101/500000000000000000:ℚ) (585404761231,587832637215), powerIntervalFromScaled (6823450763355971/40000000000000000:ℚ) (752250737303,755094394508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19002604198121,19059167379882), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19141033823695,19198654187280)⟩,⟨powerIntervalFromScaled (237862541534684101/500000000000000000:ℚ) (3372747677015,3378097677260), powerIntervalFromScaled (20254326765687971/40000000000000000:ℚ) (3695155660251,3700524367420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2616115372510,2632331019542), powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455)⟩ ![
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14151644907430,14174413661978), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14246464064930,14269826535568)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3748313430386979/200000000000000000:ℚ) (29728911403,29982229445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63530941267/51394944000:ℚ) (15807389992241,15840935186697), powerIntervalFromScaled (125027083/100774400:ℚ) (15932809951208,15967205495158)⟩,⟨powerIntervalFromScaled (29366588265833021/200000000000000000:ℚ) (604078858803,606556405994), powerIntervalFromScaled (17401383507321981/100000000000000000:ℚ) (774465711124,777360351502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19141033823695,19198654187280), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19280003193821,19338689558946)⟩,⟨powerIntervalFromScaled (96039464894913021/200000000000000000:ℚ) (3419234390681,3424589764977), powerIntervalFromScaled (51116224145201981/100000000000000000:ℚ) (3746556346451,3751924147334)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455), powerIntervalFromScaled (71/128:ℚ) (2783459986991,2799912753797)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14246464064930,14269826535568), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14341623352883,14365584625205)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18786954839933893/1000000000000000000:ℚ) (29834298584,30088359350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15932809951208,15967205495158), powerIntervalFromScaled (63996683393/51394944000:ℚ) (16058762369641,16094016504334)⟩,⟨powerIntervalFromScaled (149847633787866107/1000000000000000000:ℚ) (622309340872,624834564733), powerIntervalFromScaled (35467629572891757/200000000000000000:ℚ) (796205905465,799149537357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19280003193821,19338689558946), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19419512597803,19479273807294)⟩,⟨powerIntervalFromScaled (484566958049166107/1000000000000000000:ℚ) (3464848567698,3470208319082), powerIntervalFromScaled (103172775632091757/200000000000000000:ℚ) (3797078061436,3802443969287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2783459986991,2799912753797), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14341623352883,14365584625205), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14437122939059,14461688111816)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9477633776071437/500000000000000000:ℚ) (30226137874,30482955381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63996683393/51394944000:ℚ) (16058762369641,16094016504334), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16185247558200,16221368549413)⟩,⟨powerIntervalFromScaled (76379317061828563/500000000000000000:ℚ) (640074695707,642645628315), powerIntervalFromScaled (180558855668311921/1000000000000000000:ℚ) (817449302754,820439968257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19419512597803,19479273807294), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19559562324133,19620407243870)⟩,⟨powerIntervalFromScaled (244416828469928563/500000000000000000:ℚ) (3509572367409,3514935560018), powerIntervalFromScaled (520462725114011921/1000000000000000000:ℚ) (3846701924385,3852065018463)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (73/128:ℚ) (2956412108409,2973061160569)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14437122939059,14461688111816), powerIntervalFromScaled (14377899169/12092928000:ℚ) (14532962990796,14558137175863)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19246840110305561/1000000000000000000:ℚ) (30908747076,31170349241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16185247558200,16221368549413), powerIntervalFromScaled (21487475173/17131648000:ℚ) (16312265826594,16349261964577)⟩,⟨powerIntervalFromScaled (155565621803794439/1000000000000000000:ℚ) (657354391588,659969091511), powerIntervalFromScaled (183675611136759183/1000000000000000000:ℚ) (838174786293,841210560895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19559562324133,19620407243870), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19700152660496,19762090179360)⟩,⟨powerIntervalFromScaled (492997098397094439/1000000000000000000:ℚ) (3553388393553,3558754151384), powerIntervalFromScaled (524958432615059183/1000000000000000000:ℚ) (3895409493787,3900768918141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2956412108409,2973061160569), powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564)⟩ ![
    ⟨⟨powerIntervalFromScaled (14377899169/12092928000:ℚ) (14532962990796,14558137175863), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14629143675002,14654931997350)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4915500825155929/250000000000000000:ℚ) (31888979305,32157413675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21487475173/17131648000:ℚ) (16312265826594,16349261964577), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16439817483593,16477697082998)⟩,⟨powerIntervalFromScaled (39567070069794071/250000000000000000:ℚ) (674128834329,676785386357), powerIntervalFromScaled (186688071246625479/1000000000000000000:ℚ) (858362104550,861441096657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19700152660496,19762090179360), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19841283893776,19904322923596)⟩,⟨powerIntervalFromScaled (124264240917344071/250000000000000000:ℚ) (3596279687460,3601647193108), powerIntervalFromScaled (529350655306425479/1000000000000000000:ℚ) (3943182760803,3948537723036)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564), powerIntervalFromScaled (75/128:ℚ) (3134998283829,3151801039970)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14629143675002,14654931997350), powerIntervalFromScaled (49183886951/41115955200:ℚ) (14725665158156,14752072755826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2020108397617693/100000000000000000:ℚ) (33176144348,33453483245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16439817483593,16477697082998), powerIntervalFromScaled (12985633529/10278988800:ℚ) (16567902837030,16606674236854)⟩,⟨powerIntervalFromScaled (16086629688292307/100000000000000000:ℚ) (690379329216,693075843974), powerIntervalFromScaled (3791917943790787/20000000000000000:ℚ) (877991838926,881112189282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19841283893776,19904322923596), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19982956310061,20047105785560)⟩,⟨powerIntervalFromScaled (50101293790122307/100000000000000000:ℚ) (3638229721650,3643598215035), powerIntervalFromScaled (10672781041202787/20000000000000000:ℚ) (3990004143018,3995353913028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3134998283829,3151801039970), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (49183886951/41115955200:ℚ) (14725665158156,14752072755826), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14822527606310,14849559630384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5216101288704721/250000000000000000:ℚ) (34781894473,35070239344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12985633529/10278988800:ℚ) (16567902837030,16606674236854), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16696522193808,16736193757332)⟩,⟨powerIntervalFromScaled (40839840683145279/250000000000000000:ℚ) (706088046849,708822660294), powerIntervalFromScaled (192398754264087499/1000000000000000000:ℚ) (897045374592,900205255617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19982956310061,20047105785560), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20125170194646,20190439073387)⟩,⟨powerIntervalFromScaled (126216177508920279/250000000000000000:ℚ) (3679222393831,3684591170901), powerIntervalFromScaled (537823285869587499/1000000000000000000:ℚ) (4035856478548,4041200387264)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14822527606310,14849559630384), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15017276059719,15045572441871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16142700179150669/500000000000000000:ℚ) (65876612358,66360897087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16696522193808,16736193757332), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16955364140394,16996861217982)⟩,⟨powerIntervalFromScaled (77557029195749331/500000000000000000:ℚ) (654564765773,657172445335), powerIntervalFromScaled (52039209027007789/250000000000000000:ℚ) (1006539463460,1009915412107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20125170194646,20190439073387), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20411223505970,20478758154980)⟩,⟨powerIntervalFromScaled (248989429237649331/500000000000000000:ℚ) (3606041902073,3611409700986), powerIntervalFromScaled (139086632451957789/250000000000000000:ℚ) (4240818909471,4246127450309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15017276059719,15045572441871), powerIntervalFromScaled (1040238779/856582400:ℚ) (15213390355227,15242971855583)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3455505973965791/100000000000000000:ℚ) (72760666797,73284935809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16955364140394,16996861217982), powerIntervalFromScaled (826156537/642436800:ℚ) (17216345760225,17259702094864)⟩,⟨powerIntervalFromScaled (15925374832784209/100000000000000000:ℚ) (680278474678,682950216334), powerIntervalFromScaled (213343452663183147/1000000000000000000:ℚ) (1043440989188,1046885734891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20411223505970,20478758154980), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20699446094457,20769282616759)⟩,⟨powerIntervalFromScaled (50483968488544209/100000000000000000:ℚ) (3678955593682,3684324371068), powerIntervalFromScaled (564301504852683147/1000000000000000000:ℚ) (4329822582694,4335111225159)⟩⟩])

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15213390355227,15242971855583), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15410871806168,15441759288190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7465597309212331/200000000000000000:ℚ) (81459071602,82032505693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17216345760225,17259702094864), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17479469475692,17524719002450)⟩,⟨powerIntervalFromScaled (32593510790747669/200000000000000000:ℚ) (703611873564,706340515707), powerIntervalFromScaled (4362102579557139/20000000000000000:ℚ) (1077687074945,1081193959490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20699446094457,20769282616759), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20989840214451,21062014893905)⟩,⟨powerIntervalFromScaled (102255517475387669/200000000000000000:ℚ) (3747793238432,3753161004778), powerIntervalFromScaled (11436694362467139/20000000000000000:ℚ) (4414644735265,4419911930838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15410871806168,15441759288190), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15609721719285,15641936149337)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20303291299315223/500000000000000000:ℚ) (92135739752,92767669131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17479469475692,17524719002450), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17744737694889,17791914539962)⟩,⟨powerIntervalFromScaled (83126592176884777/500000000000000000:ℚ) (724461532049,727240059622), powerIntervalFromScaled (111219676622029763/500000000000000000:ℚ) (1109161490708,1112724081473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20989840214451,21062014893905), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21282408108074,21356957408555)⟩,⟨powerIntervalFromScaled (258645129114834777/500000000000000000:ℚ) (3812447597050,3817812733938), powerIntervalFromScaled (289471820051679763/500000000000000000:ℚ) (4495165435957,4500410073006)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15609721719285,15641936149337), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15809941394804,15843503841720)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (44393198990214853/1000000000000000000:ℚ) (104972140587,105672008728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17744737694889,17791914539962), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18012152811794,18061291291573)⟩,⟨powerIntervalFromScaled (169108398570185147/1000000000000000000:ℚ) (742735599437,745557127776), powerIntervalFromScaled (113171834544223427/500000000000000000:ℚ) (1137758256821,1141370328284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21282408108074,21356957408555), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21577152005374,21654112569959)⟩,⟨powerIntervalFromScaled (522875439888685147/1000000000000000000:ℚ) (3872817741360,3878178978930), powerIntervalFromScaled (292812898463523427/500000000000000000:ℚ) (4571270891234,4576492273002)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15809941394804,15843503841720), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16011532126504,16046463761165)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48690138308117887/1000000000000000000:ℚ) (120164119433,120941433899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18012152811794,18061291291573), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18281717206454,18332851826589)⟩,⟨powerIntervalFromScaled (171531003390882113/1000000000000000000:ℚ) (758353372652,761211129700), powerIntervalFromScaled (229815673073970927/1000000000000000000:ℚ) (1163381279683,1167036793668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21577152005374,21654112569959), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21874074124461,21953482774622)⟩,⟨powerIntervalFromScaled (528030922748882113/1000000000000000000:ℚ) (3928808951013,3934165345024), powerIntervalFromScaled (591878767877270927/1000000000000000000:ℚ) (4642853340080,4648051162240)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16011532126504,16046463761165), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16418831901732,16456565830608)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39560136700537539/500000000000000000:ℚ) (244475771473,245802499678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18281717206454,18332851826589), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18827303280614,18882534450888)⟩,⟨powerIntervalFromScaled (73949117296962461/500000000000000000:ℚ) (610501304832,612995738664), powerIntervalFromScaled (260446587494237637/1000000000000000000:ℚ) (1397069644417,1401085385382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21874074124461,21953482774622), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22474461841609,22558877836937)⟩,⟨powerIntervalFromScaled (253566963197312461/500000000000000000:ℚ) (3703440574934,3708809206135), powerIntervalFromScaled (628080926099137637/1000000000000000000:ℚ) (5064123759082,5069151117106)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16418831901732,16456565830608), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18319350302427779/200000000000000000:ℚ) (302878882114,304427436975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18827303280614,18882534450888), powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112)⟩,⟨powerIntervalFromScaled (29850077275212221/200000000000000000:ℚ) (618684049813,621199855691), powerIntervalFromScaled (2125173062192221/8000000000000000:ℚ) (1438065062824,1442137814893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22474461841609,22558877836937), powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295)⟩,⟨powerIntervalFromScaled (102793248495112221/200000000000000000:ℚ) (3776661134922,3782027926557), powerIntervalFromScaled (5110916135138621/8000000000000000:ℚ) (5191827257966,5196792647224)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17249940352951,17293537364585)⟩,⟨powerIntervalFromScaled (477192110760489/200000000000000000:ℚ) (1457533252,1476430978), powerIntervalFromScaled (26539601356073693/250000000000000000:ℚ) (375843759126,377646479244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112), powerIntervalFromScaled (1179165737/856582400:ℚ) (19944369978005,20008216543337)⟩,⟨powerIntervalFromScaled (37207484064651307/250000000000000000:ℚ) (616135941847,618645109531), powerIntervalFromScaled (53816391464279511/200000000000000000:ℚ) (1465352984401,1469462735783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23701472241608,23796352546822)⟩,⟨powerIntervalFromScaled (129759336196201307/250000000000000000:ℚ) (3831299557966,3836663625863), powerIntervalFromScaled (129579111533979511/200000000000000000:ℚ) (5299547626926,5304457179588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17249940352951,17293537364585), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17673769182317,17720428579012)⟩,⟨powerIntervalFromScaled (782369231128451/50000000000000000:ℚ) (22831537816,23034949714), powerIntervalFromScaled (122821494442698481/1000000000000000000:ℚ) (465202612205,467288561605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19944369978005,20008216543337), powerIntervalFromScaled (527069327/377904000:ℚ) (20515887507074,20584255866949)⟩,⟨powerIntervalFromScaled (146621468062701519/1000000000000000000:ℚ) (602806486831,605280676738), powerIntervalFromScaled (13536767208556549/50000000000000000:ℚ) (1478544117067,1482671487199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23701472241608,23796352546822), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24328129404507,24428469460340)⟩,⟨powerIntervalFromScaled (522331694423001519/1000000000000000000:ℚ) (3866927226984,3872288905787), powerIntervalFromScaled (32757835175511549/50000000000000000:ℚ) (5386663093099,5391525152414)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17673769182317,17720428579012), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18538025718298,18591075516330)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20545009793616589/100000000000000000:ℚ) (987449397605,990788984510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20515887507074,20584255866949), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21684981669139,21762829083983)⟩,⟨powerIntervalFromScaled (7876173453953411/100000000000000000:ℚ) (242856717080,244177025002), powerIntervalFromScaled (10311284107244321/31250000000000000:ℚ) (1974825883951,1979502962823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24328129404507,24428469460340), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25607832543378,25719554167237)⟩,⟨powerIntervalFromScaled (45998592428283411/100000000000000000:ℚ) (3210759353310,3216083239448), powerIntervalFromScaled (22676049992413071/31250000000000000:ℚ) (6255106256961,6259387623362)⟩⟩])

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18538025718298,18591075516330), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19424479242741,19484278803933)⟩,⟨powerIntervalFromScaled (1163568283906413/50000000000000000:ℚ) (40805704920,41134405129), powerIntervalFromScaled (127419634250657473/500000000000000000:ℚ) (1353286220956,1357239131970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21684981669139,21762829083983), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22888940016476,22976856649767)⟩,⟨powerIntervalFromScaled (29928163291392527/500000000000000000:ℚ) (162538897874,163518279699), powerIntervalFromScaled (16299320945263587/50000000000000000:ℚ) (1940121410839,1944766579767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25607832543378,25719554167237), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26922831978330,27046560292003)⟩,⟨powerIntervalFromScaled (226070707003342527/500000000000000000:ℚ) (3130971044271,3136277722012), powerIntervalFromScaled (36647839156443587/50000000000000000:ℚ) (6347674520184,6351883165937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19424479242741,19484278803933), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (156466037863062769/500000000000000000:ℚ) (1827520070977,1832055379462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22888940016476,22976856649767), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (16757000823687231/500000000000000000:ℚ) (69576195702,70082093065), powerIntervalFromScaled (78660003658122973/250000000000000000:ℚ) (1842130586559,1846680708843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26922831978330,27046560292003), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (218451598916387231/500000000000000000:ℚ) (2977809430679,2983074696523), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T23Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T23Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T23Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T23Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T23Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T23Pack4Fast.wy smallRowParametersB6T23Pack4Fast.wz smallRowParametersB6T23Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7552168273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5519400273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-4359/20000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7871870273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4919742273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-19299/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8096248273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3789384273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-2609/31250:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8549112273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3214488273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-31473/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB6T20Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB6T21Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB6T22Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB6T23Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
