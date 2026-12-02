-- Prove2me | solution 1 for Hlawka310.small_row_band_5_packet_0_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:52:10.127413+00:00
-- url     : https://prove2.me/submissions/44374534-28f4-4f48-ab8d-a2f54fc44101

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

def smallRowParametersB5T0Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4502090273129/8000000000000:ℚ),(4167226273129/8000000000000:ℚ),(18957/62500:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20742336927,21344188104), powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131008619281349853/250000000000000000:ℚ) (3879980685135,3885383312537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (542671110640,550041336552)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503), powerIntervalFromScaled (1066432811/3212184000:ℚ) (923947854938,934191971666)⟩,⟨powerIntervalFromScaled (426735602895194543/1000000000000000000:ℚ) (2871704517399,2876975319139), powerIntervalFromScaled (687423437443080397/1000000000000000000:ℚ) (5774504493139,5779166822443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085)⟩,⟨powerIntervalFromScaled (403738452953294543/1000000000000000000:ℚ) (2647834676814,2653011035501), powerIntervalFromScaled (671089432279380397/1000000000000000000:ℚ) (5574592731055,5579382561776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (542671110640,550041336552), powerIntervalFromScaled (1557/4000:ℚ) (1302848213760,1315199198911)⟩,⟨powerIntervalFromScaled (388634880170694543/1000000000000000000:ℚ) (2503980684081,2509081802574), powerIntervalFromScaled (664830223224780397/1000000000000000000:ℚ) (5498581163709,5503416730697)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (923947854938,934191971666), powerIntervalFromScaled (79676453/200761500:ℚ) (1358573221698,1371186581366)⟩,⟨powerIntervalFromScaled (58005375573981787/100000000000000000:ℚ) (4502497418282,4507780910799), powerIntervalFromScaled (709867611666095433/1000000000000000000:ℚ) (6052816805037,6057284775037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500)⟩,⟨powerIntervalFromScaled (55501023702641787/100000000000000000:ℚ) (4220571123681,4225925378928), powerIntervalFromScaled (687004724228595433/1000000000000000000:ℚ) (5769351997655,5774017742322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1302848213760,1315199198911), powerIntervalFromScaled (3633/8000:ℚ) (1817602399991,1832007019496)⟩,⟨powerIntervalFromScaled (53397171192681787/100000000000000000:ℚ) (3988251640696,3993643478914), powerIntervalFromScaled (671977575783895433/1000000000000000000:ℚ) (5585405118390,5590188319119)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1358573221698,1371186581366), powerIntervalFromScaled (2758036933/6424368000:ℚ) (1609839137310,1623509315066)⟩,⟨powerIntervalFromScaled (319016837510929061/500000000000000000:ℚ) (5176940613135,5181952365342), powerIntervalFromScaled (176050460008296557/250000000000000000:ℚ) (5982168245758,5986687368155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1866360244605,1880920742972)⟩,⟨powerIntervalFromScaled (306146266115629061/500000000000000000:ℚ) (4873826983402,4878977920502), powerIntervalFromScaled (169815820953846557/250000000000000000:ℚ) (5674352941009,5679080438942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1817602399991,1832007019496), powerIntervalFromScaled (1557/3200:ℚ) (2109693913711,2124946810147)⟩,⟨powerIntervalFromScaled (293944962756879061/500000000000000000:ℚ) (4591893851672,4597149409534), powerIntervalFromScaled (164574730550971557/250000000000000000:ℚ) (5419619446673,5424500890242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/6424368000:ℚ) (1609839137310,1623509315066), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (648359359986720279/1000000000000000000:ℚ) (5300151003026,5305098636722), powerIntervalFromScaled (357189190355263229/500000000000000000:ℚ) (6109251143657,6113677382145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1866360244605,1880920742972), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686)⟩,⟨powerIntervalFromScaled (622145269312320279/1000000000000000000:ℚ) (4989161077509,4994262228684), powerIntervalFromScaled (344363134990513229/500000000000000000:ℚ) (5790545897590,5795197550546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2109693913711,2124946810147), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (594110436115920279/1000000000000000000:ℚ) (4663254586023,4668486007254), powerIntervalFromScaled (332196451535213229/500000000000000000:ℚ) (5493282760278,5498121458026)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2181719625055,2197151755128)⟩,⟨powerIntervalFromScaled (653892040941581199/1000000000000000000:ℚ) (5366546691498,5371458022091), powerIntervalFromScaled (719782754383241439/1000000000000000000:ℚ) (6177083907353,6181458972962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547)⟩,⟨powerIntervalFromScaled (627434753999681199/1000000000000000000:ℚ) (5051430914644,5056503551871), powerIntervalFromScaled (693641431618441439/1000000000000000000:ℚ) (5851191879850,5855802581587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (8823/16000:ℚ) (2764598070602,2781102769980)⟩,⟨powerIntervalFromScaled (595496939456381199/1000000000000000000:ℚ) (4679207884932,4684433689906), powerIntervalFromScaled (665668096533841439/1000000000000000000:ℚ) (5508737044046,5513566589096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2181719625055,2197151755128), powerIntervalFromScaled (845802061/1606092000:ℚ) (2502858928417,2518960680366)⟩,⟨powerIntervalFromScaled (654630417377139571/1000000000000000000:ℚ) (5375427505885,5380333888903), powerIntervalFromScaled (180103333258711877/250000000000000000:ℚ) (6185014066079,6189383077540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199)⟩,⟨powerIntervalFromScaled (628164340093839571/1000000000000000000:ℚ) (5060039105562,5065107711981), powerIntervalFromScaled (173503142192361877/250000000000000000:ℚ) (5855779314275,5860386880667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2764598070602,2781102769980), powerIntervalFromScaled (4671/8000:ℚ) (3127886181549,3144761707655)⟩,⟨powerIntervalFromScaled (592050314648239571/1000000000000000000:ℚ) (4639582513229,4644822120216), powerIntervalFromScaled (165531372120036877/250000000000000000:ℚ) (5465837650716,5470692445127)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2502858928417,2518960680366), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2847790056681,2864398221345)⟩,⟨powerIntervalFromScaled (162643926451599551/250000000000000000:ℚ) (5326717052853,5331650306833), powerIntervalFromScaled (143254301265167413/200000000000000000:ℚ) (6132985564715,6137394023190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298)⟩,⟨powerIntervalFromScaled (156084884952774551/250000000000000000:ℚ) (5014963104644,5020052578546), powerIntervalFromScaled (137969210692447413/200000000000000000:ℚ) (5804344755513,5808987172418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3127886181549,3144761707655), powerIntervalFromScaled (9861/16000:ℚ) (3515362442354,3532418078055)⟩,⟨powerIntervalFromScaled (145943430033849551/250000000000000000:ℚ) (4544865871081,4550136446240), powerIntervalFromScaled (130753756202527413/200000000000000000:ℚ) (5365064638178,5369976792334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2847790056681,2864398221345), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969)⟩,⟨powerIntervalFromScaled (320865826113437971/500000000000000000:ℚ) (5220960638326,5225949971891), powerIntervalFromScaled (35368084897551061/50000000000000000:ℚ) (6021537185154,6026027953100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496)⟩,⟨powerIntervalFromScaled (307984043087087971/500000000000000000:ℚ) (4916752077895,4921884949081), powerIntervalFromScaled (34057545595886061/50000000000000000:ℚ) (5697470776683,5702183460664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3515362442354,3532418078055), powerIntervalFromScaled (519/800:ℚ) (3927237093002,3944267375089)⟩,⟨powerIntervalFromScaled (285336321957437971/500000000000000000:ℚ) (4396212813025,4401526119447), powerIntervalFromScaled (32030222969186061/50000000000000000:ℚ) (5207530212576,5212526444034)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969), powerIntervalFromScaled (527096249/803046000:ℚ) (4027568404600,4044561376285)⟩,⟨powerIntervalFromScaled (586348517372206601/1000000000000000000:ℚ) (4574265141082,4579526411570), powerIntervalFromScaled (28583626188591221/40000000000000000:ℚ) (6111911002507,6116335255161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582)⟩,⟨powerIntervalFromScaled (562272857342506601/1000000000000000000:ℚ) (4301733026962,4307069668634), powerIntervalFromScaled (27553526650559221/40000000000000000:ℚ) (5791924303169,5796575035679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3927237093002,3944267375089), powerIntervalFromScaled (5709/8000:ℚ) (4824977816900,4841284673386)⟩,⟨powerIntervalFromScaled (506676187662106601/1000000000000000000:ℚ) (3693140587093,3698551317039), powerIntervalFromScaled (25741644831911221/40000000000000000:ℚ) (5242543282106,5247521424527)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (4027568404600,4044561376285), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (67485297267032743/125000000000000000:ℚ) (4053098236555,4058481536874), powerIntervalFromScaled (167118313474745163/250000000000000000:ℚ) (5542781681101,5547590839020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043)⟩,⟨powerIntervalFromScaled (64813388711832743/125000000000000000:ℚ) (3820168247723,3825574939218), powerIntervalFromScaled (161095991646220163/250000000000000000:ℚ) (5252606066402,5257578946371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4824977816900,4841284673386), powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193)⟩,⟨powerIntervalFromScaled (56434157072457743/125000000000000000:ℚ) (3118859165414,3124204479104), powerIntervalFromScaled (147183078167245163/250000000000000000:ℚ) (4601537121351,4606789512188)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (316996542456612769/500000000000000000:ℚ) (5128977687861,5134013240663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (306293168939362769/500000000000000000:ℚ) (4877253807684,4882403322870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (272713889580912769/500000000000000000:ℚ) (4114238501062,4119612354590)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (464434620531/1000000000000:ℚ) (3250916306238,3256289475242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4250113717011/10000000000000:ℚ) (2854720520889,2859985083365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (519/400:ℚ) (17505754676280,17551405968691)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6274505968691/10000000000000:ℚ) (5051617790990,5056690340940)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19676444026679,19738484639919)⟩,⟨powerIntervalFromScaled (324124961519806601/1000000000000000000:ℚ) (1919273587431,1923935363484), powerIntervalFromScaled (197424639587720163/250000000000000000:ℚ) (7075692447695,7079290690329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927)⟩,⟨powerIntervalFromScaled (284966362809706601/1000000000000000000:ℚ) (1589312235421,1593614338220), powerIntervalFromScaled (180872212087920163/250000000000000000:ℚ) (6223738008892,6228077243072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17505754676280,17551405968691), powerIntervalFromScaled (5709/4000:ℚ) (21486966716710,21563542625232)⟩,⟨powerIntervalFromScaled (486000122628706601/1000000000000000000:ℚ) (3474448329130,3479850836171), powerIntervalFromScaled (243051089220545163/250000000000000000:ℚ) (9595407126361,9595989588827)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19676444026679,19738484639919), powerIntervalFromScaled (28806689/20076150:ℚ) (21734405275670,21813024647611)⟩,⟨powerIntervalFromScaled (162319982652199551/250000000000000000:ℚ) (5311180228263,5316121915732), powerIntervalFromScaled (45903158419011061/50000000000000000:ℚ) (8822750331799,8824374617406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20926838709374,20998838422064)⟩,⟨powerIntervalFromScaled (145894682476849551/250000000000000000:ℚ) (4542641907184,4547913174867), powerIntervalFromScaled (41832227291276061/50000000000000000:ℚ) (7700404426227,7703362386842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21486966716710,21563542625232), powerIntervalFromScaled (11937/8000:ℚ) (23641835695690,23736640202283)⟩,⟨powerIntervalFromScaled (207583049902974551/250000000000000000:ℚ) (7615433229017,7618482790925), powerIntervalFromScaled (55521236192371061/50000000000000000:ℚ) (11655982909735,11658612141800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (28806689/20076150:ℚ) (21734405275670,21813024647611), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437)⟩,⟨powerIntervalFromScaled (791667744021381199/1000000000000000000:ℚ) (7101557777943,7105131070471), powerIntervalFromScaled (270783541071011877/250000000000000000:ℚ) (11239289398767,11241222288128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20926838709374,20998838422064), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500)⟩,⟨powerIntervalFromScaled (710911087391781199/1000000000000000000:ℚ) (6065856967803,6070315363380), powerIntervalFromScaled (246320020347586877/250000000000000000:ℚ) (9785076293481,9785388757864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23641835695690,23736640202283), powerIntervalFromScaled (1557/1000:ℚ) (25907202338765,26022163613133)⟩,⟨powerIntervalFromScaled (982410786023381199/1000000000000000000:ℚ) (9743355026668,9743727348747), powerIntervalFromScaled (321355414213411877/250000000000000000:ℚ) (14438753182432,14446561883137)⟩⟩])))

private theorem firstRLChecked : firstRL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26180611694846,26298070264946)⟩,⟨powerIntervalFromScaled (467613173524129061/500000000000000000:ℚ) (9065455540960,9066762878137), powerIntervalFromScaled (624894660468063229/500000000000000000:ℚ) (13856982409362,13863637238044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360)⟩,⟨powerIntervalFromScaled (419104986179579061/500000000000000000:ℚ) (7721523078904,7724458058855), powerIntervalFromScaled (567130927238763229/500000000000000000:ℚ) (12023850584785,12027112848615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25907202338765,26022163613133), powerIntervalFromScaled (519/320:ℚ) (28283774495453,28420881233992)⟩,⟨powerIntervalFromScaled (567862420202479061/500000000000000000:ℚ) (12046545749608,12049847616343), powerIntervalFromScaled (731035208920363229/500000000000000000:ℚ) (17431810595969,17446074686143)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26180611694846,26298070264946), powerIntervalFromScaled (2052018533/1284873600:ℚ) (27361498392458,27489895290676)⟩,⟨powerIntervalFromScaled (561359337092262349/500000000000000000:ℚ) (11845258221420,11848211056537), powerIntervalFromScaled (1295871926227495433/1000000000000000000:ℚ) (14610805389011,14618962022453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26124631158139,26241577311521)⟩,⟨powerIntervalFromScaled (504113923724312349/500000000000000000:ℚ) (10120599280920,10120777857100), powerIntervalFromScaled (1171040128311995433/1000000000000000000:ℚ) (12598474771525,12602758882238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28283774495453,28420881233992), powerIntervalFromScaled (26469/16000:ℚ) (29513977052566,29662920703721)⟩,⟨powerIntervalFromScaled (666517477122612349/500000000000000000:ℚ) (15227848433049,15237277214085), powerIntervalFromScaled (1513174467531995433/1000000000000000000:ℚ) (18330358178164,18346714767162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (2052018533/1284873600:ℚ) (27361498392458,27489895290676), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28570292997766,28710134541968)⟩,⟨powerIntervalFromScaled (119794225312221787/100000000000000000:ℚ) (13024132095254,13029198169072), powerIntervalFromScaled (1377582533226719423/1000000000000000000:ℚ) (15978055916357,15989080935903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26124631158139,26241577311521), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294)⟩,⟨powerIntervalFromScaled (107425552969031787/100000000000000000:ℚ) (11104762216884,11106475119651), powerIntervalFromScaled (1243132878759319423/1000000000000000000:ℚ) (13749144595532,13755589454134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29513977052566,29662920703721), powerIntervalFromScaled (6747/4000:ℚ) (30772235361370,30933534988542)⟩,⟨powerIntervalFromScaled (141319011913301787/100000000000000000:ℚ) (16585856495666,16598212975109), powerIntervalFromScaled (1599922577884119423/1000000000000000000:ℚ) (19887913835476,19908049838961)⟩⟩]))

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28570292997766,28710134541968), powerIntervalFromScaled (10676873539/6424368000:ℚ) (29807079815415,29958879584384)⟩,⟨powerIntervalFromScaled (1273419178432616649/1000000000000000000:ℚ) (14241943231436,14249357642908), powerIntervalFromScaled (1459605292727180397/1000000000000000000:ℚ) (17388829555843,17402995238757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060)⟩,⟨powerIntervalFromScaled (1140229154181016649/1000000000000000000:ℚ) (12116505720674,12119930063250), powerIntervalFromScaled (1315222966594780397/1000000000000000000:ℚ) (14931096123009,14939908397375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30772235361370,30933534988542), powerIntervalFromScaled (27507/16000:ℚ) (32058631263720,32232813010128)⟩,⟨powerIntervalFromScaled (1493613414793016649/1000000000000000000:ℚ) (17984734935927,18000278783090), powerIntervalFromScaled (1686998635301580397/1000000000000000000:ℚ) (21491188836128,21515403239366)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (29807079815415,29958879584384), powerIntervalFromScaled (1360657997/803046000:ℚ) (31071941735270,31236220464786)⟩,⟨powerIntervalFromScaled (337284808948305457/250000000000000000:ℚ) (15497735392148,15507732277841), powerIntervalFromScaled (1541928283263507861/1000000000000000000:ℚ) (18842170191064,18859747928334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408)⟩,⟨powerIntervalFromScaled (301534330114555457/250000000000000000:ℚ) (13154684571283,13159994621781), powerIntervalFromScaled (1387297206125707861/1000000000000000000:ℚ) (16143166645863,16154550039562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (32058631263720,32232813010128), powerIntervalFromScaled (14013/8000:ℚ) (33373245274281,33560842264979)⟩,⟨powerIntervalFromScaled (393573595155930457/250000000000000000:ℚ) (19423587145735,19442576962851), powerIntervalFromScaled (1774390463282807861/1000000000000000000:ℚ) (23139275010346,23167865825351)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31071941735270,31236220464786), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32364960283099,32542245765447)⟩,⟨powerIntervalFromScaled (712546404952052347/500000000000000000:ℚ) (16790623713461,16803436220421), powerIntervalFromScaled (81227014937826021/50000000000000000:ℚ) (20337187873182,20358448137411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575)⟩,⟨powerIntervalFromScaled (635984625541152347/500000000000000000:ℚ) (14218226057780,14225593223967), powerIntervalFromScaled (72967157588466021/50000000000000000:ℚ) (17384260935403,17398416167438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33373245274281,33560842264979), powerIntervalFromScaled (5709/3200:ℚ) (34716156626495,34917708873528)⟩,⟨powerIntervalFromScaled (827611581902602347/500000000000000000:ℚ) (20901576054380,20924269358166), powerIntervalFromScaled (93104330478231021/50000000000000000:ℚ) (24831320769835,24864585008977)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32364960283099,32542245765447), powerIntervalFromScaled (22395699263/12848736000:ℚ) (33022053408159,33206042367517)⟩,⟨powerIntervalFromScaled (764078850186914107/500000000000000000:ℚ) (18596500142721,18613489133449), powerIntervalFromScaled (1640330750700563229/1000000000000000000:ℚ) (20627030777761,20649024135766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31333160451987,31500046794408)⟩,⟨powerIntervalFromScaled (682300803261414107/500000000000000000:ℚ) (15758272260083,15768824146775), powerIntervalFromScaled (1469731193389663229/1000000000000000000:ℚ) (17565595224461,17580166620255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (34716156626495,34917708873528), powerIntervalFromScaled (57609/32000:ℚ) (35398248226606,35606982733306)⟩,⟨powerIntervalFromScaled (881638667356714107/500000000000000000:ℚ) (22927565959792,22955584624703), powerIntervalFromScaled (1880424787279463229/1000000000000000000:ℚ) (25189892989350,25224169862666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (22395699263/12848736000:ℚ) (33022053408159,33206042367517), powerIntervalFromScaled (226040897/128487360:ℚ) (33686215668504,33877042655246)⟩,⟨powerIntervalFromScaled (1566980140877694543/1000000000000000000:ℚ) (19291707338621,19310374581233), powerIntervalFromScaled (105072240034143839/62500000000000000:ℚ) (21382383264974,21406315152752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31333160451987,31500046794408), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616)⟩,⟨powerIntervalFromScaled (1398090845260494543/1000000000000000000:ℚ) (16327244194549,16339030065652), powerIntervalFromScaled (94067130567706339/62500000000000000:ℚ) (18186980491256,18202998746537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (35398248226606,35606982733306), powerIntervalFromScaled (3633/2000:ℚ) (36087443316147,36303497626673)⟩,⟨powerIntervalFromScaled (1804599622722394543/1000000000000000000:ℚ) (23717871176458,23748040172016), powerIntervalFromScaled (120237583605562589/62500000000000000:ℚ) (26044491399553,26081211902577)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (33686215668504,33877042655246), powerIntervalFromScaled (22812480137/12848736000:ℚ) (34357456892128,34555257311856)⟩,⟨powerIntervalFromScaled (321171506286326679/200000000000000000:ℚ) (19995936138918,20016341101911), powerIntervalFromScaled (430511447375149853/250000000000000000:ℚ) (22147496755607,22173432369572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32559554333901,32738818533209)⟩,⟨powerIntervalFromScaled (286311378786866679/200000000000000000:ℚ) (16902160825670,16915223284409), powerIntervalFromScaled (385100477908974853/250000000000000000:ℚ) (18814889157631,18832401281699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (36087443316147,36303497626673), powerIntervalFromScaled (58647/32000:ℚ) (36783751457986,37007263951994)⟩,⟨powerIntervalFromScaled (369196059239186679/200000000000000000:ℚ) (24517734066651,24550118975038), powerIntervalFromScaled (491811613378599853/250000000000000000:ℚ) (26909429989235,26948665838543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (34357456892128,34555257311856), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35035786830311,35240696938151)⟩,⟨powerIntervalFromScaled (102799302196151289/62500000000000000:ℚ) (20709096144748,20731298164414), powerIntervalFromScaled (440749860516108821/250000000000000000:ℚ) (22922279902424,22950284318413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32559554333901,32738818533209), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461)⟩,⟨powerIntervalFromScaled (91562411207232539/62500000000000000:ℚ) (17482908581883,17497289866861), powerIntervalFromScaled (393928339623858821/250000000000000000:ℚ) (19449205016854,19468257648130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (36783751457986,37007263951994), powerIntervalFromScaled (29583/16000:ℚ) (37487182142687,37718292029936)⟩,⟨powerIntervalFromScaled (117963643232763789/62500000000000000:ℚ) (25327067057602,25361733318812), powerIntervalFromScaled (502689737810733821/250000000000000000:ℚ) (27784619913333,27826442695963)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35035786830311,35240696938151), powerIntervalFromScaled (23229261011/12848736000:ℚ) (35721215158904,35933372053899)⟩,⟨powerIntervalFromScaled (420943260542600863/250000000000000000:ℚ) (21431099653158,21455157933074), powerIntervalFromScaled (360803134615988707/200000000000000000:ℚ) (23706643987346,23736782159734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025)⟩,⟨powerIntervalFromScaled (374603689129300863/250000000000000000:ℚ) (18069376687887,18085118673380), powerIntervalFromScaled (322201431758508707/200000000000000000:ℚ) (20089814595282,20110454001210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (37487182142687,37718292029936), powerIntervalFromScaled (11937/6400:ℚ) (38197744789689,38436592104729)⟩,⟨powerIntervalFromScaled (482228143352000863/250000000000000000:ℚ) (26145784948274,26182797859780), powerIntervalFromScaled (410867535632588707/200000000000000000:ℚ) (28669974659192,28714455831895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (35721215158904,35933372053899), powerIntervalFromScaled (2929706431/1606092000:ℚ) (36413751479593,36633293099178)⟩,⟨powerIntervalFromScaled (861404584311799/500000000000000:ℚ) (22161861507226,22187835117820), powerIntervalFromScaled (1845093386432510457/1000000000000000000:ℚ) (24500502779143,24532839540052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016)⟩,⟨powerIntervalFromScaled (765902153910899/500000000000000:ℚ) (18661457016667,18678601213003), powerIntervalFromScaled (1646282072016310457/1000000000000000000:ℚ) (20736607011742,20758879088791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (38197744789689,38436592104729), powerIntervalFromScaled (15051/8000:ℚ) (38915448748458,39162174345390)⟩,⟨powerIntervalFromScaled (985231065851049/500000000000000:ℚ) (26973804788605,27013229505079), powerIntervalFromScaled (2097981511053710457/1000000000000000000:ℚ) (29565409930455,29612620819019)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (36413751479593,36633293099178), powerIntervalFromScaled (4729208377/2569747200:ℚ) (37113405321120,37340470435684)⟩,⟨powerIntervalFromScaled (1761896255439378061/1000000000000000000:ℚ) (22901298957803,22929246835996), powerIntervalFromScaled (943115756915469913/500000000000000000:ℚ) (25303772401901,25338372460487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078)⟩,⟨powerIntervalFromScaled (1565166141581078061/1000000000000000000:ℚ) (19259043952891,19277631506908), powerIntervalFromScaled (840768443385169913/500000000000000000:ℚ) (21389473847473,21413424121223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (38915448748458,39162174345390), powerIntervalFromScaled (60723/32000:ℚ) (39640303299606,39895048846929)⟩,⟨powerIntervalFromScaled (2012065982325878061/1000000000000000000:ℚ) (27811045767336,27852947300432), powerIntervalFromScaled (1070844677477719913/500000000000000000:ℚ) (30470843539116,30520855337763)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (37113405321120,37340470435684), powerIntervalFromScaled (47500474207/25697472000:ℚ) (37465904270281,37696783430061)⟩,⟨powerIntervalFromScaled (1816530336179580233/1000000000000000000:ℚ) (23947622455785,23978423928824), powerIntervalFromScaled (472903980465920571/250000000000000000:ℚ) (25409514592839,25444415421009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35411246254134,35620118230563)⟩,⟨powerIntervalFromScaled (1613996159966380233/1000000000000000000:ℚ) (20144368305848,20165144246482), powerIntervalFromScaled (420987350478470571/250000000000000000:ℚ) (21434383661283,21458450467271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (39640303299606,39895048846929), powerIntervalFromScaled (24393/12800:ℚ) (40005414928957,40264223830269)⟩,⟨powerIntervalFromScaled (2069220134028180233/1000000000000000000:ℚ) (28974336463766,29019740908648), powerIntervalFromScaled (537089990471120571/250000000000000000:ℚ) (30609787448040,30660232607744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (47500474207/25697472000:ℚ) (37465904270281,37696783430061), powerIntervalFromScaled (11927216161/6424368000:ℚ) (37820186140484,38054914348011)⟩,⟨powerIntervalFromScaled (1836283262304046507/1000000000000000000:ℚ) (24329544042058,24361404083035), powerIntervalFromScaled (1912054698228790079/1000000000000000000:ℚ) (25812170819621,25848222872845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35411246254134,35620118230563), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413)⟩,⟨powerIntervalFromScaled (1630817460689346507/1000000000000000000:ℚ) (20452253360792,20473803933034), powerIntervalFromScaled (1701396104168990079/1000000000000000000:ℚ) (21760045625430,21784961597254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (40005414928957,40264223830269), powerIntervalFromScaled (30621/16000:ℚ) (40372317655987,40635225631513)⟩,⟨powerIntervalFromScaled (2090234328171646507/1000000000000000000:ℚ) (29405826515780,29452547950193), powerIntervalFromScaled (2170085826578990079/1000000000000000000:ℚ) (31063705334869,31115572716463)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (37820186140484,38054914348011), powerIntervalFromScaled (47917255081/25697472000:ℚ) (38176252102836,38414864463268)⟩,⟨powerIntervalFromScaled (74241943353076743/40000000000000000:ℚ) (24713613865246,24746547352350), powerIntervalFromScaled (77300312469129217/40000000000000000:ℚ) (26217109233844,26254328387944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36062368885778,36278155794001)⟩,⟨powerIntervalFromScaled (65905256229876743/40000000000000000:ℚ) (20761476596549,20783812051215), powerIntervalFromScaled (68753477792061217/40000000000000000:ℚ) (22087147134209,22112923265940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (40372317655987,40635225631513), powerIntervalFromScaled (123003/64000:ℚ) (40741012621892,41008055492238)⟩,⟨powerIntervalFromScaled (84450469415088743/40000000000000000:ℚ) (29839602807744,29887657632080), powerIntervalFromScaled (87673076585009217/40000000000000000:ℚ) (31520052300792,31573359387476)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (47917255081/25697472000:ℚ) (38176252102836,38414864463268), powerIntervalFromScaled (24062822759/12848736000:ℚ) (38534103324102,38776635044896)⟩,⟨powerIntervalFromScaled (1875826188345563649/1000000000000000000:ℚ) (25099822360757,25133844155237), powerIntervalFromScaled (122060946228290191/62500000000000000:ℚ) (26624320184496,26662722299842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36062368885778,36278155794001), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796)⟩,⟨powerIntervalFromScaled (1664437866639763649/1000000000000000000:ℚ) (21072025616649,21095156158976), powerIntervalFromScaled (108516986477665191/62500000000000000:ℚ) (22415675523590,22442322763368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (40741012621892,41008055492238), powerIntervalFromScaled (61761/32000:ℚ) (41111500963764,41382714649610)⟩,⟨powerIntervalFromScaled (2132302240251163649/1000000000000000000:ℚ) (30275655926236,30325060522799), powerIntervalFromScaled (138348943757752691/62500000000000000:ℚ) (31978818833690,32033583092165)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (38534103324102,38776635044896), powerIntervalFromScaled (9666807191/5139494400:ℚ) (38893740966742,39140227357335)⟩,⟨powerIntervalFromScaled (4739039912015349/2500000000000000:ℚ) (25488160086965,25523285033123), powerIntervalFromScaled (1973456560764143287/1000000000000000000:ℚ) (27033794142200,27073395063680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36719841222034,36942666570396)⟩,⟨powerIntervalFromScaled (4203091790721349/2500000000000000:ℚ) (21383888154374,21407823944060), powerIntervalFromScaled (1753700482070243287/1000000000000000000:ℚ) (22745618258088,22773147508140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (41111500963764,41382714649610), powerIntervalFromScaled (124041/64000:ℚ) (41483783814622,41759204336417)⟩,⟨powerIntervalFromScaled (5383389321930849/2500000000000000:ℚ) (30713976569058,30764747302066), powerIntervalFromScaled (2235354258672343287/1000000000000000000:ℚ) (32439995531765,32496234412213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (9666807191/5139494400:ℚ) (38893740966742,39140227357335), powerIntervalFromScaled (6067803299/3212184000:ℚ) (39255166188947,39505642660432)⟩,⟨powerIntervalFromScaled (383083560695437127/200000000000000000:ℚ) (25878617722175,25914860647355), powerIntervalFromScaled (1993951955267057311/1000000000000000000:ℚ) (27445521696235,27486337253228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36719841222034,36942666570396), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557)⟩,⟨powerIntervalFromScaled (339605565801277127/200000000000000000:ℚ) (21697052069736,21721803220984), powerIntervalFromScaled (1771122902979557311/1000000000000000000:ℚ) (23076962927816,23105385044481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (41483783814622,41759204336417), powerIntervalFromScaled (1557/800:ℚ) (41857862303450,42137525781105)⟩,⟨powerIntervalFromScaled (434884417653037127/200000000000000000:ℚ) (31154555542690,31206708758270), powerIntervalFromScaled (2257140267334357311/1000000000000000000:ℚ) (32903573101057,32961304037114)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (39255166188947,39505642660432), powerIntervalFromScaled (48750816829/25697472000:ℚ) (39618380144669,39872882209481)⟩,⟨powerIntervalFromScaled (1935231595924353433/1000000000000000000:ℚ) (26271186061694,26308561776280), powerIntervalFromScaled (2014461204780572417/1000000000000000000:ℚ) (27859493551683,27901539558031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221)⟩,⟨powerIntervalFromScaled (1714811080472953433/1000000000000000000:ℚ) (22011505346570,22037081928135), powerIntervalFromScaled (1788538910754572417/1000000000000000000:ℚ) (23409697245642,23439023039393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (41857862303450,42137525781105), powerIntervalFromScaled (125079/64000:ℚ) (42233737555219,42517680207807)⟩,⟨powerIntervalFromScaled (2195501207374653433/1000000000000000000:ℚ) (31597383759852,31650935786037), powerIntervalFromScaled (2278941004613172417/1000000000000000000:ℚ) (33369542353030,33428782761763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (39618380144669,39872882209481), powerIntervalFromScaled (24479603633/12848736000:ℚ) (39983383983657,40241947255256)⟩,⟨powerIntervalFromScaled (391011446997042979/200000000000000000:ℚ) (26665856015005,26704379312409), powerIntervalFromScaled (508746048077559033/250000000000000000:ℚ) (28275700526635,28318992780621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545)⟩,⟨powerIntervalFromScaled (346317269541802979/200000000000000000:ℚ) (22327236089733,22353648124965), powerIntervalFromScaled (451487092809784033/250000000000000000:ℚ) (23743809044418,23774049279891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (42233737555219,42517680207807), powerIntervalFromScaled (62799/32000:ℚ) (42611410690926,42899668836383)⟩,⟨powerIntervalFromScaled (443318595208042979/200000000000000000:ℚ) (32042452237115,32097419383845), powerIntervalFromScaled (575189087605734033/250000000000000000:ℚ) (33837894202229,33898661484118)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (39983383983657,40241947255256), powerIntervalFromScaled (49167597703/25697472000:ℚ) (40350178851493,40612839044049)⟩,⟨powerIntervalFromScaled (493723653686111089/250000000000000000:ℚ) (27062618603014,27102304259679), powerIntervalFromScaled (2055520802222661819/1000000000000000000:ℚ) (28694133549545,28738687833868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935)⟩,⟨powerIntervalFromScaled (437088377262586089/250000000000000000:ℚ) (22644232522359,22671489989255), powerIntervalFromScaled (1823351151711261819/1000000000000000000:ℚ) (24079286274354,24110451670373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (42611410690926,42899668836383), powerIntervalFromScaled (126117/64000:ℚ) (42990882827620,43283492882445)⟩,⟨powerIntervalFromScaled (559424321367836089/250000000000000000:ℚ) (32489752092591,32546150651714), powerIntervalFromScaled (2322586186062261819/1000000000000000000:ℚ) (34308619664025,34370931202939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (40350178851493,40612839044049), powerIntervalFromScaled (2468799407/1284873600:ℚ) (40718765889618,40985558817703)⟩,⟨powerIntervalFromScaled (997371815255684473/500000000000000000:ℚ) (27461464955446,27502327730835), powerIntervalFromScaled (2076070920218832123/1000000000000000000:ℚ) (29114783656626,29160615738379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067)⟩,⟨powerIntervalFromScaled (882556222062584473/500000000000000000:ℚ) (22962482983273,22990595814520), powerIntervalFromScaled (1840747120855232123/1000000000000000000:ℚ) (24416117000418,24448218230023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (42990882827620,43283492882445), powerIntervalFromScaled (31659/16000:ℚ) (43372155078435,43669153557394)⟩,⟨powerIntervalFromScaled (1129407014062034473/500000000000000000:ℚ) (32939274543726,32997120788996), powerIntervalFromScaled (2344430394187932123/1000000000000000000:ℚ) (34781709852419,34845583015602)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (40718765889618,40985558817703), powerIntervalFromScaled (49584378577/25697472000:ℚ) (41089146235370,41360107813650)⟩,⟨powerIntervalFromScaled (201460417879550403/100000000000000000:ℚ) (27862386308253,27904440944856), powerIntervalFromScaled (65519826040924811/31250000000000000:ℚ) (29537641989365,29584767620013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921)⟩,⟨powerIntervalFromScaled (178186303382900403/100000000000000000:ℚ) (23281975924422,23310954007451), powerIntervalFromScaled (29033377324010843/15625000000000000:ℚ) (24754289399868,24787337090347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (43372155078435,43669153557394), powerIntervalFromScaled (25431/12800:ℚ) (43755228552615,44056652068453)⟩,⟨powerIntervalFromScaled (227994309767720403/100000000000000000:ℚ) (33391010905123,33450321092205), powerIntervalFromScaled (36973263418592093/15625000000000000:ℚ) (35257155977930,35322608115980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (41089146235370,41360107813650), powerIntervalFromScaled (24896384507/12848736000:ℚ) (41461321022014,41736487264939)⟩,⟨powerIntervalFromScaled (203447615728531849/100000000000000000:ℚ) (28265374001185,28308635224508), powerIntervalFromScaled (529302807447594749/250000000000000000:ℚ) (29962699792092,30011134707457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805)⟩,⟨powerIntervalFromScaled (179860516030261849/100000000000000000:ℚ) (23602699908438,23632553085473), powerIntervalFromScaled (468879526694244749/250000000000000000:ℚ) (25093791759837,25127796492757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (43755228552615,44056652068453), powerIntervalFromScaled (63837/32000:ℚ) (44140104355548,44445989618692)⟩,⟨powerIntervalFromScaled (230108438900981849/100000000000000000:ℚ) (33844952586454,33905742952926), powerIntervalFromScaled (597040366291419749/250000000000000000:ℚ) (35734949345516,35801997792369)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (41461321022014,41736487264939), powerIntervalFromScaled (50001159451/25697472000:ℚ) (41835291378773,42114698400275)⟩,⟨powerIntervalFromScaled (20543594648258617/10000000000000000:ℚ) (28670419475385,28714901993956), powerIntervalFromScaled (1068900599608963199/500000000000000000:ℚ) (30389948409656,30439708329892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386)⟩,⟨powerIntervalFromScaled (18153387069093617/10000000000000000:ℚ) (23924643606265,23955381674374), powerIntervalFromScaled (946446433864513199/500000000000000000:ℚ) (25434612475013,25469584786249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (44140104355548,44445989618692), powerIntervalFromScaled (128193/64000:ℚ) (44526783588795,44837167407066)⟩,⟨powerIntervalFromScaled (23222377981792617/10000000000000000:ℚ) (34301091090438,34363377855793), powerIntervalFromScaled (1205024049948513199/500000000000000000:ℚ) (36215081352600,36283743425515)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (41835291378773,42114698400275), powerIntervalFromScaled (784524217/401523000:ℚ) (42211058430863,42494742444054)⟩,⟨powerIntervalFromScaled (2074254001397392653/1000000000000000000:ℚ) (29077514271085,29123232776453), powerIntervalFromScaled (215840423238716927/100000000000000000:ℚ) (30819379285164,30870479914744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713)⟩,⟨powerIntervalFromScaled (1832063558212892653/1000000000000000000:ℚ) (24247795794847,24279428505995), powerIntervalFromScaled (191026030565306927/100000000000000000:ℚ) (25776740045373,25812690425146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (44526783588795,44837167407066), powerIntervalFromScaled (16089/8000:ℚ) (44915267350116,45230186628443)⟩,⟨powerIntervalFromScaled (2343403222399592653/1000000000000000000:ℚ) (34759418010871,34823217376523), powerIntervalFromScaled (243194865082606927/100000000000000000:ℚ) (36697543487123,36767836486668)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (42211058430863,42494742444054), powerIntervalFromScaled (2016717613/1027898880:ℚ) (42588623299516,42876620616388)⟩,⟨powerIntervalFromScaled (1047079834047542851/500000000000000000:ℚ) (29486650025384,29533619192119), powerIntervalFromScaled (2179020221308023361/1000000000000000000:ℚ) (31250983957780,31303440985481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248)⟩,⟨powerIntervalFromScaled (924389799978192851/500000000000000000:ℚ) (24572145354919,24604682416020), powerIntervalFromScaled (1927620295894023361/1000000000000000000:ℚ) (26120163074018,26157101966927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (44915267350116,45230186628443), powerIntervalFromScaled (129231/64000:ℚ) (45305556733500,45625048473632)⟩,⟨powerIntervalFromScaled (1182290280010192851/500000000000000000:ℚ) (35219925030715,35285253180001), powerIntervalFromScaled (2453863007032423361/1000000000000000000:ℚ) (37182327325668,37254268535706)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (243/256:ℚ) (8935342949056,8940000906158)⟩ ![
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (42588623299516,42876620616388), powerIntervalFromScaled (101044271087/51394944000:ℚ) (42778080264360,43068247880888)⟩,⟨powerIntervalFromScaled (1061508683882534249/500000000000000000:ℚ) (30082985189315,30131792235576), powerIntervalFromScaled (87217617358319029/40000000000000000:ℚ) (31280786592084,31333337606370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40276061005299,40537892068576)⟩,⟨powerIntervalFromScaled (937213859849184249/500000000000000000:ℚ) (25072451455952,25106395830828), powerIntervalFromScaled (77096194109071029/40000000000000000:ℚ) (26115892274217,26152818832892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (45305556733500,45625048473632), powerIntervalFromScaled (258981/128000:ℚ) (45501378874313,45823170751183)⟩,⟨powerIntervalFromScaled (1197355355581734249/500000000000000000:ℚ) (35878408937476,35945938530582), powerIntervalFromScaled (98237308839499029/40000000000000000:ℚ) (37228216969573,37300314684796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8935342949056,8940000906158), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (101044271087/51394944000:ℚ) (42778080264360,43068247880888), powerIntervalFromScaled (25313165381/12848736000:ℚ) (42967987102020,43260334133147)⟩,⟨powerIntervalFromScaled (426604412718522583/200000000000000000:ℚ) (30290609258671,30340060307451), powerIntervalFromScaled (68459803884143873/31250000000000000:ℚ) (31496635240949,31549868211713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40276061005299,40537892068576), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891)⟩,⟨powerIntervalFromScaled (376564027537302583/200000000000000000:ℚ) (25236850033640,25271260077316), powerIntervalFromScaled (60501168130218873/31250000000000000:ℚ) (26287190509325,26324612590701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (45501378874313,45823170751183), powerIntervalFromScaled (519/256:ℚ) (45697652829192,46021754129418)⟩,⟨powerIntervalFromScaled (481070384917582583/200000000000000000:ℚ) (36111889506658,36180203975366), powerIntervalFromScaled (19272310343122687/7812500000000000:ℚ) (37470697955831,37543624029397)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (245/256:ℚ) (9094952121541,9098947432133)⟩ ![
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (42967987102020,43260334133147), powerIntervalFromScaled (101461051961/51394944000:ℚ) (43158343951546,43452879524491)⟩,⟨powerIntervalFromScaled (2143029507227793723/1000000000000000000:ℚ) (30498741879771,30548840617419), powerIntervalFromScaled (2200990172240426617/1000000000000000000:ℚ) (31713019578536,31766938390529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891), powerIntervalFromScaled (526106309227/274106368000:ℚ) (40623929283337,40889657362879)⟩,⟨powerIntervalFromScaled (1891210309034793723/1000000000000000000:ℚ) (25401544069020,25436422203427), powerIntervalFromScaled (1944667956079226617/1000000000000000000:ℚ) (26458803874802,26496724042781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (45697652829192,46021754129418), powerIntervalFromScaled (260019/128000:ℚ) (45894378733839,46220798756061)⟩,⟨powerIntervalFromScaled (2415996079944993723/1000000000000000000:ℚ) (36345913514869,36415016923200), powerIntervalFromScaled (2477782095397426617/1000000000000000000:ℚ) (37713751537347,37787510251071)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9094952121541,9098947432133), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (101461051961/51394944000:ℚ) (43158343951546,43452879524491), powerIntervalFromScaled (50834721199/25697472000:ℚ) (43349150951742,43645884205984)⟩,⟨powerIntervalFromScaled (33641245103966437/15625000000000000:ℚ) (30707382039655,30758132150391), powerIntervalFromScaled (2211269764804342971/1000000000000000000:ℚ) (31929938584137,31984547120151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (40623929283337,40889657362879), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005)⟩,⟨powerIntervalFromScaled (59362444369779749/31250000000000000:ℚ) (25566532206353,25601880847788), powerIntervalFromScaled (1953296565406442971/1000000000000000000:ℚ) (26630730986439,26669151799257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (45894378733839,46220798756061), powerIntervalFromScaled (130269/64000:ℚ) (46091556723722,46420304778587)⟩,⟨powerIntervalFromScaled (75832598902598499/31250000000000000:ℚ) (36580479951995,36650376361704), powerIntervalFromScaled (2488711822064642971/1000000000000000000:ℚ) (37957376695739,38031972329352)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (247/256:ℚ) (9256079880949,9259393142221)⟩ ![
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (43349150951742,43645884205984), powerIntervalFromScaled (20375566567/10278988800:ℚ) (43540408241173,43839348328429)⟩,⟨powerIntervalFromScaled (2163052589919080051/1000000000000000000:ℚ) (30916528730923,30967933896836), powerIntervalFromScaled (2221552489057231389/1000000000000000000:ℚ) (32147391242567,32202693383434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40973398234649,41243055369517)⟩,⟨powerIntervalFromScaled (1907983856240180051/1000000000000000000:ℚ) (25731813095898,25767634655029), powerIntervalFromScaled (1961923193166031389/1000000000000000000:ℚ) (26802970465997,26841894476224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (46091556723722,46420304778587), powerIntervalFromScaled (261057/128000:ℚ) (46289186934084,46620272344226)⟩,⟨powerIntervalFromScaled (2437293167117080051/1000000000000000000:ℚ) (36815587813069,36886281283643), powerIntervalFromScaled (2499644890636931389/1000000000000000000:ℚ) (38201572417749,38277009248898)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9256079880949,9259393142221), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (20375566567/10278988800:ℚ) (43540408241173,43839348328429), powerIntervalFromScaled (12760777909/6424368000:ℚ) (43732115958161,44033272042370)⟩,⟨powerIntervalFromScaled (2173068205136957883/1000000000000000000:ℚ) (31126180951685,31178244852734), powerIntervalFromScaled (2231838332142262219/1000000000000000000:ℚ) (32365376544117,32421376168707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40973398234649,41243055369517), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444)⟩,⟨powerIntervalFromScaled (1916367204484557883/1000000000000000000:ℚ) (25897385393856,25933682275725), powerIntervalFromScaled (1970547824449662219/1000000000000000000:ℚ) (26975520941148,27014950695693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (46289186934084,46620272344226), powerIntervalFromScaled (32697/16000:ℚ) (46487269499934,46820701599960)⟩,⟨powerIntervalFromScaled (2447946074428057883/1000000000000000000:ℚ) (37051236098238,37122730686902), powerIntervalFromScaled (2510581287901262219/1000000000000000000:ℚ) (38446337695198,38522619999444)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (249/256:ℚ) (9418728203993,9421339865839)⟩ ![
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (43732115958161,44033272042370), powerIntervalFromScaled (102294613709/51394944000:ℚ) (43924274240787,44227655498094)⟩,⟨powerIntervalFromScaled (2183086520485301809/1000000000000000000:ℚ) (31336337705501,31389064019513), powerIntervalFromScaled (1121063640635872269/500000000000000000:ℚ) (32583893484487,32640594469711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41324468816103,41598087129598)⟩,⟨powerIntervalFromScaled (1924748250862201809/1000000000000000000:ℚ) (26063247762308,26100022366333), powerIntervalFromScaled (989585222211072269/500000000000000000:ℚ) (27148381045417,27188319085527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (46487269499934,46820701599960), powerIntervalFromScaled (52419/25600:ℚ) (46685804556056,47021592692526)⟩,⟨powerIntervalFromScaled (2458601874662601809/1000000000000000000:ℚ) (37287423812700,37359723574408), powerIntervalFromScaled (1260760500357472269/500000000000000000:ℚ) (38691671524928,38768803575747)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9418728203993,9421339865839), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (102294613709/51394944000:ℚ) (43924274240787,44227655498094), powerIntervalFromScaled (51251502073/25697472000:ℚ) (44116883226895,44422498845628)⟩,⟨powerIntervalFromScaled (2193107524205449687/1000000000000000000:ℚ) (31546998001309,31600390403983), powerIntervalFromScaled (2252419323726713383/1000000000000000000:ℚ) (32802941064734,32860347285540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41324468816103,41598087129598), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576)⟩,⟨powerIntervalFromScaled (1933126981737049687/1000000000000000000:ℚ) (26229398869158,26266653589140), powerIntervalFromScaled (1987791038321513383/1000000000000000000:ℚ) (27321549418129,27361998279394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (46685804556056,47021592692526), powerIntervalFromScaled (131307/64000:ℚ) (46884792237008,47222945768417)⟩,⟨powerIntervalFromScaled (2469260555732349687/1000000000000000000:ℚ) (37524149966657,37597258954101), powerIntervalFromScaled (2532464016005613383/1000000000000000000:ℚ) (38937572908765,39015558977545)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (251/256:ℚ) (9582899053986,9584789419852)⟩ ![
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (44116883226895,44422498845628), powerIntervalFromScaled (102711394583/51394944000:ℚ) (44309943054089,44617802234743)⟩,⟨powerIntervalFromScaled (550782801150552453/250000000000000000:ℚ) (31758160853388,31812223018291), powerIntervalFromScaled (565678611714022323/250000000000000000:ℚ) (33022518291209,33080633620581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41677141981336,41954753680760)⟩,⟨powerIntervalFromScaled (485375845884927453/250000000000000000:ℚ) (26395837388068,26433574612192), powerIntervalFromScaled (499102397864447323/250000000000000000:ℚ) (27495024704346,27535986916702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (46884792237008,47222945768417), powerIntervalFromScaled (263133/128000:ℚ) (47084232677118,47424760973883)⟩,⟨powerIntervalFromScaled (619980526403377453/250000000000000000:ℚ) (37761413575268,37835335838875), powerIntervalFromScaled (635852580192522323/250000000000000000:ℚ) (39184040853456,39262885209499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9582899053986,9584789419852), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (102711394583/51394944000:ℚ) (44309943054089,44617802234743), powerIntervalFromScaled (5145989251/2569747200:ℚ) (44503453859736,44813565814957)⟩,⟨powerIntervalFromScaled (553289387510664691/250000000000000000:ℚ) (31969825281280,32024560879853), powerIntervalFromScaled (1136506319038376383/500000000000000000:ℚ) (33242624175513,33301452484472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41677141981336,41954753680760), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314)⟩,⟨powerIntervalFromScaled (487469360691839691/250000000000000000:ℚ) (26562561998412,26600784109251), powerIntervalFromScaled (1002513044606226383/500000000000000000:ℚ) (27668805554812,27710283642539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (47084232677118,47424760973883), powerIntervalFromScaled (65913/32000:ℚ) (47284126010492,47627038454930)⟩,⟨powerIntervalFromScaled (622646628086389691/250000000000000000:ℚ) (37999213658586,38073953246519), powerIntervalFromScaled (1277179951037026383/500000000000000000:ℚ) (39431074370631,39510781281150)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767)⟩ ![
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (44503453859736,44813565814957), powerIntervalFromScaled (103128175457/51394944000:ℚ) (44697415780965,45009789735530)⟩,⟨powerIntervalFromScaled (2223186548956554177/1000000000000000000:ℚ) (32181990309760,32237403011313), powerIntervalFromScaled (2283313884871916579/1000000000000000000:ℚ) (33463257734423,33522802892027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42031418680783,42313056057192)⟩,⟨powerIntervalFromScaled (1958249145983554177/1000000000000000000:ℚ) (26729571385224,26768280759742), powerIntervalFromScaled (2013640517038116579/1000000000000000000:ℚ) (27842890625899,27884887107631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (47284126010492,47627038454930), powerIntervalFromScaled (264171/128000:ℚ) (47484472371009,47829778357323)⟩,⟨powerIntervalFromScaled (2501253764032154177/1000000000000000000:ℚ) (38237549241541,38313110199699), powerIntervalFromScaled (2565312747051216579/1000000000000000000:ℚ) (39678672476744,39759246206865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (44697415780965,45009789735530), powerIntervalFromScaled (51668282947/25697472000:ℚ) (44891828954670,45206474145471)⟩,⟨powerIntervalFromScaled (446643637966886087/200000000000000000:ℚ) (32394654968749,32450748440464), powerIntervalFromScaled (1146809087395912889/500000000000000000:ℚ) (33684417989865,33744683863205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42031418680783,42313056057192), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133)⟩,⟨powerIntervalFromScaled (393323695963246087/200000000000000000:ℚ) (26896864239118,26936063248675), powerIntervalFromScaled (1011126430229012889/500000000000000000:ℚ) (28017278579561,28059795968283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (47484472371009,47829778357323), powerIntervalFromScaled (26469/12800:ℚ) (47685271892325,48032980826588)⟩,⟨powerIntervalFromScaled (502384769767766087/200000000000000000:ℚ) (38476419353850,38552805725869), powerIntervalFromScaled (1288134421451762889/500000000000000000:ℚ) (39926834193050,40008279005811)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908)⟩ ![
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (44891828954670,45206474145471), powerIntervalFromScaled (103544956331/51394944000:ℚ) (45086693517511,45403619193534)⟩,⟨powerIntervalFromScaled (560813115307087437/250000000000000000:ℚ) (32607818293289,32664596200220), powerIntervalFromScaled (575981373862916537/250000000000000000:ℚ) (33906103968825,33967094423030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42387299861696,42672995289664)⟩,⟨powerIntervalFromScaled (493746357739762437/250000000000000000:ℚ) (27064439256268,27104130266623), powerIntervalFromScaled (507715776266166537/250000000000000000:ℚ) (28191968083262,28235008886313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (47685271892325,48032980826588), powerIntervalFromScaled (265209/128000:ℚ) (47886524707875,48236646008007)⟩,⟨powerIntervalFromScaled (630649188748462437/250000000000000000:ℚ) (38715823030005,38793038857259), powerIntervalFromScaled (646807044224741537/250000000000000000:ℚ) (40175558545516,40257878701865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (45086693517511,45403619193534), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45282009605913,45601225028223)⟩,⟨powerIntervalFromScaled (1126644675875437231/500000000000000000:ℚ) (32821479323479,32878945328552), powerIntervalFromScaled (9256943338129159/4000000000000000:ℚ) (34128314703329,34190033601558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42387299861696,42672995289664), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (991674993084687231/500000000000000000:ℚ) (27232295138329,27272480509644), powerIntervalFromScaled (8157884946080359/4000000000000000:ℚ) (28366957809938,28410524529016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (47886524707875,48236646008007), powerIntervalFromScaled (519/250:ℚ) (48088230950868,48440774046628)⟩,⟨powerIntervalFromScaled (1266636235393637231/500000000000000000:ℚ) (38955759309218,39033808630817), powerIntervalFromScaled (10392762945491159/4000000000000000:ℚ) (40424844564821,40508044323616)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T0Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T0Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20742336927,21344188104), powerIntervalFromScaled (51813019/171316480:ℚ) (755408508684,764496452902)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (129956456155574853/250000000000000000:ℚ) (3834411444292,3839817292046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (542671110640,550041336552)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (755408508684,764496452902), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1575412672960,1588949525604)⟩,⟨powerIntervalFromScaled (361259847501394543/1000000000000000000:ℚ) (2249854515294,2254792542443), powerIntervalFromScaled (643556483420380397/1000000000000000000:ℚ) (5242726642523,5247704689307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085)⟩,⟨powerIntervalFromScaled (403738452953294543/1000000000000000000:ℚ) (2647834676814,2653011035501), powerIntervalFromScaled (671089432279380397/1000000000000000000:ℚ) (5574592731055,5579382561776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (542671110640,550041336552), powerIntervalFromScaled (1557/4000:ℚ) (1302848213760,1315199198911)⟩,⟨powerIntervalFromScaled (388634880170694543/1000000000000000000:ℚ) (2503980684081,2509081802574), powerIntervalFromScaled (664830223224780397/1000000000000000000:ℚ) (5498581163709,5503416730697)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1575412672960,1588949525604), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2107519593383,2122766903553)⟩,⟨powerIntervalFromScaled (50489572352111787/100000000000000000:ℚ) (3674142258581,3679553045800), powerIntervalFromScaled (644721129863895433/1000000000000000000:ℚ) (5256633193215,5261603959212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500)⟩,⟨powerIntervalFromScaled (55501023702641787/100000000000000000:ℚ) (4220571123681,4225925378928), powerIntervalFromScaled (687004724228595433/1000000000000000000:ℚ) (5769351997655,5774017742322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1302848213760,1315199198911), powerIntervalFromScaled (3633/8000:ℚ) (1817602399991,1832007019496)⟩,⟨powerIntervalFromScaled (53397171192681787/100000000000000000:ℚ) (3988251640696,3993643478914), powerIntervalFromScaled (671977575783895433/1000000000000000000:ℚ) (5585405118390,5590188319119)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2107519593383,2122766903553), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2404920531245,2420839541516)⟩,⟨powerIntervalFromScaled (279150326188429061/500000000000000000:ℚ) (4257281664341,4262628234197), powerIntervalFromScaled (157326800716171557/250000000000000000:ℚ) (5073532786277,5078595030968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1866360244605,1880920742972)⟩,⟨powerIntervalFromScaled (306146266115629061/500000000000000000:ℚ) (4873826983402,4878977920502), powerIntervalFromScaled (169815820953846557/250000000000000000:ℚ) (5674352941009,5679080438942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1817602399991,1832007019496), powerIntervalFromScaled (1557/3200:ℚ) (2109693913711,2124946810147)⟩,⟨powerIntervalFromScaled (293944962756879061/500000000000000000:ℚ) (4591893851672,4597149409534), powerIntervalFromScaled (164574730550971557/250000000000000000:ℚ) (5419619446673,5424500890242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2404920531245,2420839541516), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2723498425201,2739947747736)⟩,⟨powerIntervalFromScaled (564239291507320279/1000000000000000000:ℚ) (4323792782657,4329124246271), powerIntervalFromScaled (317435120658513229/500000000000000000:ℚ) (5139377730028,5144408177760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1866360244605,1880920742972), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686)⟩,⟨powerIntervalFromScaled (622145269312320279/1000000000000000000:ℚ) (4989161077509,4994262228684), powerIntervalFromScaled (344363134990513229/500000000000000000:ℚ) (5790545897590,5795197550546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2109693913711,2124946810147), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (594110436115920279/1000000000000000000:ℚ) (4663254586023,4668486007254), powerIntervalFromScaled (332196451535213229/500000000000000000:ℚ) (5493282760278,5498121458026)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2723498425201,2739947747736), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3063449411089,3080274120230)⟩,⟨powerIntervalFromScaled (565579804431381199/1000000000000000000:ℚ) (4338851376849,4344179210753), powerIntervalFromScaled (635846034862841439/1000000000000000000:ℚ) (5150955122799,5155979851174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547)⟩,⟨powerIntervalFromScaled (627434753999681199/1000000000000000000:ℚ) (5051430914644,5056503551871), powerIntervalFromScaled (693641431618441439/1000000000000000000:ℚ) (5851191879850,5855802581587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (8823/16000:ℚ) (2764598070602,2781102769980)⟩,⟨powerIntervalFromScaled (595496939456381199/1000000000000000000:ℚ) (4679207884932,4684433689906), powerIntervalFromScaled (665668096533841439/1000000000000000000:ℚ) (5508737044046,5513566589096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3063449411089,3080274120230), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3424960602516,3441992759828)⟩,⟨powerIntervalFromScaled (562327209430939571/1000000000000000000:ℚ) (4302342275404,4307678776296), powerIntervalFromScaled (158060088607861877/250000000000000000:ℚ) (5108216410301,5113262061483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199)⟩,⟨powerIntervalFromScaled (628164340093839571/1000000000000000000:ℚ) (5060039105562,5065107711981), powerIntervalFromScaled (173503142192361877/250000000000000000:ℚ) (5855779314275,5860386880667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2764598070602,2781102769980), powerIntervalFromScaled (4671/8000:ℚ) (3127886181549,3144761707655)⟩,⟨powerIntervalFromScaled (592050314648239571/1000000000000000000:ℚ) (4639582513229,4644822120216), powerIntervalFromScaled (165531372120036877/250000000000000000:ℚ) (5465837650716,5470692445127)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3424960602516,3441992759828), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3808210953370,3825270086691)⟩,⟨powerIntervalFromScaled (138622129817949551/250000000000000000:ℚ) (4214759694184,4220115123148), powerIntervalFromScaled (124812267783187413/200000000000000000:ℚ) (5011689452655,5016780418943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298)⟩,⟨powerIntervalFromScaled (156084884952774551/250000000000000000:ℚ) (5014963104644,5020052578546), powerIntervalFromScaled (137969210692447413/200000000000000000:ℚ) (5804344755513,5808987172418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3127886181549,3144761707655), powerIntervalFromScaled (9861/16000:ℚ) (3515362442354,3532418078055)⟩,⟨powerIntervalFromScaled (145943430033849551/250000000000000000:ℚ) (4544865871081,4550136446240), powerIntervalFromScaled (130753756202527413/200000000000000000:ℚ) (5365064638178,5369976792334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3808210953370,3825270086691), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4213371999270,4230265541854)⟩,⟨powerIntervalFromScaled (271036413619187971/500000000000000000:ℚ) (4077214084016,4082593818928), powerIntervalFromScaled (30565980414106061/50000000000000000:ℚ) (4862484671844,4867640290024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496)⟩,⟨powerIntervalFromScaled (307984043087087971/500000000000000000:ℚ) (4916752077895,4921884949081), powerIntervalFromScaled (34057545595886061/50000000000000000:ℚ) (5697470776683,5702183460664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3515362442354,3532418078055), powerIntervalFromScaled (519/800:ℚ) (3927237093002,3944267375089)⟩,⟨powerIntervalFromScaled (285336321957437971/500000000000000000:ℚ) (4396212813025,4401526119447), powerIntervalFromScaled (32030222969186061/50000000000000000:ℚ) (5207530212576,5212526444034)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4213371999270,4230265541854), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5090078999088,5106017272252)⟩,⟨powerIntervalFromScaled (480202927775506601/1000000000000000000:ℚ) (3413896054234,3419292760401), powerIntervalFromScaled (24597105206839221/40000000000000000:ℚ) (4904588951306,4909726997704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582)⟩,⟨powerIntervalFromScaled (562272857342506601/1000000000000000000:ℚ) (4301733026962,4307069668634), powerIntervalFromScaled (27553526650559221/40000000000000000:ℚ) (5791924303169,5796575035679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3927237093002,3944267375089), powerIntervalFromScaled (5709/8000:ℚ) (4824977816900,4841284673386)⟩,⟨powerIntervalFromScaled (506676187662106601/1000000000000000000:ℚ) (3693140587093,3698551317039), powerIntervalFromScaled (25741644831911221/40000000000000000:ℚ) (5242543282106,5247521424527)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5090078999088,5106017272252), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6056327984008,6070405133571)⟩,⟨powerIntervalFromScaled (53519336942732743/125000000000000000:ℚ) (2885706813451,2890982647984), powerIntervalFromScaled (140555548612545163/250000000000000000:ℚ) (4301165156463,4306501929240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043)⟩,⟨powerIntervalFromScaled (64813388711832743/125000000000000000:ℚ) (3820168247723,3825574939218), powerIntervalFromScaled (161095991646220163/250000000000000000:ℚ) (5252606066402,5257578946371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4824977816900,4841284673386), powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193)⟩,⟨powerIntervalFromScaled (56434157072457743/125000000000000000:ℚ) (3118859165414,3124204479104), powerIntervalFromScaled (147183078167245163/250000000000000000:ℚ) (4601537121351,4606789512188)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6056327984008,6070405133571), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (261028600799712769/500000000000000000:ℚ) (3858550423313,3863954663716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (306293168939362769/500000000000000000:ℚ) (4877253807684,4882403322870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (272713889580912769/500000000000000000:ℚ) (4114238501062,4119612354590)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17093187771117,17135862213308)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1464740553327/2500000000000:ℚ) (4569096427609,4574359354125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4250113717011/10000000000000:ℚ) (2854720520889,2859985083365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (519/400:ℚ) (17505754676280,17551405968691)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6274505968691/10000000000000:ℚ) (5051617790990,5056690340940)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17093187771117,17135862213308), powerIntervalFromScaled (12041662493/8565824000:ℚ) (20798030127743,20868987360447)⟩,⟨powerIntervalFromScaled (444743432112406601/1000000000000000000:ℚ) (3050981423251,3056309242113), powerIntervalFromScaled (225687207600920163/250000000000000000:ℚ) (8607963014378,8609859624169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927)⟩,⟨powerIntervalFromScaled (284966362809706601/1000000000000000000:ℚ) (1589312235421,1593614338220), powerIntervalFromScaled (180872212087920163/250000000000000000:ℚ) (6223738008892,6228077243072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17505754676280,17551405968691), powerIntervalFromScaled (5709/4000:ℚ) (21486966716710,21563542625232)⟩,⟨powerIntervalFromScaled (486000122628706601/1000000000000000000:ℚ) (3474448329130,3479850836171), powerIntervalFromScaled (243051089220545163/250000000000000000:ℚ) (9595407126361,9595989588827)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (20798030127743,20868987360447), powerIntervalFromScaled (75400312139/51394944000:ℚ) (22796774593658,22884315812497)⟩,⟨powerIntervalFromScaled (190359635178799551/250000000000000000:ℚ) (6707818444766,6711756266542), powerIntervalFromScaled (51259614243441061/50000000000000000:ℚ) (10370693436257,10371249060151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20926838709374,20998838422064)⟩,⟨powerIntervalFromScaled (145894682476849551/250000000000000000:ℚ) (4542641907184,4547913174867), powerIntervalFromScaled (41832227291276061/50000000000000000:ℚ) (7700404426227,7703362386842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21486966716710,21563542625232), powerIntervalFromScaled (11937/8000:ℚ) (23641835695690,23736640202283)⟩,⟨powerIntervalFromScaled (207583049902974551/250000000000000000:ℚ) (7615433229017,7618482790925), powerIntervalFromScaled (55521236192371061/50000000000000000:ℚ) (11655982909735,11658612141800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (22796774593658,22884315812497), powerIntervalFromScaled (1963766233/1284873600:ℚ) (24893913245701,24999738477563)⟩,⟨powerIntervalFromScaled (897904675820181199/1000000000000000000:ℚ) (8540373281963,8542353969152), powerIntervalFromScaled (295794785824161877/250000000000000000:ℚ) (12789989381004,12794622735614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20926838709374,20998838422064), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500)⟩,⟨powerIntervalFromScaled (710911087391781199/1000000000000000000:ℚ) (6065856967803,6070315363380), powerIntervalFromScaled (246320020347586877/250000000000000000:ℚ) (9785076293481,9785388757864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23641835695690,23736640202283), powerIntervalFromScaled (1557/1000:ℚ) (25907202338765,26022163613133)⟩,⟨powerIntervalFromScaled (982410786023381199/1000000000000000000:ℚ) (9743355026668,9743727348747), powerIntervalFromScaled (321355414213411877/250000000000000000:ℚ) (14438753182432,14446561883137)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (24893913245701,24999738477563), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27090052210521,27215913194338)⟩,⟨powerIntervalFromScaled (517197965549279061/500000000000000000:ℚ) (10507181870966,10507947031968), powerIntervalFromScaled (670786806937663229/500000000000000000:ℚ) (15370758483988,15380487215793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360)⟩,⟨powerIntervalFromScaled (419104986179579061/500000000000000000:ℚ) (7721523078904,7724458058855), powerIntervalFromScaled (567130927238763229/500000000000000000:ℚ) (12023850584785,12027112848615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25907202338765,26022163613133), powerIntervalFromScaled (519/320:ℚ) (28283774495453,28420881233992)⟩,⟨powerIntervalFromScaled (567862420202479061/500000000000000000:ℚ) (12046545749608,12049847616343), powerIntervalFromScaled (731035208920363229/500000000000000000:ℚ) (17431810595969,17446074686143)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27090052210521,27215913194338), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28225430625089,28361982139808)⟩,⟨powerIntervalFromScaled (606831362876012349/500000000000000000:ℚ) (13274931224809,13280467683266), powerIntervalFromScaled (1383080611140695433/1000000000000000000:ℚ) (16071435361651,16082662754496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26124631158139,26241577311521)⟩,⟨powerIntervalFromScaled (504113923724312349/500000000000000000:ℚ) (10120599280920,10120777857100), powerIntervalFromScaled (1171040128311995433/1000000000000000000:ℚ) (12598474771525,12602758882238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28283774495453,28420881233992), powerIntervalFromScaled (26469/16000:ℚ) (29513977052566,29662920703721)⟩,⟨powerIntervalFromScaled (666517477122612349/500000000000000000:ℚ) (15227848433049,15237277214085), powerIntervalFromScaled (1513174467531995433/1000000000000000000:ℚ) (18330358178164,18346714767162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28225430625089,28361982139808), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29385777282607,29533475990049)⟩,⟨powerIntervalFromScaled (128433547638531787/100000000000000000:ℚ) (14420907447806,14428680232424), powerIntervalFromScaled (1459916678034819423/1000000000000000000:ℚ) (17394256905664,17408435006132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26124631158139,26241577311521), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294)⟩,⟨powerIntervalFromScaled (107425552969031787/100000000000000000:ℚ) (11104762216884,11106475119651), powerIntervalFromScaled (1243132878759319423/1000000000000000000:ℚ) (13749144595532,13755589454134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29513977052566,29662920703721), powerIntervalFromScaled (6747/4000:ℚ) (30772235361370,30933534988542)⟩,⟨powerIntervalFromScaled (141319011913301787/100000000000000000:ℚ) (16585856495666,16598212975109), powerIntervalFromScaled (1599922577884119423/1000000000000000000:ℚ) (19887913835476,19908049838961)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29385777282607,29533475990049), powerIntervalFromScaled (11523532303/6852659200:ℚ) (30571162464799,30730471090473)⟩,⟨powerIntervalFromScaled (1354967606916716649/1000000000000000000:ℚ) (15595780459071,15605985450024), powerIntervalFromScaled (1536764443336080397/1000000000000000000:ℚ) (18749926676054,18767282794950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060)⟩,⟨powerIntervalFromScaled (1140229154181016649/1000000000000000000:ℚ) (12116505720674,12119930063250), powerIntervalFromScaled (1315222966594780397/1000000000000000000:ℚ) (14931096123009,14939908397375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30772235361370,30933534988542), powerIntervalFromScaled (27507/16000:ℚ) (32058631263720,32232813010128)⟩,⟨powerIntervalFromScaled (1493613414793016649/1000000000000000000:ℚ) (17984734935927,18000278783090), powerIntervalFromScaled (1686998635301580397/1000000000000000000:ℚ) (21491188836128,21515403239366)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (30571162464799,30730471090473), powerIntervalFromScaled (88001660863/51394944000:ℚ) (31781655352894,31953042605006)⟩,⟨powerIntervalFromScaled (356386875182905457/250000000000000000:ℚ) (16798461713788,16811291749883), powerIntervalFromScaled (1613610497285507861/1000000000000000000:ℚ) (20137326758889,20158085063973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408)⟩,⟨powerIntervalFromScaled (301534330114555457/250000000000000000:ℚ) (13154684571283,13159994621781), powerIntervalFromScaled (1387297206125707861/1000000000000000000:ℚ) (16143166645863,16154550039562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (32058631263720,32232813010128), powerIntervalFromScaled (14013/8000:ℚ) (33373245274281,33560842264979)⟩,⟨powerIntervalFromScaled (393573595155930457/250000000000000000:ℚ) (19423587145735,19442576962851), powerIntervalFromScaled (1774390463282807861/1000000000000000000:ℚ) (23139275010346,23167865825351)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (31781655352894,31953042605006), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32396338513974,32573942692945)⟩,⟨powerIntervalFromScaled (380413330401724561/250000000000000000:ℚ) (18480816018088,18497529427073), powerIntervalFromScaled (81385499575316021/50000000000000000:ℚ) (20395265243846,20416671916433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30131917441585,30286898375224)⟩,⟨powerIntervalFromScaled (324389600255674561/250000000000000000:ℚ) (14638631726254,14646844913180), powerIntervalFromScaled (69950277986711021/50000000000000000:ℚ) (16342874308333,16354694495481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33373245274281,33560842264979), powerIntervalFromScaled (56571/32000:ℚ) (34041158879431,34235665569978)⟩,⟨powerIntervalFromScaled (420203078436399561/250000000000000000:ℚ) (21375991488948,21399906805742), powerIntervalFromScaled (89694113960481021/50000000000000000:ℚ) (23512084509323,23541689786887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32396338513974,32573942692945), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33017324064452,33201264555411)⟩,⟨powerIntervalFromScaled (778766243887252347/500000000000000000:ℚ) (19121782354056,19140035927153), powerIntervalFromScaled (1665473586179972187/1000000000000000000:ℚ) (21091211276688,21114391161919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30131917441585,30286898375224), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575)⟩,⟨powerIntervalFromScaled (665545190267802347/500000000000000000:ℚ) (15195361550686,15204722421013), powerIntervalFromScaled (1434374560196372187/1000000000000000000:ℚ) (16950852449296,16964024365590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (34041158879431,34235665569978), powerIntervalFromScaled (5709/3200:ℚ) (34716156626495,34917708873528)⟩,⟨powerIntervalFromScaled (861007262160102347/500000000000000000:ℚ) (22146908491438,22172842549661), powerIntervalFromScaled (1837118017991672187/1000000000000000000:ℚ) (24345726061062,24377631149962)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33017324064452,33201264555411), powerIntervalFromScaled (72291530999/41115955200:ℚ) (33644620358561,33835017272787)⟩,⟨powerIntervalFromScaled (796697039254564107/500000000000000000:ℚ) (19769302485624,19789144161832), powerIntervalFromScaled (1703228241227563229/1000000000000000000:ℚ) (21794334551267,21819340352105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31333160451987,31500046794408)⟩,⟨powerIntervalFromScaled (682300803261414107/500000000000000000:ℚ) (15758272260083,15768824146775), powerIntervalFromScaled (1469731193389663229/1000000000000000000:ℚ) (17565595224461,17580166620255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (34716156626495,34917708873528), powerIntervalFromScaled (57609/32000:ℚ) (35398248226606,35606982733306)⟩,⟨powerIntervalFromScaled (881638667356714107/500000000000000000:ℚ) (22927565959792,22955584624703), powerIntervalFromScaled (1880424787279463229/1000000000000000000:ℚ) (25189892989350,25224169862666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (33644620358561,33835017272787), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34278235688331,34475209858639)⟩,⟨powerIntervalFromScaled (1629236835917894543/1000000000000000000:ℚ) (20423259873023,20444737205016), powerIntervalFromScaled (108810785055350089/62500000000000000:ℚ) (22504515633611,22531399661990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31333160451987,31500046794408), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616)⟩,⟨powerIntervalFromScaled (1398090845260494543/1000000000000000000:ℚ) (16327244194549,16339030065652), powerIntervalFromScaled (94067130567706339/62500000000000000:ℚ) (18186980491256,18202998746537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (35398248226606,35606982733306), powerIntervalFromScaled (3633/2000:ℚ) (36087443316147,36303497626673)⟩,⟨powerIntervalFromScaled (1804599622722394543/1000000000000000000:ℚ) (23717871176458,23748040172016), powerIntervalFromScaled (120237583605562589/62500000000000000:ℚ) (26044491399553,26081211902577)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34278235688331,34475209858639), powerIntervalFromScaled (367758329357/205579776000:ℚ) (34918178284582,35121851260782)⟩,⟨powerIntervalFromScaled (333011906682866679/200000000000000000:ℚ) (21083540703831,21106700858303), powerIntervalFromScaled (444676296098299853/250000000000000000:ℚ) (23221637771383,23250451948100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32559554333901,32738818533209)⟩,⟨powerIntervalFromScaled (286311378786866679/200000000000000000:ℚ) (16902160825670,16915223284409), powerIntervalFromScaled (385100477908974853/250000000000000000:ℚ) (18814889157631,18832401281699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (36087443316147,36303497626673), powerIntervalFromScaled (58647/32000:ℚ) (36783751457986,37007263951994)⟩,⟨powerIntervalFromScaled (369196059239186679/200000000000000000:ℚ) (24517734066651,24550118975038), powerIntervalFromScaled (491811613378599853/250000000000000000:ℚ) (26909429989235,26948665838543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (34918178284582,35121851260782), powerIntervalFromScaled (185454333269/102789888000:ℚ) (35564456317909,35774950362321)⟩,⟨powerIntervalFromScaled (106303810898988789/62500000000000000:ℚ) (21750033755448,21774923513535), powerIntervalFromScaled (454106196120358821/250000000000000000:ℚ) (23945586761946,23976382616635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32559554333901,32738818533209), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461)⟩,⟨powerIntervalFromScaled (91562411207232539/62500000000000000:ℚ) (17482908581883,17497289866861), powerIntervalFromScaled (393928339623858821/250000000000000000:ℚ) (19449205016854,19468257648130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (36783751457986,37007263951994), powerIntervalFromScaled (29583/16000:ℚ) (37487182142687,37718292029936)⟩,⟨powerIntervalFromScaled (117963643232763789/62500000000000000:ℚ) (25327067057602,25361733318812), powerIntervalFromScaled (502689737810733821/250000000000000000:ℚ) (27784619913333,27826442695963)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (35564456317909,35774950362321), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36217077899624,36434515982667)⟩,⟨powerIntervalFromScaled (434159997732550863/250000000000000000:ℚ) (22422630267665,22449296025441), powerIntervalFromScaled (370826013191348707/200000000000000000:ℚ) (24676250829914,24709079501106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025)⟩,⟨powerIntervalFromScaled (374603689129300863/250000000000000000:ℚ) (18069376687887,18085118673380), powerIntervalFromScaled (322201431758508707/200000000000000000:ℚ) (20089814595282,20110454001210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (37487182142687,37718292029936), powerIntervalFromScaled (11937/6400:ℚ) (38197744789689,38436592104729)⟩,⟨powerIntervalFromScaled (482228143352000863/250000000000000000:ℚ) (26145784948274,26182797859780), powerIntervalFromScaled (410867535632588707/200000000000000000:ℚ) (28669974659192,28714455831895)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36217077899624,36434515982667), powerIntervalFromScaled (751268344619/411159552000:ℚ) (36545770039932,36766726476287)⟩,⟨powerIntervalFromScaled (1787231156545304043/1000000000000000000:ℚ) (23384660185106,23413917736313), powerIntervalFromScaled (1858436724143410457/1000000000000000000:ℚ) (24760147758681,24793211905615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34128017779477,34323427593905)⟩,⟨powerIntervalFromScaled (1546640021671504043/1000000000000000000:ℚ) (18926462542828,18944243378210), powerIntervalFromScaled (1614106835905210457/1000000000000000000:ℚ) (20146389204786,20167170207431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (38197744789689,38436592104729), powerIntervalFromScaled (119889/64000:ℚ) (38555703523464,38798472321667)⟩,⟨powerIntervalFromScaled (1985297845551804043/1000000000000000000:ℚ) (27271430966128,27311731818288), powerIntervalFromScaled (2061611308681410457/1000000000000000000:ℚ) (28818600942307,28863532375433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (36545770039932,36766726476287), powerIntervalFromScaled (3772093409/2055797760:ℚ) (36876051082688,37100556878530)⟩,⟨powerIntervalFromScaled (902632328363199/500000000000000:ℚ) (23730659366184,23760863480045), powerIntervalFromScaled (1877113243297445897/1000000000000000000:ℚ) (25125021020228,25159114128989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34128017779477,34323427593905), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016)⟩,⟨powerIntervalFromScaled (781744715340449/500000000000000:ℚ) (19228868203152,19247382210274), powerIntervalFromScaled (1631575550946045897/1000000000000000000:ℚ) (20466163669991,20487749402503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119889/64000:ℚ) (38555703523464,38798472321667), powerIntervalFromScaled (15051/8000:ℚ) (38915448748458,39162174345390)⟩,⟨powerIntervalFromScaled (1003129002539799/500000000000000:ℚ) (27693679605805,27735231665203), powerIntervalFromScaled (2083274989983445897/1000000000000000000:ℚ) (29262705092957,29308988650755)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (36876051082688,37100556878530), powerIntervalFromScaled (252523006327/137053184000:ℚ) (37207922025545,37436008274345)⟩,⟨powerIntervalFromScaled (227911510869295373/125000000000000000:ℚ) (24078145153111,24109307390462), powerIntervalFromScaled (947892648848519913/500000000000000000:ℚ) (25491491064954,25526625511396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34766465260444,34968545108652)⟩,⟨powerIntervalFromScaled (197541501598320373/125000000000000000:ℚ) (19532662991847,19551920604241), powerIntervalFromScaled (824519490563869913/500000000000000000:ℚ) (20787429684151,20809831324507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (38915448748458,39162174345390), powerIntervalFromScaled (120927/64000:ℚ) (39276981622606,39527699435471)⟩,⟨powerIntervalFromScaled (253403981691420373/125000000000000000:ℚ) (28118253305252,28161073044556), powerIntervalFromScaled (1052477206904819913/500000000000000000:ℚ) (29709277527327,29756930758706)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (37207922025545,37436008274345), powerIntervalFromScaled (380359678081/205579776000:ℚ) (37541383862619,37773081744886)⟩,⟨powerIntervalFromScaled (1841313310034578061/1000000000000000000:ℚ) (24427104738118,24459236611534), powerIntervalFromScaled (23930659222035441/12500000000000000:ℚ) (25859544805364,25895732916866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34766465260444,34968545108652), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078)⟩,⟨powerIntervalFromScaled (1597167633524478061/1000000000000000000:ℚ) (19837833961050,19857845566515), powerIntervalFromScaled (20831212247275441/12500000000000000:ℚ) (21110174037394,21133402717569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (39276981622606,39527699435471), powerIntervalFromScaled (60723/32000:ℚ) (39640303299606,39895048846929)⟩,⟨powerIntervalFromScaled (2048219269740678061/1000000000000000000:ℚ) (28545142178976,28589246052797), powerIntervalFromScaled (26583118099589191/12500000000000000:ℚ) (30158308265327,30207348702813)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (37541383862619,37773081744886), powerIntervalFromScaled (763869693343/411159552000:ℚ) (37876437584518,38111778367532)⟩,⟨powerIntervalFromScaled (1859328190329480233/1000000000000000000:ℚ) (24777525441893,24810638415737), powerIntervalFromScaled (483278853902695571/250000000000000000:ℚ) (26229169281459,26266423336943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35411246254134,35620118230563)⟩,⟨powerIntervalFromScaled (1613996159966380233/1000000000000000000:ℚ) (20144368305848,20165144246482), powerIntervalFromScaled (420987350478470571/250000000000000000:ℚ) (21434383661283,21458450467271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (39640303299606,39895048846929), powerIntervalFromScaled (24393/12800:ℚ) (40005414928957,40264223830269)⟩,⟨powerIntervalFromScaled (2069220134028180233/1000000000000000000:ℚ) (28974336463766,29019740908648), powerIntervalFromScaled (537089990471120571/250000000000000000:ℚ) (30609787448040,30660232607744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (37876437584518,38111778367532), powerIntervalFromScaled (63918335877/34263296000:ℚ) (38213084178371,38452099215924)⟩,⟨powerIntervalFromScaled (1877336593727746507/1000000000000000000:ℚ) (25129394710719,25163500201184), powerIntervalFromScaled (1951773185020090079/1000000000000000000:ℚ) (26600351657956,26638683887907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35411246254134,35620118230563), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413)⟩,⟨powerIntervalFromScaled (1630817460689346507/1000000000000000000:ℚ) (20452253360792,20473803933034), powerIntervalFromScaled (1701396104168990079/1000000000000000000:ℚ) (21760045625430,21784961597254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (40005414928957,40264223830269), powerIntervalFromScaled (30621/16000:ℚ) (40372317655987,40635225631513)⟩,⟨powerIntervalFromScaled (2090234328171646507/1000000000000000000:ℚ) (29405826515780,29452547950193), powerIntervalFromScaled (2170085826578990079/1000000000000000000:ℚ) (31063705334869,31115572716463)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (38213084178371,38452099215924), powerIntervalFromScaled (154034073541/82231910400:ℚ) (38551324627851,38794045359989)⟩,⟨powerIntervalFromScaled (75813535504624743/40000000000000000:ℚ) (25482700113724,25517809488879), powerIntervalFromScaled (78817036056013217/40000000000000000:ℚ) (26973079221556,27012501808047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36062368885778,36278155794001)⟩,⟨powerIntervalFromScaled (65905256229876743/40000000000000000:ℚ) (20761476596549,20783812051215), powerIntervalFromScaled (68753477792061217/40000000000000000:ℚ) (22087147134209,22112923265940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (40372317655987,40635225631513), powerIntervalFromScaled (123003/64000:ℚ) (40741012621892,41008055492238)⟩,⟨powerIntervalFromScaled (84450469415088743/40000000000000000:ℚ) (29839602807744,29887657632080), powerIntervalFromScaled (87673076585009217/40000000000000000:ℚ) (31520052300792,31573359387476)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (38551324627851,38794045359989), powerIntervalFromScaled (386660352443/205579776000:ℚ) (38891159913203,39137617865969)⟩,⟨powerIntervalFromScaled (1913333440847063649/1000000000000000000:ℚ) (25837429340185,25873553920025), powerIntervalFromScaled (124317088859996441/62500000000000000:ℚ) (27347339378324,27387864455039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36062368885778,36278155794001), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796)⟩,⟨powerIntervalFromScaled (1664437866639763649/1000000000000000000:ℚ) (21072025616649,21095156158976), powerIntervalFromScaled (108516986477665191/62500000000000000:ℚ) (22415675523590,22442322763368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (40741012621892,41008055492238), powerIntervalFromScaled (61761/32000:ℚ) (41111500963764,41382714649610)⟩,⟨powerIntervalFromScaled (2132302240251163649/1000000000000000000:ℚ) (30275655926236,30325060522799), powerIntervalFromScaled (138348943757752691/62500000000000000:ℚ) (31978818833690,32033583092165)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (38891159913203,39137617865969), powerIntervalFromScaled (258823680689/137053184000:ℚ) (39232591011270,39482817796449)⟩,⟨powerIntervalFromScaled (4828304059290599/2500000000000000:ℚ) (26193570196952,26230721253443), powerIntervalFromScaled (2007715604675543287/1000000000000000000:ℚ) (27723119651140,27764759303402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36719841222034,36942666570396)⟩,⟨powerIntervalFromScaled (4203091790721349/2500000000000000:ℚ) (21383888154374,21407823944060), powerIntervalFromScaled (1753700482070243287/1000000000000000000:ℚ) (22745618258088,22773147508140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (41111500963764,41382714649610), powerIntervalFromScaled (124041/64000:ℚ) (41483783814622,41759204336417)⟩,⟨powerIntervalFromScaled (5383389321930849/2500000000000000:ℚ) (30713976569058,30764747302066), powerIntervalFromScaled (2235354258672343287/1000000000000000000:ℚ) (32439995531765,32496234412213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (39232591011270,39482817796449), powerIntervalFromScaled (48726336203/25697472000:ℚ) (39575618895519,39829646210383)⟩,⟨powerIntervalFromScaled (389860561585997127/200000000000000000:ℚ) (26551110605935,26589299363066), powerIntervalFromScaled (2026352310262157311/1000000000000000000:ℚ) (28100407677243,28143173942037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36719841222034,36942666570396), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557)⟩,⟨powerIntervalFromScaled (339605565801277127/200000000000000000:ℚ) (21697052069736,21721803220984), powerIntervalFromScaled (1771122902979557311/1000000000000000000:ℚ) (23076962927816,23105385044481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (41483783814622,41759204336417), powerIntervalFromScaled (1557/800:ℚ) (41857862303450,42137525781105)⟩,⟨powerIntervalFromScaled (434884417653037127/200000000000000000:ℚ) (31154555542690,31206708758270), powerIntervalFromScaled (2257140267334357311/1000000000000000000:ℚ) (32903573101057,32961304037114)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (39575618895519,39829646210383), powerIntervalFromScaled (782771716429/411159552000:ℚ) (39920244536064,40178104163123)⟩,⟨powerIntervalFromScaled (1967276866581553433/1000000000000000000:ℚ) (26910038601687,26949276235520), powerIntervalFromScaled (2044983400144772417/1000000000000000000:ℚ) (28479191205852,28523096071859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221)⟩,⟨powerIntervalFromScaled (1714811080472953433/1000000000000000000:ℚ) (22011505346570,22037081928135), powerIntervalFromScaled (1788538910754572417/1000000000000000000:ℚ) (23409697245642,23439023039393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (41857862303450,42137525781105), powerIntervalFromScaled (125079/64000:ℚ) (42233737555219,42517680207807)⟩,⟨powerIntervalFromScaled (2195501207374653433/1000000000000000000:ℚ) (31597383759852,31650935786037), powerIntervalFromScaled (2278941004613172417/1000000000000000000:ℚ) (33369542353030,33428782761763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (39920244536064,40178104163123), powerIntervalFromScaled (26197401787/13705318400:ℚ) (40266468899694,40528192706445)⟩,⟨powerIntervalFromScaled (397048734824942979/200000000000000000:ℚ) (27270342329054,27310639967775), powerIntervalFromScaled (515902184357284033/250000000000000000:ℚ) (28859458095842,28904513503466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545)⟩,⟨powerIntervalFromScaled (346317269541802979/200000000000000000:ℚ) (22327236089733,22353648124965), powerIntervalFromScaled (451487092809784033/250000000000000000:ℚ) (23743809044418,23774049279891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (42233737555219,42517680207807), powerIntervalFromScaled (62799/32000:ℚ) (42611410690926,42899668836383)⟩,⟨powerIntervalFromScaled (443318595208042979/200000000000000000:ℚ) (32042452237115,32097419383845), powerIntervalFromScaled (575189087605734033/250000000000000000:ℚ) (33837894202229,33898661484118)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (40266468899694,40528192706445), powerIntervalFromScaled (789072390791/411159552000:ℚ) (40614292949896,40879912888575)⟩,⟨powerIntervalFromScaled (500800776587036089/250000000000000000:ℚ) (27632010040887,27673378764859), powerIntervalFromScaled (2082228186675261819/1000000000000000000:ℚ) (29241196313523,29287414154922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935)⟩,⟨powerIntervalFromScaled (437088377262586089/250000000000000000:ℚ) (22644232522359,22671489989255), powerIntervalFromScaled (1823351151711261819/1000000000000000000:ℚ) (24079286274354,24110451670373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (42611410690926,42899668836383), powerIntervalFromScaled (126117/64000:ℚ) (42990882827620,43283492882445)⟩,⟨powerIntervalFromScaled (559424321367836089/250000000000000000:ℚ) (32489752092591,32546150651714), powerIntervalFromScaled (2322586186062261819/1000000000000000000:ℚ) (34308619664025,34370931202939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (40614292949896,40879912888575), powerIntervalFromScaled (198055681993/102789888000:ℚ) (40963717646880,41233265754214)⟩,⟨powerIntervalFromScaled (1010577520175834473/500000000000000000:ℚ) (27995030095857,28037480937674), powerIntervalFromScaled (2100841613869932123/1000000000000000000:ℚ) (29624393930459,29671786049579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067)⟩,⟨powerIntervalFromScaled (882556222062584473/500000000000000000:ℚ) (22962482983273,22990595814520), powerIntervalFromScaled (1840747120855232123/1000000000000000000:ℚ) (24416117000418,24448218230023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (42990882827620,43283492882445), powerIntervalFromScaled (31659/16000:ℚ) (43372155078435,43669153557394)⟩,⟨powerIntervalFromScaled (1129407014062034473/500000000000000000:ℚ) (32939274543726,32997120788996), powerIntervalFromScaled (2344430394187932123/1000000000000000000:ℚ) (34781709852419,34845583015602)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (40963717646880,41233265754214), powerIntervalFromScaled (265124355051/137053184000:ℚ) (41314743947601,41588252344569)⟩,⟨powerIntervalFromScaled (203909935452170403/100000000000000000:ℚ) (28359390956302,28402934900840), powerIntervalFromScaled (33116388850023343/15625000000000000:ℚ) (30009039121378,30057617313984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921)⟩,⟨powerIntervalFromScaled (178186303382900403/100000000000000000:ℚ) (23281975924422,23310954007451), powerIntervalFromScaled (29033377324010843/15625000000000000:ℚ) (24754289399868,24787337090347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (43372155078435,43669153557394), powerIntervalFromScaled (25431/12800:ℚ) (43755228552615,44056652068453)⟩,⟨powerIntervalFromScaled (227994309767720403/100000000000000000:ℚ) (33391010905123,33450321092205), powerIntervalFromScaled (36973263418592093/15625000000000000:ℚ) (35257155977930,35322608115980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (41314743947601,41588252344569), powerIntervalFromScaled (399261701167/205579776000:ℚ) (41667372805787,41944873697370)⟩,⟨powerIntervalFromScaled (205703592850841849/100000000000000000:ℚ) (28725081186161,28769729170635), powerIntervalFromScaled (534512468258369749/250000000000000000:ℚ) (30395120162115,30444896175828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805)⟩,⟨powerIntervalFromScaled (179860516030261849/100000000000000000:ℚ) (23602699908438,23632553085473), powerIntervalFromScaled (468879526694244749/250000000000000000:ℚ) (25093791759837,25127796492757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (43755228552615,44056652068453), powerIntervalFromScaled (63837/32000:ℚ) (44140104355548,44445989618692)⟩,⟨powerIntervalFromScaled (230108438900981849/100000000000000000:ℚ) (33844952586454,33905742952926), powerIntervalFromScaled (597040366291419749/250000000000000000:ℚ) (35734949345516,35801997792369)⟩⟩])

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (237/256:ℚ) (8465606980755,8472137946502)⟩ ![
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (41667372805787,41944873697370), powerIntervalFromScaled (533399047283/274106368000:ℚ) (41844288491093,42123797733036)⟩,⟨powerIntervalFromScaled (1041826378244807981/500000000000000000:ℚ) (29270468330589,29316775613367), powerIntervalFromScaled (1069355566247013199/500000000000000000:ℚ) (30408873950963,30458692770086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39242050593233,39492381995983)⟩,⟨powerIntervalFromScaled (912013410097907981/500000000000000000:ℚ) (24092341294230,24123542832738), powerIntervalFromScaled (937784779394363199/500000000000000000:ℚ) (25094798885072,25128806467165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (44140104355548,44445989618692), powerIntervalFromScaled (255867/128000:ℚ) (44333218474684,44641348408338)⟩,⟨powerIntervalFromScaled (1165462955732857981/500000000000000000:ℚ) (34488994972051,34551900783007), powerIntervalFromScaled (1195233100012113199/500000000000000000:ℚ) (35785413241679,35852630841585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8465606980755,8472137946502), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (41844288491093,42123797733036), powerIntervalFromScaled (9431455759/4837171200:ℚ) (42021605171961,42303130846903)⟩,⟨powerIntervalFromScaled (20926562117337617/10000000000000000:ℚ) (29455685272883,29502559490785), powerIntervalFromScaled (429593010215507881/200000000000000000:ℚ) (30601556172622,30651975633284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39242050593233,39492381995983), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386)⟩,⟨powerIntervalFromScaled (18324324219477617/10000000000000000:ℚ) (24254938311474,24286590868710), powerIntervalFromScaled (376842694985167881/200000000000000000:ℚ) (25264176927366,25298664529599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (44333218474684,44641348408338), powerIntervalFromScaled (128193/64000:ℚ) (44526783588795,44837167407066)⟩,⟨powerIntervalFromScaled (23415492100928617/10000000000000000:ℚ) (34719193398969,34782859653767), powerIntervalFromScaled (480273741418767881/200000000000000000:ℚ) (36024436976377,36092457200008)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (239/256:ℚ) (8620672389796,8626598024996)⟩ ![
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (42021605171961,42303130846903), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42199322966710,42482873167723)⟩,⟨powerIntervalFromScaled (525414421128831519/250000000000000000:ℚ) (29641230604237,29688674486495), powerIntervalFromScaled (215721730475406927/100000000000000000:ℚ) (30794588322917,30845611312124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386), powerIntervalFromScaled (103961126973/54821273600:ℚ) (39585122625293,39839255435031)⟩,⟨powerIntervalFromScaled (460208965503006519/250000000000000000:ℚ) (24417839050315,24449945082080), powerIntervalFromScaled (189285553148486927/100000000000000000:ℚ) (25433878534152,25468848754480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (44526783588795,44837167407066), powerIntervalFromScaled (51381/25600:ℚ) (44720799834984,45033446764109)⟩,⟨powerIntervalFromScaled (588043881549681519/250000000000000000:ℚ) (34949941436950,35014372213222), powerIntervalFromScaled (241227466439266927/100000000000000000:ℚ) (36264039527334,36332866668995)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8620672389796,8626598024996), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42199322966710,42482873167723), powerIntervalFromScaled (33534336529/17131648000:ℚ) (42377441993461,42663024824033)⟩,⟨powerIntervalFromScaled (2110657160191092653/1000000000000000000:ℚ) (29827102928403,29875119198288), powerIntervalFromScaled (541616969419598719/250000000000000000:ℚ) (30987968976261,31039598375036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (39585122625293,39839255435031), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713)⟩,⟨powerIntervalFromScaled (1849237126049392653/1000000000000000000:ℚ) (24581042117704,24613604074147), powerIntervalFromScaled (475373928236598719/250000000000000000:ℚ) (25603902284091,25639357714788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (44720799834984,45033446764109), powerIntervalFromScaled (16089/8000:ℚ) (44915267350116,45230186628443)⟩,⟨powerIntervalFromScaled (2362804847018492653/1000000000000000000:ℚ) (35181238043797,35246437416906), powerIntervalFromScaled (605796014529848719/250000000000000000:ℚ) (36504219844267,36573858196183)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (241/256:ℚ) (8777250373182,8782551722141)⟩ ![
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (42377441993461,42663024824033), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (42555962370138,42843585944162)⟩,⟨powerIntervalFromScaled (2119654624191981571/1000000000000000000:ℚ) (30013300855028,30061892229857), powerIntervalFromScaled (2175716754085423361/1000000000000000000:ℚ) (31181696712942,31233935396327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39929792440417,40187758442002)⟩,⟨powerIntervalFromScaled (1857636199793481571/1000000000000000000:ℚ) (24744546126970,24777566452588), powerIntervalFromScaled (1910134003869423361/1000000000000000000:ℚ) (25774246762185,25810189989847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (44915267350116,45230186628443), powerIntervalFromScaled (257943/128000:ℚ) (45110186270823,45427387148793)⟩,⟨powerIntervalFromScaled (2373437159857481571/1000000000000000000:ℚ) (35413082182795,35479054225833), powerIntervalFromScaled (2434096874548523361/1000000000000000000:ℚ) (36744976882348,36815430734663)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8777250373182,8782551722141), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (42555962370138,42843585944162), powerIntervalFromScaled (807974413877/411159552000:ℚ) (42734884214469,43024556656225)⟩,⟨powerIntervalFromScaled (1064325031011292851/500000000000000000:ℚ) (30199822999601,30248992190740), powerIntervalFromScaled (1092481959144569521/500000000000000000:ℚ) (31375770119064,31428620956124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39929792440417,40187758442002), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248)⟩,⟨powerIntervalFromScaled (933016534525242851/500000000000000000:ℚ) (24908349697755,24941830831399), powerIntervalFromScaled (959385194445719521/500000000000000000:ℚ) (25944910559726,25981344165272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (45110186270823,45427387148793), powerIntervalFromScaled (129231/64000:ℚ) (45305556733500,45625048473632)⟩,⟨powerIntervalFromScaled (1192036226045542851/500000000000000000:ℚ) (35645472822660,35712221606454), powerIntervalFromScaled (1222506550014919521/500000000000000000:ℚ) (36986309602146,37057583242925)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (243/256:ℚ) (8935342949056,8940000906158)⟩ ![
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (42734884214469,43024556656225), powerIntervalFromScaled (107939944329/54821273600:ℚ) (42914207643986,43205937088130)⟩,⟨powerIntervalFromScaled (1068821729630184249/500000000000000000:ℚ) (30386667983398,30436417696265), powerIntervalFromScaled (87768374187287029/40000000000000000:ℚ) (31570187786494,31623653640317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40276061005299,40537892068576)⟩,⟨powerIntervalFromScaled (937213859849184249/500000000000000000:ℚ) (25072451455952,25106395830828), powerIntervalFromScaled (77096194109071029/40000000000000000:ℚ) (26115892274217,26152818832892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (45305556733500,45625048473632), powerIntervalFromScaled (258981/128000:ℚ) (45501378874313,45823170751183)⟩,⟨powerIntervalFromScaled (1197355355581734249/500000000000000000:ℚ) (35878408937476,35945938530582), powerIntervalFromScaled (98237308839499029/40000000000000000:ℚ) (37228216969573,37300314684796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8935342949056,8940000906158), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (42914207643986,43205937088130), powerIntervalFromScaled (405562375529/205579776000:ℚ) (43093932776028,43387727367573)⟩,⟨powerIntervalFromScaled (429326960311042583/200000000000000000:ℚ) (30573834433425,30624167367494), powerIntervalFromScaled (68857907741725123/31250000000000000:ℚ) (31764948312812,31819032040512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40276061005299,40537892068576), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891)⟩,⟨powerIntervalFromScaled (376564027537302583/200000000000000000:ℚ) (25236850033640,25271260077316), powerIntervalFromScaled (60501168130218873/31250000000000000:ℚ) (26287190509325,26324612590701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (45501378874313,45823170751183), powerIntervalFromScaled (519/256:ℚ) (45697652829192,46021754129418)⟩,⟨powerIntervalFromScaled (481070384917582583/200000000000000000:ℚ) (36111889506658,36180203975366), powerIntervalFromScaled (19272310343122687/7812500000000000:ℚ) (37470697955831,37543624029397)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (245/256:ℚ) (9094952121541,9098947432133)⟩ ![
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (43093932776028,43387727367573), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43274059727738,43569927622043)⟩,⟨powerIntervalFromScaled (2155624074628593723/1000000000000000000:ℚ) (30761320982365,30812239831170), powerIntervalFromScaled (2212694981995626617/1000000000000000000:ℚ) (31960050301242,32014754753961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891), powerIntervalFromScaled (526106309227/274106368000:ℚ) (40623929283337,40889657362879)⟩,⟨powerIntervalFromScaled (1891210309034793723/1000000000000000000:ℚ) (25401544069020,25436422203427), powerIntervalFromScaled (1944667956079226617/1000000000000000000:ℚ) (26458803874802,26496724042781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (45697652829192,46021754129418), powerIntervalFromScaled (260019/128000:ℚ) (45894378733839,46220798756061)⟩,⟨powerIntervalFromScaled (2415996079944993723/1000000000000000000:ℚ) (36345913514869,36415016923200), powerIntervalFromScaled (2477782095397426617/1000000000000000000:ℚ) (37713751537347,37787510251071)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9094952121541,9098947432133), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43274059727738,43569927622043), powerIntervalFromScaled (271425029413/137053184000:ℚ) (43454588616069,43752537978821)⟩,⟨powerIntervalFromScaled (33822051004266437/15625000000000000:ℚ) (30949126268525,31000633719663), powerIntervalFromScaled (2221935142088042971/1000000000000000000:ℚ) (32155492360622,32210820383535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (40623929283337,40889657362879), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005)⟩,⟨powerIntervalFromScaled (59362444369779749/31250000000000000:ℚ) (25566532206353,25601880847788), powerIntervalFromScaled (1953296565406442971/1000000000000000000:ℚ) (26630730986439,26669151799257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (45894378733839,46220798756061), powerIntervalFromScaled (130269/64000:ℚ) (46091556723722,46420304778587)⟩,⟨powerIntervalFromScaled (75832598902598499/31250000000000000:ℚ) (36580479951995,36650376361704), powerIntervalFromScaled (2488711822064642971/1000000000000000000:ℚ) (37957376695739,38031972329352)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (247/256:ℚ) (9256079880949,9259393142221)⟩ ![
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (43454588616069,43752537978821), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (43635519557777,43935558564981)⟩,⟨powerIntervalFromScaled (2173596356351780051/1000000000000000000:ℚ) (31137248935787,31189347670922), powerIntervalFromScaled (2231173512712431389/1000000000000000000:ℚ) (32351273105332,32407227537648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40973398234649,41243055369517)⟩,⟨powerIntervalFromScaled (1907983856240180051/1000000000000000000:ℚ) (25731813095898,25767634655029), powerIntervalFromScaled (1961923193166031389/1000000000000000000:ℚ) (26802970465997,26841894476224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (46091556723722,46420304778587), powerIntervalFromScaled (261057/128000:ℚ) (46289186934084,46620272344226)⟩,⟨powerIntervalFromScaled (2437293167117080051/1000000000000000000:ℚ) (36815587813069,36886281283643), powerIntervalFromScaled (2499644890636931389/1000000000000000000:ℚ) (38201572417749,38277009248898)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9256079880949,9259393142221), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (43635519557777,43935558564981), powerIntervalFromScaled (40871271271/20557977600:ℚ) (43816852669431,44118989507390)⟩,⟨powerIntervalFromScaled (2182579336797357883/1000000000000000000:ℚ) (31325687633542,31378380328408), powerIntervalFromScaled (2240410078644262219/1000000000000000000:ℚ) (32547391155255,32603974830220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40973398234649,41243055369517), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444)⟩,⟨powerIntervalFromScaled (1916367204484557883/1000000000000000000:ℚ) (25897385393856,25933682275725), powerIntervalFromScaled (1970547824449662219/1000000000000000000:ℚ) (26975520941148,27014950695693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (46289186934084,46620272344226), powerIntervalFromScaled (32697/16000:ℚ) (46487269499934,46820701599960)⟩,⟨powerIntervalFromScaled (2447946074428057883/1000000000000000000:ℚ) (37051236098238,37122730686902), powerIntervalFromScaled (2510581287901262219/1000000000000000000:ℚ) (38446337695198,38522619999444)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (249/256:ℚ) (9418728203993,9421339865839)⟩ ![
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (43816852669431,44118989507390), powerIntervalFromScaled (546000396007/274106368000:ℚ) (43998588067405,44302830932711)⟩,⟨powerIntervalFromScaled (2191560191612301809/1000000000000000000:ℚ) (31514441016667,31567730341073), powerIntervalFromScaled (1124822412366722269/500000000000000000:ℚ) (32743845135721,32801060880618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41324468816103,41598087129598)⟩,⟨powerIntervalFromScaled (1924748250862201809/1000000000000000000:ℚ) (26063247762308,26100022366333), powerIntervalFromScaled (989585222211072269/500000000000000000:ℚ) (27148381045417,27188319085527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (46487269499934,46820701599960), powerIntervalFromScaled (52419/25600:ℚ) (46685804556056,47021592692526)⟩,⟨powerIntervalFromScaled (2458601874662601809/1000000000000000000:ℚ) (37287423812700,37359723574408), powerIntervalFromScaled (1260760500357472269/500000000000000000:ℚ) (38691671524928,38768803575747)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9418728203993,9421339865839), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (43998588067405,44302830932711), powerIntervalFromScaled (820575762601/411159552000:ℚ) (44180725867885,44487082967399)⟩,⟨powerIntervalFromScaled (2200538906867249687/1000000000000000000:ℚ) (31703507745442,31757396363276), powerIntervalFromScaled (2258877735903813383/1000000000000000000:ℚ) (32940633677456,32998484313612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41324468816103,41598087129598), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576)⟩,⟨powerIntervalFromScaled (1933126981737049687/1000000000000000000:ℚ) (26229398869158,26266653589140), powerIntervalFromScaled (1987791038321513383/1000000000000000000:ℚ) (27321549418129,27361998279394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (46685804556056,47021592692526), powerIntervalFromScaled (131307/64000:ℚ) (46884792237008,47222945768417)⟩,⟨powerIntervalFromScaled (2469260555732349687/1000000000000000000:ℚ) (37524149966657,37597258954101), powerIntervalFromScaled (2532464016005613383/1000000000000000000:ℚ) (38937572908765,39015558977545)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (251/256:ℚ) (9582899053986,9584789419852)⟩ ![
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (44180725867885,44487082967399), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44363266186865,44671745737708)⟩,⟨powerIntervalFromScaled (552378867175302453/250000000000000000:ℚ) (31892886485526,31947377054756), powerIntervalFromScaled (567027199288147323/250000000000000000:ℚ) (33137755416538,33196243759323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41677141981336,41954753680760)⟩,⟨powerIntervalFromScaled (485375845884927453/250000000000000000:ℚ) (26395837388068,26433574612192), powerIntervalFromScaled (499102397864447323/250000000000000000:ℚ) (27495024704346,27535986916702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (46884792237008,47222945768417), powerIntervalFromScaled (263133/128000:ℚ) (47084232677118,47424760973883)⟩,⟨powerIntervalFromScaled (619980526403377453/250000000000000000:ℚ) (37761413575268,37835335838875), powerIntervalFromScaled (635852580192522323/250000000000000000:ℚ) (39184040853456,39262885209499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9582899053986,9584789419852), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44363266186865,44671745737708), powerIntervalFromScaled (137287683297/68526592000:ℚ) (44546209140153,44856819369688)⟩,⟨powerIntervalFromScaled (554622465830064691/250000000000000000:ℚ) (32082575907886,32137671080566), powerIntervalFromScaled (1138668996774926383/500000000000000000:ℚ) (33335208994349,33394337853180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41677141981336,41954753680760), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314)⟩,⟨powerIntervalFromScaled (487469360691839691/250000000000000000:ℚ) (26562561998412,26600784109251), powerIntervalFromScaled (1002513044606226383/500000000000000000:ℚ) (27668805554812,27710283642539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (47084232677118,47424760973883), powerIntervalFromScaled (65913/32000:ℚ) (47284126010492,47627038454930)⟩,⟨powerIntervalFromScaled (622646628086389691/250000000000000000:ℚ) (37999213658586,38073953246519), powerIntervalFromScaled (1277179951037026383/500000000000000000:ℚ) (39431074370631,39510781281150)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767)⟩ ![
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (44546209140153,44856819369688), powerIntervalFromScaled (330120507349/164463820800:ℚ) (44729554843365,45042303989185)⟩,⟨powerIntervalFromScaled (2227462076998254177/1000000000000000000:ℚ) (32272574688780,32328277111054), powerIntervalFromScaled (2286565310237416579/1000000000000000000:ℚ) (33532993057516,33592765235862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42031418680783,42313056057192)⟩,⟨powerIntervalFromScaled (1958249145983554177/1000000000000000000:ℚ) (26729571385224,26768280759742), powerIntervalFromScaled (2013640517038116579/1000000000000000000:ℚ) (27842890625899,27884887107631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (47284126010492,47627038454930), powerIntervalFromScaled (264171/128000:ℚ) (47484472371009,47829778357323)⟩,⟨powerIntervalFromScaled (2501253764032154177/1000000000000000000:ℚ) (38237549241541,38313110199699), powerIntervalFromScaled (2565312747051216579/1000000000000000000:ℚ) (39678672476744,39759246206865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (44729554843365,45042303989185), powerIntervalFromScaled (826876436963/411159552000:ℚ) (44913303411931,45228199721844)⟩,⟨powerIntervalFromScaled (447286419214886087/200000000000000000:ℚ) (32462881509667,32519193821773), powerIntervalFromScaled (1147895366214562889/500000000000000000:ℚ) (33731106257886,33791524553265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42031418680783,42313056057192), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133)⟩,⟨powerIntervalFromScaled (393323695963246087/200000000000000000:ℚ) (26896864239118,26936063248675), powerIntervalFromScaled (1011126430229012889/500000000000000000:ℚ) (28017278579561,28059795968283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (47484472371009,47829778357323), powerIntervalFromScaled (26469/12800:ℚ) (47685271892325,48032980826588)⟩,⟨powerIntervalFromScaled (502384769767766087/200000000000000000:ℚ) (38476419353850,38552805725869), powerIntervalFromScaled (1288134421451762889/500000000000000000:ℚ) (39926834193050,40008279005811)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908)⟩ ![
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (44913303411931,45228199721844), powerIntervalFromScaled (32488298257/16123904000:ℚ) (45097454961095,45414506693109)⟩,⟨powerIntervalFromScaled (561349976738612437/250000000000000000:ℚ) (32653495057201,32710419893473), powerIntervalFromScaled (576253561352291537/250000000000000000:ℚ) (33929547252453,33990614456440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42387299861696,42672995289664)⟩,⟨powerIntervalFromScaled (493746357739762437/250000000000000000:ℚ) (27064439256268,27104130266623), powerIntervalFromScaled (507715776266166537/250000000000000000:ℚ) (28191968083262,28235008886313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (47685271892325,48032980826588), powerIntervalFromScaled (265209/128000:ℚ) (47886524707875,48236646008007)⟩,⟨powerIntervalFromScaled (630649188748462437/250000000000000000:ℚ) (38715823030005,38793038857259), powerIntervalFromScaled (646807044224741537/250000000000000000:ℚ) (40175558545516,40257878701865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (45097454961095,45414506693109), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45282009605913,45601225028223)⟩,⟨powerIntervalFromScaled (1127182748054637231/500000000000000000:ℚ) (32844414023163,32901954012036), powerIntervalFromScaled (9256943338129159/4000000000000000:ℚ) (34128314703329,34190033601558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42387299861696,42672995289664), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (991674993084687231/500000000000000000:ℚ) (27232295138329,27272480509644), powerIntervalFromScaled (8157884946080359/4000000000000000:ℚ) (28366957809938,28410524529016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (47886524707875,48236646008007), powerIntervalFromScaled (519/250:ℚ) (48088230950868,48440774046628)⟩,⟨powerIntervalFromScaled (1266636235393637231/500000000000000000:ℚ) (38955759309218,39033808630817), powerIntervalFromScaled (10392762945491159/4000000000000000:ℚ) (40424844564821,40508044323616)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T0Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T0Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T0Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T0Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T0Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T0Pack4Fast.wy smallRowParametersB5T0Pack4Fast.wz smallRowParametersB5T0Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T1Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5067890273129/8000000000000:ℚ),(4056354273129/8000000000000:ℚ),(63901/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (232871063/1606092000:ℚ) (154349572374,157359142223)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20742336927,21344188104), powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131008619281349853/250000000000000000:ℚ) (3879980685135,3885383312537)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (154349572374,157359142223), powerIntervalFromScaled (882523/3212184:ℚ) (613874134886,621856357874)⟩,⟨powerIntervalFromScaled (457969164274394543/1000000000000000000:ℚ) (3184825559792,3190185794261), powerIntervalFromScaled (703662377051380397/1000000000000000000:ℚ) (5975455227610,5979979146978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085)⟩,⟨powerIntervalFromScaled (403738452953294543/1000000000000000000:ℚ) (2647834676814,2653011035501), powerIntervalFromScaled (671089432279380397/1000000000000000000:ℚ) (5574592731055,5579382561776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503), powerIntervalFromScaled (1066432811/3212184000:ℚ) (923947854938,934191971666)⟩,⟨powerIntervalFromScaled (426735602895194543/1000000000000000000:ℚ) (2871704517399,2876975319139), powerIntervalFromScaled (687423437443080397/1000000000000000000:ℚ) (5774504493139,5779166822443)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (613874134886,621856357874), powerIntervalFromScaled (1090913437/3212184000:ℚ) (970371724796,980907905249)⟩,⟨powerIntervalFromScaled (61908162335151787/100000000000000000:ℚ) (4953206986046,4958324081910), powerIntervalFromScaled (740874983671295433/1000000000000000000:ℚ) (6444083771439,6448246897269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500)⟩,⟨powerIntervalFromScaled (55501023702641787/100000000000000000:ℚ) (4220571123681,4225925378928), powerIntervalFromScaled (687004724228595433/1000000000000000000:ℚ) (5769351997655,5774017742322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (923947854938,934191971666), powerIntervalFromScaled (79676453/200761500:ℚ) (1358573221698,1371186581366)⟩,⟨powerIntervalFromScaled (58005375573981787/100000000000000000:ℚ) (4502497418282,4507780910799), powerIntervalFromScaled (709867611666095433/1000000000000000000:ℚ) (6052816805037,6057284775037)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (970371724796,980907905249), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (328771095541379061/500000000000000000:ℚ) (5410494229746,5415380866582), powerIntervalFromScaled (389162560980963229/500000000000000000:ℚ) (6926889826889,6930628894305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686)⟩,⟨powerIntervalFromScaled (292147904779929061/500000000000000000:ℚ) (4550822270648,4556090983159), powerIntervalFromScaled (357283208026963229/500000000000000000:ℚ) (6111607266010,6116031745518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1358573221698,1371186581366), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (305254950117129061/500000000000000000:ℚ) (4853051523996,4858211005722), powerIntervalFromScaled (369752486135863229/500000000000000000:ℚ) (6426632557010,6430810038985)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (561399637/1284873600:ℚ) (1672204233932,1686107272127)⟩,⟨powerIntervalFromScaled (704996489241681199/1000000000000000000:ℚ) (5992061130510,5996573163513), powerIntervalFromScaled (766640527148941439/1000000000000000000:ℚ) (6775065979927,6778943892684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547)⟩,⟨powerIntervalFromScaled (627434753999681199/1000000000000000000:ℚ) (5051430914644,5056503551871), powerIntervalFromScaled (693641431618441439/1000000000000000000:ℚ) (5851191879850,5855802581587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2181719625055,2197151755128)⟩,⟨powerIntervalFromScaled (653892040941581199/1000000000000000000:ℚ) (5366546691498,5371458022091), powerIntervalFromScaled (719782754383241439/1000000000000000000:ℚ) (6177083907353,6181458972962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1672204233932,1686107272127), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1951946113853,1966766015698)⟩,⟨powerIntervalFromScaled (709849883843939571/1000000000000000000:ℚ) (6052595340024,6057063472273), powerIntervalFromScaled (192841218036786877/250000000000000000:ℚ) (6836323120637,6840145607734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199)⟩,⟨powerIntervalFromScaled (628164340093839571/1000000000000000000:ℚ) (5060039105562,5065107711981), powerIntervalFromScaled (173503142192361877/250000000000000000:ℚ) (5855779314275,5860386880667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2181719625055,2197151755128), powerIntervalFromScaled (845802061/1606092000:ℚ) (2502858928417,2518960680366)⟩,⟨powerIntervalFromScaled (654630417377139571/1000000000000000000:ℚ) (5375427505885,5380333888903), powerIntervalFromScaled (180103333258711877/250000000000000000:ℚ) (6185014066079,6189383077540)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1951946113853,1966766015698), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2255045436932,2270648700578)⟩,⟨powerIntervalFromScaled (177487664470774551/250000000000000000:ℚ) (6053854295065,6058321504823), powerIntervalFromScaled (154272557556447413/200000000000000000:ℚ) (6836296055620,6840118567384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298)⟩,⟨powerIntervalFromScaled (156084884952774551/250000000000000000:ℚ) (5014963104644,5020052578546), powerIntervalFromScaled (137969210692447413/200000000000000000:ℚ) (5804344755513,5808987172418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2502858928417,2518960680366), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2847790056681,2864398221345)⟩,⟨powerIntervalFromScaled (162643926451599551/250000000000000000:ℚ) (5326717052853,5331650306833), powerIntervalFromScaled (143254301265167413/200000000000000000:ℚ) (6132985564715,6137394023190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2255045436932,2270648700578), powerIntervalFromScaled (429021187/803046000:ℚ) (2581753441237,2597989439562)⟩,⟨powerIntervalFromScaled (352650218733787971/500000000000000000:ℚ) (5995846467305,6000355781329), powerIntervalFromScaled (38331807996296061/50000000000000000:ℚ) (6775009434350,6778887397894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496)⟩,⟨powerIntervalFromScaled (307984043087087971/500000000000000000:ℚ) (4916752077895,4921884949081), powerIntervalFromScaled (34057545595886061/50000000000000000:ℚ) (5697470776683,5702183460664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2847790056681,2864398221345), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969)⟩,⟨powerIntervalFromScaled (320865826113437971/500000000000000000:ℚ) (5220960638326,5225949971891), powerIntervalFromScaled (35368084897551061/50000000000000000:ℚ) (6021537185154,6026027953100)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2581753441237,2597989439562), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2932308057124,2949009801110)⟩,⟨powerIntervalFromScaled (695903674889706601/1000000000000000000:ℚ) (5879172014153,5883763510485), powerIntervalFromScaled (757190289855719341/1000000000000000000:ℚ) (6653058340384,6657044215614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3860397556265,3877446128392)⟩,⟨powerIntervalFromScaled (603060042161506601/1000000000000000000:ℚ) (4766533742407,4771727396098), powerIntervalFromScaled (667938970145419341/1000000000000000000:ℚ) (5536292243565,5541105311339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969), powerIntervalFromScaled (801675911/1284873600:ℚ) (3609931863103,3627000541857)⟩,⟨powerIntervalFromScaled (628104600815006601/1000000000000000000:ℚ) (5059334082930,5064403020287), powerIntervalFromScaled (693691458596219341/1000000000000000000:ℚ) (5851810170899,5856420450365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2932308057124,2949009801110), powerIntervalFromScaled (384895037/642436800:ℚ) (3306935361051,3323920186797)⟩,⟨powerIntervalFromScaled (681767743143831053/1000000000000000000:ℚ) (5705031592280,5709739401351), powerIntervalFromScaled (29721360975423221/40000000000000000:ℚ) (6471616119336,6475756454786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3860397556265,3877446128392), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582)⟩,⟨powerIntervalFromScaled (585627964165331053/1000000000000000000:ℚ) (4566031735837,4571295640207), powerIntervalFromScaled (26009002978859221/40000000000000000:ℚ) (5322511431555,5327446974952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (801675911/1284873600:ℚ) (3609931863103,3627000541857), powerIntervalFromScaled (527096249/803046000:ℚ) (4027568404600,4044561376285)⟩,⟨powerIntervalFromScaled (609703624195031053/1000000000000000000:ℚ) (4843664139599,4848827439387), powerIntervalFromScaled (27010865751507221/40000000000000000:ℚ) (5625565602553,5630323908786)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3306935361051,3323920186797), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (77571856471870243/125000000000000000:ℚ) (4970720784297,4975830160977), powerIntervalFromScaled (185134139563470163/250000000000000000:ℚ) (6439771509112,6443938188863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043)⟩,⟨powerIntervalFromScaled (64813388711832743/125000000000000000:ℚ) (3820168247723,3825574939218), powerIntervalFromScaled (161095991646220163/250000000000000000:ℚ) (5252606066402,5257578946371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (4027568404600,4044561376285), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (67485297267032743/125000000000000000:ℚ) (4053098236555,4058481536874), powerIntervalFromScaled (167118313474745163/250000000000000000:ℚ) (5542781681101,5547590839020)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (357381989085562769/500000000000000000:ℚ) (6114083071519,6118505701257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (306293168939362769/500000000000000000:ℚ) (4877253807684,4882403322870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (316996542456612769/500000000000000000:ℚ) (5128977687861,5134013240663)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4250113717011/10000000000000:ℚ) (2854720520889,2859985083365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (464434620531/1000000000000:ℚ) (3250916306238,3256289475242)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234), powerIntervalFromScaled (527096249/401523000:ℚ) (17950887324114,17999801504671)⟩,⟨powerIntervalFromScaled (170620497275106601/1000000000000000000:ℚ) (749611799789,752471566254), powerIntervalFromScaled (153957561206520163/250000000000000000:ℚ) (4915140137046,4920273696630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927)⟩,⟨powerIntervalFromScaled (284966362809706601/1000000000000000000:ℚ) (1589312235421,1593614338220), powerIntervalFromScaled (180872212087920163/250000000000000000:ℚ) (6223738008892,6228077243072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19676444026679,19738484639919)⟩,⟨powerIntervalFromScaled (324124961519806601/1000000000000000000:ℚ) (1919273587431,1923935363484), powerIntervalFromScaled (197424639587720163/250000000000000000:ℚ) (7075692447695,7079290690329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17950887324114,17999801504671), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314)⟩,⟨powerIntervalFromScaled (413315948865781199/1000000000000000000:ℚ) (2740367144212,2745585785125), powerIntervalFromScaled (47158277847526061/50000000000000000:ℚ) (9178429286385,9179585822515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500)⟩,⟨powerIntervalFromScaled (520170418420881199/1000000000000000000:ℚ) (3838136110438,3843541724712), powerIntervalFromScaled (51941774473456061/50000000000000000:ℚ) (10573221325281,10574088810444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19676444026679,19738484639919), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437)⟩,⟨powerIntervalFromScaled (585871619122281199/1000000000000000000:ℚ) (4568815333610,4574078349941), powerIntervalFromScaled (56834478618141061/50000000000000000:ℚ) (12061518954942,12064846984339)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24164125214926,24263489983832)⟩,⟨powerIntervalFromScaled (371670295539379061/500000000000000000:ℚ) (6475528515064,6479665597985), powerIntervalFromScaled (523165646412363229/500000000000000000:ℚ) (10685019809227,10686061903464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360)⟩,⟨powerIntervalFromScaled (419104986179579061/500000000000000000:ℚ) (7721523078904,7724458058855), powerIntervalFromScaled (567130927238763229/500000000000000000:ℚ) (12023850584785,12027112848615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26180611694846,26298070264946)⟩,⟨powerIntervalFromScaled (467613173524129061/500000000000000000:ℚ) (9065455540960,9066762878137), powerIntervalFromScaled (624894660468063229/500000000000000000:ℚ) (13856982409362,13863637238044)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24164125214926,24263489983832), powerIntervalFromScaled (252516587/160609200:ℚ) (26455556876097,26575540285078)⟩,⟨powerIntervalFromScaled (87820493536901787/100000000000000000:ℚ) (8267256189845,8269568555349), powerIntervalFromScaled (1204436425667695433/1000000000000000000:ℚ) (13127554393625,13132813585302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294)⟩,⟨powerIntervalFromScaled (96536275662511787/100000000000000000:ℚ) (9496637501060,9497358392219), powerIntervalFromScaled (1283446196889295433/1000000000000000000:ℚ) (14406301958917,14414045372959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26180611694846,26298070264946), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28570292997766,28710134541968)⟩,⟨powerIntervalFromScaled (107985358336101787/100000000000000000:ℚ) (11189523033076,11191374263428), powerIntervalFromScaled (1417895851356695433/1000000000000000000:ℚ) (16666716224395,16679252339752)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26455556876097,26575540285078), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27642992872201,27774032910291)⟩,⟨powerIntervalFromScaled (1061945566265716649/1000000000000000000:ℚ) (10919094731062,10920507972168), powerIntervalFromScaled (1241120625317880397/1000000000000000000:ℚ) (13716597568121,13722979299284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060)⟩,⟨powerIntervalFromScaled (1140229154181016649/1000000000000000000:ℚ) (12116505720674,12119930063250), powerIntervalFromScaled (1315222966594780397/1000000000000000000:ℚ) (14931096123009,14939908397375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28570292997766,28710134541968), powerIntervalFromScaled (10676873539/6424368000:ℚ) (29807079815415,29958879584384)⟩,⟨powerIntervalFromScaled (1273419178432616649/1000000000000000000:ℚ) (14241943231436,14249357642908), powerIntervalFromScaled (1459605292727180397/1000000000000000000:ℚ) (17388829555843,17402995238757)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27642992872201,27774032910291), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28858356713282,29000961413825)⟩,⟨powerIntervalFromScaled (283182635367955457/250000000000000000:ℚ) (12000109980446,12003330884682), powerIntervalFromScaled (1318402378167407861/1000000000000000000:ℚ) (14983930335663,14992851742171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408)⟩,⟨powerIntervalFromScaled (301534330114555457/250000000000000000:ℚ) (13154684571283,13159994621781), powerIntervalFromScaled (1387297206125707861/1000000000000000000:ℚ) (16143166645863,16154550039562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (29807079815415,29958879584384), powerIntervalFromScaled (1360657997/803046000:ℚ) (31071941735270,31236220464786)⟩,⟨powerIntervalFromScaled (337284808948305457/250000000000000000:ℚ) (15497735392148,15507732277841), powerIntervalFromScaled (1541928283263507861/1000000000000000000:ℚ) (18842170191064,18859747928334)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28858356713282,29000961413825), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30101732366876,30256416999398)⟩,⟨powerIntervalFromScaled (601867153852652347/500000000000000000:ℚ) (13116360407962,13121598639236), powerIntervalFromScaled (69797871107581021/50000000000000000:ℚ) (16290807887960,16302513848583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575)⟩,⟨powerIntervalFromScaled (635984625541152347/500000000000000000:ℚ) (14218226057780,14225593223967), powerIntervalFromScaled (72967157588466021/50000000000000000:ℚ) (17384260935403,17398416167438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31071941735270,31236220464786), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32364960283099,32542245765447)⟩,⟨powerIntervalFromScaled (712546404952052347/500000000000000000:ℚ) (16790623713461,16803436220421), powerIntervalFromScaled (81227014937826021/50000000000000000:ℚ) (20337187873182,20358448137411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30101732366876,30256416999398), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31373202397905,31540489365017)⟩,⟨powerIntervalFromScaled (1274948036749394543/1000000000000000000:ℚ) (14266965062631,14274429381446), powerIntervalFromScaled (1473775450450563229/1000000000000000000:ℚ) (17636352882531,17651087418395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616)⟩,⟨powerIntervalFromScaled (1337714734520694543/1000000000000000000:ℚ) (15306120781460,15315713602764), powerIntervalFromScaled (1531349028010463229/1000000000000000000:ℚ) (18653343220297,18670468011565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32364960283099,32542245765447), powerIntervalFromScaled (226040897/128487360:ℚ) (33686215668504,33877042655246)⟩,⟨powerIntervalFromScaled (1501270828371694543/1000000000000000000:ℚ) (18119785342006,18135645607483), powerIntervalFromScaled (1707430779473463229/1000000000000000000:ℚ) (21873050664090,21898262983798)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31373202397905,31540489365017), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32672848018691,32853266756380)⟩,⟨powerIntervalFromScaled (84147711607257539/62500000000000000:ℚ) (15451108782426,15461007021602), powerIntervalFromScaled (387961683488249853/250000000000000000:ℚ) (19019748273169,19037754521341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461)⟩,⟨powerIntervalFromScaled (87710254704920039/62500000000000000:ℚ) (16417415072760,16429399217755), powerIntervalFromScaled (400825917140274853/250000000000000000:ℚ) (19949430493082,19969719558089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (33686215668504,33877042655246), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35035786830311,35240696938151)⟩,⟨powerIntervalFromScaled (98604044548501289/62500000000000000:ℚ) (19484451723673,19503590860053), powerIntervalFromScaled (447647438032524853/250000000000000000:ℚ) (23448977839242,23478410778208)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32672848018691,32853266756380), powerIntervalFromScaled (22493621767/12848736000:ℚ) (33333261695941,33520447028875)⟩,⟨powerIntervalFromScaled (361869790252100863/250000000000000000:ℚ) (17177892302227,17191577313036), powerIntervalFromScaled (312544634115508707/200000000000000000:ℚ) (19215082813655,19233563245101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025)⟩,⟨powerIntervalFromScaled (374603689129300863/250000000000000000:ℚ) (18069376687887,18085118673380), powerIntervalFromScaled (322201431758508707/200000000000000000:ℚ) (20089814595282,20110454001210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35035786830311,35240696938151), powerIntervalFromScaled (23229261011/12848736000:ℚ) (35721215158904,35933372053899)⟩,⟨powerIntervalFromScaled (420943260542600863/250000000000000000:ℚ) (21431099653158,21455157933074), powerIntervalFromScaled (360803134615988707/200000000000000000:ℚ) (23706643987346,23736782159734)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (33333261695941,33520447028875), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34000749136281,34194836017420)⟩,⟨powerIntervalFromScaled (742006911163649/500000000000000:ℚ) (17815883556405,17831033896823), powerIntervalFromScaled (1601247678256710457/1000000000000000000:ℚ) (19912015975904,19932211915274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016)⟩,⟨powerIntervalFromScaled (765902153910899/500000000000000:ℚ) (18661457016667,18678601213003), powerIntervalFromScaled (1646282072016310457/1000000000000000000:ℚ) (20736607011742,20758879088791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (35721215158904,35933372053899), powerIntervalFromScaled (2929706431/1606092000:ℚ) (36413751479593,36633293099178)⟩,⟨powerIntervalFromScaled (861404584311799/500000000000000:ℚ) (22161861507226,22187835117820), powerIntervalFromScaled (1845093386432510457/1000000000000000000:ℚ) (24500502779143,24532839540052)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34000749136281,34194836017420), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34675320131494,34876444366335)⟩,⟨powerIntervalFromScaled (1520596021108178061/1000000000000000000:ℚ) (18462032915666,18478701680346), powerIntervalFromScaled (819914453448019913/500000000000000000:ℚ) (20617799189438,20639769105064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078)⟩,⟨powerIntervalFromScaled (1565166141581078061/1000000000000000000:ℚ) (19259043952891,19277631506908), powerIntervalFromScaled (840768443385169913/500000000000000000:ℚ) (21389473847473,21413424121223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (36413751479593,36633293099178), powerIntervalFromScaled (4729208377/2569747200:ℚ) (37113405321120,37340470435684)⟩,⟨powerIntervalFromScaled (1761896255439378061/1000000000000000000:ℚ) (22901298957803,22929246835996), powerIntervalFromScaled (943115756915469913/500000000000000000:ℚ) (25303772401901,25338372460487)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34675320131494,34876444366335), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35356984397258,35565282638176)⟩,⟨powerIntervalFromScaled (1557224848425346507/1000000000000000000:ℚ) (19116257171727,19134497331479), powerIntervalFromScaled (419616460668795571/250000000000000000:ℚ) (21332348430297,21356150675802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413)⟩,⟨powerIntervalFromScaled (1598499191174746507/1000000000000000000:ℚ) (19862034266527,19882105962100), powerIntervalFromScaled (429192604899720571/250000000000000000:ℚ) (22048309025547,22073982650851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (37113405321120,37340470435684), powerIntervalFromScaled (11927216161/6424368000:ℚ) (37820186140484,38054914348011)⟩,⟨powerIntervalFromScaled (1801033367387946507/1000000000000000000:ℚ) (23649331535727,23679312484637), powerIntervalFromScaled (481857253414670571/250000000000000000:ℚ) (26116371213207,26153299155024)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35356984397258,35565282638176), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36045751574418,36261361315098)⟩,⟨powerIntervalFromScaled (1593899417787763649/1000000000000000000:ℚ) (19778475591692,19798339993055), powerIntervalFromScaled (68686299876449217/40000000000000000:ℚ) (22055582078994,22081274892578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796)⟩,⟨powerIntervalFromScaled (1631802414030363649/1000000000000000000:ℚ) (20470326995770,20491923254389), powerIntervalFromScaled (70079260555241217/40000000000000000:ℚ) (22713008698952,22740450460166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (37820186140484,38054914348011), powerIntervalFromScaled (24062822759/12848736000:ℚ) (38534103324102,38776635044896)⟩,⟨powerIntervalFromScaled (1840219592110363649/1000000000000000000:ℚ) (24405880933530,24437953622233), powerIntervalFromScaled (78747394795641217/40000000000000000:ℚ) (26938219691166,26977539977592)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36045751574418,36261361315098), powerIntervalFromScaled (367743343/200761500:ℚ) (36741631230233,36964690800189)⟩,⟨powerIntervalFromScaled (326123772848957127/200000000000000000:ℚ) (20448609780291,20470151145176), powerIntervalFromScaled (1755902905049543287/1000000000000000000:ℚ) (22787420790603,22815062294407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557)⟩,⟨powerIntervalFromScaled (333014958139117127/200000000000000000:ℚ) (21083823338339,21106984219749), powerIntervalFromScaled (1787169038786343287/1000000000000000000:ℚ) (23383471146507,23412725457782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (38534103324102,38776635044896), powerIntervalFromScaled (6067803299/3212184000:ℚ) (39255166188947,39505642660432)⟩,⟨powerIntervalFromScaled (375890807842637127/200000000000000000:ℚ) (25170870895727,25205093859070), powerIntervalFromScaled (2009998091073843287/1000000000000000000:ℚ) (27769240329432,27811017297155)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36741631230233,36964690800189), powerIntervalFromScaled (47279538341/25697472000:ℚ) (37092241207582,37319077825459)⟩,⟨powerIntervalFromScaled (1683878100052953433/1000000000000000000:ℚ) (21433055924761,21457119283538), powerIntervalFromScaled (1759080766378372417/1000000000000000000:ℚ) (22847780173945,22875583962472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221)⟩,⟨powerIntervalFromScaled (1714811080472953433/1000000000000000000:ℚ) (22011505346570,22037081928135), powerIntervalFromScaled (1788538910754572417/1000000000000000000:ℚ) (23409697245642,23439023039393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (39255166188947,39505642660432), powerIntervalFromScaled (48750816829/25697472000:ℚ) (39618380144669,39872882209481)⟩,⟨powerIntervalFromScaled (1935231595924353433/1000000000000000000:ℚ) (26271186061694,26308561776280), powerIntervalFromScaled (2014461204780572417/1000000000000000000:ℚ) (27859493551683,27901539558031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (47279538341/25697472000:ℚ) (37092241207582,37319077825459), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37444632859587,37675281418755)⟩,⟨powerIntervalFromScaled (340488668255302979/200000000000000000:ℚ) (21779642850882,21804610153125), powerIntervalFromScaled (444579402165034033/250000000000000000:ℚ) (23214235638502,23243029723528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545)⟩,⟨powerIntervalFromScaled (346317269541802979/200000000000000000:ℚ) (22327236089733,22353648124965), powerIntervalFromScaled (451487092809784033/250000000000000000:ℚ) (23743809044418,23774049279891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (39618380144669,39872882209481), powerIntervalFromScaled (24479603633/12848736000:ℚ) (39983383983657,40241947255256)⟩,⟨powerIntervalFromScaled (391011446997042979/200000000000000000:ℚ) (26665856015005,26704379312409), powerIntervalFromScaled (508746048077559033/250000000000000000:ℚ) (28275700526635,28318992780621)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37444632859587,37675281418755), powerIntervalFromScaled (9539263843/5139494400:ℚ) (37798807361993,38033302858795)⟩,⟨powerIntervalFromScaled (430254875584361089/250000000000000000:ℚ) (22128189424002,22154073989236), powerIntervalFromScaled (1797567183697261819/1000000000000000000:ℚ) (23582775349344,23612573974014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935)⟩,⟨powerIntervalFromScaled (437088377262586089/250000000000000000:ℚ) (22644232522359,22671489989255), powerIntervalFromScaled (1823351151711261819/1000000000000000000:ℚ) (24079286274354,24110451670373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (39983383983657,40241947255256), powerIntervalFromScaled (49167597703/25697472000:ℚ) (40350178851493,40612839044049)⟩,⟨powerIntervalFromScaled (493723653686111089/250000000000000000:ℚ) (27062618603014,27102304259679), powerIntervalFromScaled (2055520802222661819/1000000000000000000:ℚ) (28694133549545,28738687833868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (37798807361993,38033302858795), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38154765886168,38393143419593)⟩,⟨powerIntervalFromScaled (869803240780684473/500000000000000000:ℚ) (22478686603892,22505501735814), powerIntervalFromScaled (1816829380407832123/1000000000000000000:ℚ) (23953390187524,23984207580423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067)⟩,⟨powerIntervalFromScaled (882556222062584473/500000000000000000:ℚ) (22962482983273,22990595814520), powerIntervalFromScaled (1840747120855232123/1000000000000000000:ℚ) (24416117000418,24448218230023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (40350178851493,40612839044049), powerIntervalFromScaled (2468799407/1284873600:ℚ) (40718765889618,40985558817703)⟩,⟨powerIntervalFromScaled (997371815255684473/500000000000000000:ℚ) (27461464955446,27502327730835), powerIntervalFromScaled (2076070920218832123/1000000000000000000:ℚ) (29114783656626,29160615738379)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38154765886168,38393143419593), powerIntervalFromScaled (48113100089/25697472000:ℚ) (38512509599139,38754804370494)⟩,⟨powerIntervalFromScaled (175820417845050403/100000000000000000:ℚ) (22831125468959,22858884455426), powerIntervalFromScaled (57378252781062311/31250000000000000:ℚ) (24326071151215,24357921526339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921)⟩,⟨powerIntervalFromScaled (178186303382900403/100000000000000000:ℚ) (23281975924422,23310954007451), powerIntervalFromScaled (29033377324010843/15625000000000000:ℚ) (24754289399868,24787337090347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (40718765889618,40985558817703), powerIntervalFromScaled (49584378577/25697472000:ℚ) (41089146235370,41360107813650)⟩,⟨powerIntervalFromScaled (201460417879550403/100000000000000000:ℚ) (27862386308253,27904440944856), powerIntervalFromScaled (65519826040924811/31250000000000000:ℚ) (29537641989365,29584767620013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (38512509599139,38754804370494), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38872039663623,39118286976214)⟩,⟨powerIntervalFromScaled (177681249366221849/100000000000000000:ℚ) (23185497213264,23214213326287), powerIntervalFromScaled (463847800229469749/250000000000000000:ℚ) (24700809352794,24733706909526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805)⟩,⟨powerIntervalFromScaled (179860516030261849/100000000000000000:ℚ) (23602699908438,23632553085473), powerIntervalFromScaled (468879526694244749/250000000000000000:ℚ) (25093791759837,25127796492757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (41089146235370,41360107813650), powerIntervalFromScaled (24896384507/12848736000:ℚ) (41461321022014,41736487264939)⟩,⟨powerIntervalFromScaled (203447615728531849/100000000000000000:ℚ) (28265374001185,28308635224508), powerIntervalFromScaled (529302807447594749/250000000000000000:ℚ) (29962699792092,30011134707457)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38872039663623,39118286976214), powerIntervalFromScaled (48529880963/25697472000:ℚ) (39233357238067,39483592496877)⟩,⟨powerIntervalFromScaled (17954313289867617/10000000000000000:ℚ) (23541793143617,23571479639355), powerIntervalFromScaled (937345304439063199/500000000000000000:ℚ) (25077596016024,25111554939112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386)⟩,⟨powerIntervalFromScaled (18153387069093617/10000000000000000:ℚ) (23924643606265,23955381674374), powerIntervalFromScaled (946446433864513199/500000000000000000:ℚ) (25434612475013,25469584786249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (41461321022014,41736487264939), powerIntervalFromScaled (50001159451/25697472000:ℚ) (41835291378773,42114698400275)⟩,⟨powerIntervalFromScaled (20543594648258617/10000000000000000:ℚ) (28670419475385,28714901993956), powerIntervalFromScaled (1068900599608963199/500000000000000000:ℚ) (30389948409656,30439708329892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (39233357238067,39483592496877), powerIntervalFromScaled (243691357/128487360:ℚ) (39596463476677,39850722188050)⟩,⟨powerIntervalFromScaled (1814060587326792653/1000000000000000000:ℚ) (23900004676803,23930674795558), powerIntervalFromScaled (189400220678676927/100000000000000000:ℚ) (25456422473337,25491456932870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713)⟩,⟨powerIntervalFromScaled (1832063558212892653/1000000000000000000:ℚ) (24247795794847,24279428505995), powerIntervalFromScaled (191026030565306927/100000000000000000:ℚ) (25776740045373,25812690425146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (41835291378773,42114698400275), powerIntervalFromScaled (784524217/401523000:ℚ) (42211058430863,42494742444054)⟩,⟨powerIntervalFromScaled (2074254001397392653/1000000000000000000:ℚ) (29077514271085,29123232776453), powerIntervalFromScaled (215840423238716927/100000000000000000:ℚ) (30819379285164,30870479914744)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39596463476677,39850722188050), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39961359529456,40219677300777)⟩,⟨powerIntervalFromScaled (916350086338242851/500000000000000000:ℚ) (24260123336881,24291790303094), powerIntervalFromScaled (1913325889746923361/1000000000000000000:ℚ) (25837280163208,25873404314597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248)⟩,⟨powerIntervalFromScaled (924389799978192851/500000000000000000:ℚ) (24572145354919,24604682416020), powerIntervalFromScaled (1927620295894023361/1000000000000000000:ℚ) (26120163074018,26157101966927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (42211058430863,42494742444054), powerIntervalFromScaled (2016717613/1027898880:ℚ) (42588623299516,42876620616388)⟩,⟨powerIntervalFromScaled (1047079834047542851/500000000000000000:ℚ) (29486650025384,29533619192119), powerIntervalFromScaled (2179020221308023361/1000000000000000000:ℚ) (31250983957780,31303440985481)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39961359529456,40219677300777), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40328046542233,40590459081620)⟩,⟨powerIntervalFromScaled (370269998020442583/200000000000000000:ℚ) (24622140752606,24654817774853), powerIntervalFromScaled (77306462161247029/40000000000000000:ℚ) (26220160627625,26257388611585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891)⟩,⟨powerIntervalFromScaled (373097343808302583/200000000000000000:ℚ) (24897681268842,24931132341815), powerIntervalFromScaled (77798908602331029/40000000000000000:ℚ) (26464870265046,26502808070105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (42588623299516,42876620616388), powerIntervalFromScaled (25313165381/12848736000:ℚ) (42967987102020,43260334133147)⟩,⟨powerIntervalFromScaled (422815273421642583/200000000000000000:ℚ) (29897818470073,29946052955768), powerIntervalFromScaled (87985962367355029/40000000000000000:ℚ) (31684754060621,31738583159504)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40328046542233,40590459081620), powerIntervalFromScaled (49363442711/25697472000:ℚ) (40696525656699,40963068772688)⟩,⟨powerIntervalFromScaled (58437810803829749/31250000000000000:ℚ) (24986048654905,25019748925894), powerIntervalFromScaled (1952009097060126617/1000000000000000000:ℚ) (26605055509638,26643401452167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005)⟩,⟨powerIntervalFromScaled (29409137554816437/15625000000000000:ℚ) (25224392618523,25258767320344), powerIntervalFromScaled (1962317440991826617/1000000000000000000:ℚ) (26810850421506,26849797492179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (42967987102020,43260334133147), powerIntervalFromScaled (50834721199/25697472000:ℚ) (43349150951742,43645884205984)⟩,⟨powerIntervalFromScaled (16671906263291031/7812500000000000:ℚ) (30311011429560,30360525874838), powerIntervalFromScaled (2220290640389726617/1000000000000000000:ℚ) (32120681318693,32175898146092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (40696525656699,40963068772688), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41066798010439,41337507611677)⟩,⟨powerIntervalFromScaled (1888679946689557883/1000000000000000000:ℚ) (25351838874464,25386575571037), powerIntervalFromScaled (1971368417382031389/1000000000000000000:ℚ) (26991956550999,27031434563363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444)⟩,⟨powerIntervalFromScaled (1898873742514957883/1000000000000000000:ℚ) (25552268583387,25587576486146), powerIntervalFromScaled (1979654352758731389/1000000000000000000:ℚ) (27158092443414,27198059087654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (43349150951742,43645884205984), powerIntervalFromScaled (12760777909/6424368000:ℚ) (43732115958161,44033272042370)⟩,⟨powerIntervalFromScaled (2153942476193857883/1000000000000000000:ℚ) (30726220818832,30777029847343), powerIntervalFromScaled (2240944860451331389/1000000000000000000:ℚ) (32558757546906,32615377744414)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41066798010439,41337507611677), powerIntervalFromScaled (9956044717/5139494400:ℚ) (41438864736961,41713776831901)⟩,⟨powerIntervalFromScaled (1907359901170649687/1000000000000000000:ℚ) (25719503339392,25755289622521), powerIntervalFromScaled (995369707326222269/500000000000000000:ℚ) (27380855589873,27421479768588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576)⟩,⟨powerIntervalFromScaled (1915553426319749687/1000000000000000000:ℚ) (25881298438429,25917549069386), powerIntervalFromScaled (998491665309972269/500000000000000000:ℚ) (27506585325825,27547581806112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (43732115958161,44033272042370), powerIntervalFromScaled (51251502073/25697472000:ℚ) (44116883226895,44422498845628)⟩,⟨powerIntervalFromScaled (2173891695942849687/1000000000000000000:ℚ) (31143438641501,31195556859930), powerIntervalFromScaled (1130805808012572269/500000000000000000:ℚ) (32998974648155,33057013841612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (41438864736961,41713776831901), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41812726965731,42091877662325)⟩,⟨powerIntervalFromScaled (481512429582464691/250000000000000000:ℚ) (26089034072948,26125883087737), powerIntervalFromScaled (502530497403572323/250000000000000000:ℚ) (27771744558618,27813528985440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314)⟩,⟨powerIntervalFromScaled (483055936565189691/250000000000000000:ℚ) (26211471552294,26248674393937), powerIntervalFromScaled (503576064003297323/250000000000000000:ℚ) (27856318156970,27898354690352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (44116883226895,44422498845628), powerIntervalFromScaled (5145989251/2569747200:ℚ) (44503453859736,44813565814957)⟩,⟨powerIntervalFromScaled (548462891830814691/250000000000000000:ℚ) (31562656987892,31616098985962), powerIntervalFromScaled (570572701219372323/250000000000000000:ℚ) (33441324611434,33500798410915)⟩⟩])

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41812726965731,42091877662325), powerIntervalFromScaled (100185618481/51394944000:ℚ) (42000331745320,42281615314233)⟩,⟨powerIntervalFromScaled (1954113859556054177/1000000000000000000:ℚ) (26647034029722,26685502401565), powerIntervalFromScaled (2010496442742216579/1000000000000000000:ℚ) (27779313415058,27821120388510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42031418680783,42313056057192)⟩,⟨powerIntervalFromScaled (1958249145983554177/1000000000000000000:ℚ) (26729571385224,26768280759742), powerIntervalFromScaled (2013640517038116579/1000000000000000000:ℚ) (27842890625899,27884887107631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (44503453859736,44813565814957), powerIntervalFromScaled (103128175457/51394944000:ℚ) (44697415780965,45009789735530)⟩,⟨powerIntervalFromScaled (2223186548956554177/1000000000000000000:ℚ) (32181990309760,32237403011313), powerIntervalFromScaled (2283313884871916579/1000000000000000000:ℚ) (33463257734423,33522802892027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (100185618481/51394944000:ℚ) (42000331745320,42281615314233), powerIntervalFromScaled (50197004459/25697472000:ℚ) (42188385822204,42471811327601)⟩,⟨powerIntervalFromScaled (392701957253986087/200000000000000000:ℚ) (26834686662484,26873703509984), powerIntervalFromScaled (1010075946502412889/500000000000000000:ℚ) (27974705146753,28017095217917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42031418680783,42313056057192), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133)⟩,⟨powerIntervalFromScaled (393323695963246087/200000000000000000:ℚ) (26896864239118,26936063248675), powerIntervalFromScaled (1011126430229012889/500000000000000000:ℚ) (28017278579561,28059795968283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (44697415780965,45009789735530), powerIntervalFromScaled (51668282947/25697472000:ℚ) (44891828954670,45206474145471)⟩,⟨powerIntervalFromScaled (446643637966886087/200000000000000000:ℚ) (32394654968749,32450748440464), powerIntervalFromScaled (1146809087395912889/500000000000000000:ℚ) (33684417989865,33744683863205)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (42188385822204,42471811327601), powerIntervalFromScaled (20120479871/10278988800:ℚ) (42376889336445,42662465854841)⟩,⟨powerIntervalFromScaled (493227036995437437/250000000000000000:ℚ) (27022804276328,27062372902875), powerIntervalFromScaled (507452540395591537/250000000000000000:ℚ) (28170586935889,28213563589542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42387299861696,42672995289664)⟩,⟨powerIntervalFromScaled (493746357739762437/250000000000000000:ℚ) (27064439256268,27104130266623), powerIntervalFromScaled (507715776266166537/250000000000000000:ℚ) (28191968083262,28235008886313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (44891828954670,45206474145471), powerIntervalFromScaled (103544956331/51394944000:ℚ) (45086693517511,45403619193534)⟩,⟨powerIntervalFromScaled (560813115307087437/250000000000000000:ℚ) (32607818293289,32664596200220), powerIntervalFromScaled (575981373862916537/250000000000000000:ℚ) (33906103968825,33967094423030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (20120479871/10278988800:ℚ) (42376889336445,42662465854841), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (991154466822137231/500000000000000000:ℚ) (27211385906178,27251509613170), powerIntervalFromScaled (8157884946080359/4000000000000000:ℚ) (28366957809938,28410524529016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42387299861696,42672995289664), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (991674993084687231/500000000000000000:ℚ) (27232295138329,27272480509644), powerIntervalFromScaled (8157884946080359/4000000000000000:ℚ) (28366957809938,28410524529016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (45086693517511,45403619193534), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45282009605913,45601225028223)⟩,⟨powerIntervalFromScaled (1126644675875437231/500000000000000000:ℚ) (32821479323479,32878945328552), powerIntervalFromScaled (9256943338129159/4000000000000000:ℚ) (34128314703329,34190033601558)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T1Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T1Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (739617643/2141456000:ℚ) (1006291746996,1017046781540)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20742336927,21344188104), powerIntervalFromScaled (51813019/171316480:ℚ) (755408508684,764496452902)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (129956456155574853/250000000000000000:ℚ) (3834411444292,3839817292046)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1006291746996,1017046781540), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1875953668803,1890544135918)⟩,⟨powerIntervalFromScaled (331100386469994543/1000000000000000000:ℚ) (1980090881451,1984809373778), powerIntervalFromScaled (618468159589180397/1000000000000000000:ℚ) (4946017473262,4951137711576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085)⟩,⟨powerIntervalFromScaled (403738452953294543/1000000000000000000:ℚ) (2647834676814,2653011035501), powerIntervalFromScaled (671089432279380397/1000000000000000000:ℚ) (5574592731055,5579382561776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (755408508684,764496452902), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1575412672960,1588949525604)⟩,⟨powerIntervalFromScaled (361259847501394543/1000000000000000000:ℚ) (2249854515294,2254792542443), powerIntervalFromScaled (643556483420380397/1000000000000000000:ℚ) (5242726642523,5247704689307)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1875953668803,1890544135918), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2420592247309,2436541723298)⟩,⟨powerIntervalFromScaled (47351824154661787/100000000000000000:ℚ) (3344494874466,3349882988649), powerIntervalFromScaled (614667030279595433/1000000000000000000:ℚ) (4901543987570,4906683322619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500)⟩,⟨powerIntervalFromScaled (55501023702641787/100000000000000000:ℚ) (4220571123681,4225925378928), powerIntervalFromScaled (687004724228595433/1000000000000000000:ℚ) (5769351997655,5774017742322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1575412672960,1588949525604), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2107519593383,2122766903553)⟩,⟨powerIntervalFromScaled (50489572352111787/100000000000000000:ℚ) (3674142258581,3679553045800), powerIntervalFromScaled (644721129863895433/1000000000000000000:ℚ) (5256633193215,5261603959212)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2420592247309,2436541723298), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2721004413621,2737450283674)⟩,⟨powerIntervalFromScaled (263319789080529061/500000000000000000:ℚ) (3908272950531,3913673182183), powerIntervalFromScaled (149499984368021557/250000000000000000:ℚ) (4708051480646,4713266928749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1866360244605,1880920742972)⟩,⟨powerIntervalFromScaled (306146266115629061/500000000000000000:ℚ) (4873826983402,4878977920502), powerIntervalFromScaled (169815820953846557/250000000000000000:ℚ) (5674352941009,5679080438942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2107519593383,2122766903553), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2404920531245,2420839541516)⟩,⟨powerIntervalFromScaled (279150326188429061/500000000000000000:ℚ) (4257281664341,4262628234197), powerIntervalFromScaled (157326800716171557/250000000000000000:ℚ) (5073532786277,5078595030968)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2721004413621,2737450283674), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (532516980844920279/1000000000000000000:ℚ) (3972342609390,3977736306507), powerIntervalFromScaled (301630926539713229/500000000000000000:ℚ) (4768870925118,4774063685825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1866360244605,1880920742972), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686)⟩,⟨powerIntervalFromScaled (622145269312320279/1000000000000000000:ℚ) (4989161077509,4994262228684), powerIntervalFromScaled (344363134990513229/500000000000000000:ℚ) (5790545897590,5795197550546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2404920531245,2420839541516), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2723498425201,2739947747736)⟩,⟨powerIntervalFromScaled (564239291507320279/1000000000000000000:ℚ) (4323792782657,4329124246271), powerIntervalFromScaled (317435120658513229/500000000000000000:ℚ) (5139377730028,5144408177760)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3378833091353,3395849029083)⟩,⟨powerIntervalFromScaled (534022313546081199/1000000000000000000:ℚ) (3988805386415,3994197158249), powerIntervalFromScaled (604159290314141439/1000000000000000000:ℚ) (4779268595999,4784457363608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547)⟩,⟨powerIntervalFromScaled (627434753999681199/1000000000000000000:ℚ) (5051430914644,5056503551871), powerIntervalFromScaled (693641431618441439/1000000000000000000:ℚ) (5851191879850,5855802581587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2723498425201,2739947747736), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3063449411089,3080274120230)⟩,⟨powerIntervalFromScaled (565579804431381199/1000000000000000000:ℚ) (4338851376849,4344179210753), powerIntervalFromScaled (635846034862841439/1000000000000000000:ℚ) (5150955122799,5155979851174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3378833091353,3395849029083), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3736556093913,3753624325770)⟩,⟨powerIntervalFromScaled (531164052836739571/1000000000000000000:ℚ) (3957565032536,3962960372473), powerIntervalFromScaled (150175496601261877/250000000000000000:ℚ) (4739251949631,4744455902322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199)⟩,⟨powerIntervalFromScaled (628164340093839571/1000000000000000000:ℚ) (5060039105562,5065107711981), powerIntervalFromScaled (173503142192361877/250000000000000000:ℚ) (5855779314275,5860386880667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3063449411089,3080274120230), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3424960602516,3441992759828)⟩,⟨powerIntervalFromScaled (562327209430939571/1000000000000000000:ℚ) (4302342275404,4307678776296), powerIntervalFromScaled (158060088607861877/250000000000000000:ℚ) (5108216410301,5113262061483)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3736556093913,3753624325770), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4113678998354,4130630712863)⟩,⟨powerIntervalFromScaled (130988114163649551/250000000000000000:ℚ) (3879090975599,3884493673434), powerIntervalFromScaled (118580357955247413/200000000000000000:ℚ) (4649361853101,4654598099872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298)⟩,⟨powerIntervalFromScaled (156084884952774551/250000000000000000:ℚ) (5014963104644,5020052578546), powerIntervalFromScaled (137969210692447413/200000000000000000:ℚ) (5804344755513,5808987172418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3424960602516,3441992759828), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3808210953370,3825270086691)⟩,⟨powerIntervalFromScaled (138622129817949551/250000000000000000:ℚ) (4214759694184,4220115123148), powerIntervalFromScaled (124812267783187413/200000000000000000:ℚ) (5011689452655,5016780418943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4113678998354,4130630712863), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4510340511883,4526997068519)⟩,⟨powerIntervalFromScaled (256199837285937971/500000000000000000:ℚ) (3754422914674,3759832484649), powerIntervalFromScaled (29038640189186061/50000000000000000:ℚ) (4510677174999,4515958219119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496)⟩,⟨powerIntervalFromScaled (307984043087087971/500000000000000000:ℚ) (4916752077895,4921884949081), powerIntervalFromScaled (34057545595886061/50000000000000000:ℚ) (5697470776683,5702183460664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3808210953370,3825270086691), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4213371999270,4230265541854)⟩,⟨powerIntervalFromScaled (271036413619187971/500000000000000000:ℚ) (4077214084016,4082593818928), powerIntervalFromScaled (30565980414106061/50000000000000000:ℚ) (4862484671844,4867640290024)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4510340511883,4526997068519), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4926674355372,4942847583741)⟩,⟨powerIntervalFromScaled (496519896626606601/1000000000000000000:ℚ) (3585187266541,3590596388873), powerIntervalFromScaled (564331582791119341/1000000000000000000:ℚ) (4324828999977,4330160216288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3860397556265,3877446128392)⟩,⟨powerIntervalFromScaled (603060042161506601/1000000000000000000:ℚ) (4766533742407,4771727396098), powerIntervalFromScaled (667938970145419341/1000000000000000000:ℚ) (5536292243565,5541105311339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4213371999270,4230265541854), powerIntervalFromScaled (72042194753/102789888000:ℚ) (4640608499861,4657132194639)⟩,⟨powerIntervalFromScaled (525091435536806601/1000000000000000000:ℚ) (3891451738118,3896853430585), powerIntervalFromScaled (594028434052419341/1000000000000000000:ℚ) (4662311600818,4667543351514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4926674355372,4942847583741), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5362809640061,5378302118328)⟩,⟨powerIntervalFromScaled (476329549990731053/1000000000000000000:ℚ) (3373627055587,3379019031675), powerIntervalFromScaled (21743895782431221/40000000000000000:ℚ) (4094025658932,4099402784269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3860397556265,3877446128392), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582)⟩,⟨powerIntervalFromScaled (585627964165331053/1000000000000000000:ℚ) (4566031735837,4571295640207), powerIntervalFromScaled (26009002978859221/40000000000000000:ℚ) (5322511431555,5327446974952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72042194753/102789888000:ℚ) (4640608499861,4657132194639), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5090078999088,5106017272252)⟩,⟨powerIntervalFromScaled (503558034598331053/1000000000000000000:ℚ) (3659889015188,3665299750622), powerIntervalFromScaled (22888159204475221/40000000000000000:ℚ) (4413507197123,4418815907105)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5362809640061,5378302118328), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206)⟩,⟨powerIntervalFromScaled (50543364984795243/125000000000000000:ℚ) (2653683277442,2658862447671), powerIntervalFromScaled (133737282588220163/250000000000000000:ℚ) (3998952082112,4004342617551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043)⟩,⟨powerIntervalFromScaled (64813388711832743/125000000000000000:ℚ) (3820168247723,3825574939218), powerIntervalFromScaled (161095991646220163/250000000000000000:ℚ) (5252606066402,5257578946371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5090078999088,5106017272252), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6056327984008,6070405133571)⟩,⟨powerIntervalFromScaled (53519336942732743/125000000000000000:ℚ) (2885706813451,2890982647984), powerIntervalFromScaled (140555548612545163/250000000000000000:ℚ) (4301165156463,4306501929240)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249096004963612769/500000000000000000:ℚ) (3602890507367,3608300217057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (306293168939362769/500000000000000000:ℚ) (4877253807684,4882403322870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6056327984008,6070405133571), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (261028600799712769/500000000000000000:ℚ) (3858550423313,3863954663716)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16685879442258,16725660735963)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5448760735963/10000000000000:ℚ) (4108142718348,4113517573987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4250113717011/10000000000000:ℚ) (2854720520889,2859985083365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17093187771117,17135862213308)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1464740553327/2500000000000:ℚ) (4569096427609,4574359354125)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16685879442258,16725660735963), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20121088374985,20186628979197)⟩,⟨powerIntervalFromScaled (404012599226506601/1000000000000000000:ℚ) (2650469271173,2655646898712), powerIntervalFromScaled (208628248069670163/250000000000000000:ℚ) (7671677882274,7674666965683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927)⟩,⟨powerIntervalFromScaled (284966362809706601/1000000000000000000:ℚ) (1589312235421,1593614338220), powerIntervalFromScaled (180872212087920163/250000000000000000:ℚ) (6223738008892,6228077243072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17093187771117,17135862213308), powerIntervalFromScaled (12041662493/8565824000:ℚ) (20798030127743,20868987360447)⟩,⟨powerIntervalFromScaled (444743432112406601/1000000000000000000:ℚ) (3050981423251,3056309242113), powerIntervalFromScaled (225687207600920163/250000000000000000:ℚ) (8607963014378,8609859624169)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20121088374985,20186628979197), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21968144641191,22048706479006)⟩,⟨powerIntervalFromScaled (173436091359849551/250000000000000000:ℚ) (5852464077209,5857073909975), powerIntervalFromScaled (47081567575986061/50000000000000000:ℚ) (9156563169038,9157749052849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20926838709374,20998838422064)⟩,⟨powerIntervalFromScaled (145894682476849551/250000000000000000:ℚ) (4542641907184,4547913174867), powerIntervalFromScaled (41832227291276061/50000000000000000:ℚ) (7700404426227,7703362386842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (20798030127743,20868987360447), powerIntervalFromScaled (75400312139/51394944000:ℚ) (22796774593658,22884315812497)⟩,⟨powerIntervalFromScaled (190359635178799551/250000000000000000:ℚ) (6707818444766,6711756266542), powerIntervalFromScaled (51259614243441061/50000000000000000:ℚ) (10370693436257,10371249060151)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21968144641191,22048706479006), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437)⟩,⟨powerIntervalFromScaled (815041680573481199/1000000000000000000:ℚ) (7410851426601,7414115792798), powerIntervalFromScaled (270783541071011877/250000000000000000:ℚ) (11239289398767,11241222288128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20926838709374,20998838422064), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500)⟩,⟨powerIntervalFromScaled (710911087391781199/1000000000000000000:ℚ) (6065856967803,6070315363380), powerIntervalFromScaled (246320020347586877/250000000000000000:ℚ) (9785076293481,9785388757864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (22796774593658,22884315812497), powerIntervalFromScaled (1963766233/1284873600:ℚ) (24893913245701,24999738477563)⟩,⟨powerIntervalFromScaled (897904675820181199/1000000000000000000:ℚ) (8540373281963,8542353969152), powerIntervalFromScaled (295794785824161877/250000000000000000:ℚ) (12789989381004,12794622735614)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25923820541014,26038933219373)⟩,⟨powerIntervalFromScaled (467613173524129061/500000000000000000:ℚ) (9065455540960,9066762878137), powerIntervalFromScaled (611937808189413229/500000000000000000:ℚ) (13438673247259,13444520589542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360)⟩,⟨powerIntervalFromScaled (419104986179579061/500000000000000000:ℚ) (7721523078904,7724458058855), powerIntervalFromScaled (567130927238763229/500000000000000000:ℚ) (12023850584785,12027112848615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (24893913245701,24999738477563), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27090052210521,27215913194338)⟩,⟨powerIntervalFromScaled (517197965549279061/500000000000000000:ℚ) (10507181870966,10507947031968), powerIntervalFromScaled (670786806937663229/500000000000000000:ℚ) (15370758483988,15380487215793)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25923820541014,26038933219373), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26967602026836,27092323223700)⟩,⟨powerIntervalFromScaled (548519779400662349/500000000000000000:ℚ) (11451008001250,11453291902266), powerIntervalFromScaled (1256114719529895433/1000000000000000000:ℚ) (13959703857504,13966559845341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26124631158139,26241577311521)⟩,⟨powerIntervalFromScaled (504113923724312349/500000000000000000:ℚ) (10120599280920,10120777857100), powerIntervalFromScaled (1171040128311995433/1000000000000000000:ℚ) (12598474771525,12602758882238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27090052210521,27215913194338), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28225430625089,28361982139808)⟩,⟨powerIntervalFromScaled (606831362876012349/500000000000000000:ℚ) (13274931224809,13280467683266), powerIntervalFromScaled (1383080611140695433/1000000000000000000:ℚ) (16071435361651,16082662754496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26967602026836,27092323223700), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28033451371312,28168179937478)⟩,⟨powerIntervalFromScaled (115855261656001787/100000000000000000:ℚ) (12402418822445,12406349855194), powerIntervalFromScaled (1323387072777719423/1000000000000000000:ℚ) (15066882806470,15075976110139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26124631158139,26241577311521), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294)⟩,⟨powerIntervalFromScaled (107425552969031787/100000000000000000:ℚ) (11104762216884,11106475119651), powerIntervalFromScaled (1243132878759319423/1000000000000000000:ℚ) (13749144595532,13755589454134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28225430625089,28361982139808), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29385777282607,29533475990049)⟩,⟨powerIntervalFromScaled (128433547638531787/100000000000000000:ℚ) (14420907447806,14428680232424), powerIntervalFromScaled (1459916678034819423/1000000000000000000:ℚ) (17394256905664,17408435006132)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28033451371312,28168179937478), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29121428337053,29266568265462)⟩,⟨powerIntervalFromScaled (1219735015787216649/1000000000000000000:ℚ) (13372210953116,13377931752000), powerIntervalFromScaled (1390374160834980397/1000000000000000000:ℚ) (16195574512456,16207072179891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060)⟩,⟨powerIntervalFromScaled (1140229154181016649/1000000000000000000:ℚ) (12116505720674,12119930063250), powerIntervalFromScaled (1315222966594780397/1000000000000000000:ℚ) (14931096123009,14939908397375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29385777282607,29533475990049), powerIntervalFromScaled (11523532303/6852659200:ℚ) (30571162464799,30730471090473)⟩,⟨powerIntervalFromScaled (1354967606916716649/1000000000000000000:ℚ) (15595780459071,15605985450024), powerIntervalFromScaled (1536764443336080397/1000000000000000000:ℚ) (18749926676054,18767282794950)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29121428337053,29266568265462), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29673733106563,29824231802238)⟩,⟨powerIntervalFromScaled (652437023461929051/500000000000000000:ℚ) (14759531485124,14767991289310), powerIntervalFromScaled (1400729417008707861/1000000000000000000:ℚ) (16372343448688,16384228395542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060), powerIntervalFromScaled (337086078367/205579776000:ℚ) (28955756797770,29099298837920)⟩,⟨powerIntervalFromScaled (615218639712529051/500000000000000000:ℚ) (13544210188833,13550259467181), powerIntervalFromScaled (1328236120576907861/1000000000000000000:ℚ) (15147716845498,15156978304498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (30571162464799,30730471090473), powerIntervalFromScaled (348856306271/205579776000:ℚ) (31173266163750,31338555143293)⟩,⟨powerIntervalFromScaled (724923729849229051/500000000000000000:ℚ) (17219025433060,17232803877304), powerIntervalFromScaled (1552161751114207861/1000000000000000000:ℚ) (19025396913068,19043416832150)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29673733106563,29824231802238), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30231591785743,30387552145382)⟩,⟨powerIntervalFromScaled (333951141227005457/250000000000000000:ℚ) (15274156622898,15283682383419), powerIntervalFromScaled (716694921809911727/500000000000000000:ℚ) (16933830687061,16946964315371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (28955756797770,29099298837920), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408)⟩,⟨powerIntervalFromScaled (316001733507180457/250000000000000000:ℚ) (14088205768498,14095314969862), powerIntervalFromScaled (681812799211211727/500000000000000000:ℚ) (15741786174249,15752302752525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348856306271/205579776000:ℚ) (31173266163750,31338555143293), powerIntervalFromScaled (88001660863/51394944000:ℚ) (31781655352894,31953042605006)⟩,⟨powerIntervalFromScaled (371439467656680457/250000000000000000:ℚ) (17846522893491,17861744463945), powerIntervalFromScaled (794969444791111727/500000000000000000:ℚ) (19706618710700,19726305264412)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30231591785743,30387552145382), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30795011596299,30956537141102)⟩,⟨powerIntervalFromScaled (341661741222949561/250000000000000000:ℚ) (15792838813707,15803464814495), powerIntervalFromScaled (73298471816101021/50000000000000000:ℚ) (17499861001463,17514281216043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30131917441585,30286898375224)⟩,⟨powerIntervalFromScaled (324389600255674561/250000000000000000:ℚ) (14638631726254,14646844913180), powerIntervalFromScaled (69950277986711021/50000000000000000:ℚ) (16342874308333,16354694495481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (31781655352894,31953042605006), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32396338513974,32573942692945)⟩,⟨powerIntervalFromScaled (380413330401724561/250000000000000000:ℚ) (18480816018088,18497529427073), powerIntervalFromScaled (81385499575316021/50000000000000000:ℚ) (20395265243846,20416671916433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30795011596299,30956537141102), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31363999707179,31531194578957)⟩,⟨powerIntervalFromScaled (698699898003502347/500000000000000000:ℚ) (16315439081998,16327199049507), powerIntervalFromScaled (1498466588534572187/1000000000000000000:ℚ) (18070291108593,18086035237857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30131917441585,30286898375224), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575)⟩,⟨powerIntervalFromScaled (665545190267802347/500000000000000000:ℚ) (15195361550686,15204722421013), powerIntervalFromScaled (1434374560196372187/1000000000000000000:ℚ) (16950852449296,16964024365590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32396338513974,32573942692945), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33017324064452,33201264555411)⟩,⟨powerIntervalFromScaled (778766243887252347/500000000000000000:ℚ) (19121782354056,19140035927153), powerIntervalFromScaled (1665473586179972187/1000000000000000000:ℚ) (21091211276688,21114391161919)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31363999707179,31531194578957), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31938563235410,32111532192752)⟩,⟨powerIntervalFromScaled (714030821390914107/500000000000000000:ℚ) (16841821603820,16854748708656), powerIntervalFromScaled (1530879733224063229/1000000000000000000:ℚ) (18644980824028,18662085621122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31333160451987,31500046794408)⟩,⟨powerIntervalFromScaled (682300803261414107/500000000000000000:ℚ) (15758272260083,15768824146775), powerIntervalFromScaled (1469731193389663229/1000000000000000000:ℚ) (17565595224461,17580166620255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33017324064452,33201264555411), powerIntervalFromScaled (72291530999/41115955200:ℚ) (33644620358561,33835017272787)⟩,⟨powerIntervalFromScaled (796697039254564107/500000000000000000:ℚ) (19769302485624,19789144161832), powerIntervalFromScaled (1703228241227563229/1000000000000000000:ℚ) (21794334551267,21819340352105)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31938563235410,32111532192752), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32518709246905,32697557661398)⟩,⟨powerIntervalFromScaled (1458631123602794543/1000000000000000000:ℚ) (17371853550483,17385980409131), powerIntervalFromScaled (97700458822593839/62500000000000000:ℚ) (19223792912526,19242294556580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31333160451987,31500046794408), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616)⟩,⟨powerIntervalFromScaled (1398090845260494543/1000000000000000000:ℚ) (16327244194549,16339030065652), powerIntervalFromScaled (94067130567706339/62500000000000000:ℚ) (18186980491256,18202998746537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (33644620358561,33835017272787), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34278235688331,34475209858639)⟩,⟨powerIntervalFromScaled (1629236835917894543/1000000000000000000:ℚ) (20423259873023,20444737205016), powerIntervalFromScaled (108810785055350089/62500000000000000:ℚ) (22504515633611,22531399661990)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32518709246905,32697557661398), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32810877878194,32992705726150)⟩,⟨powerIntervalFromScaled (751478964753763069/500000000000000000:ℚ) (18149582949121,18165513229698), powerIntervalFromScaled (391447657732499853/250000000000000000:ℚ) (19270286708063,19288901681720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616), powerIntervalFromScaled (9451011543/5482127360:ℚ) (32250594262333,32426719383874)⟩,⟨powerIntervalFromScaled (722703967085063069/500000000000000000:ℚ) (17141944309990,17155547784317), powerIntervalFromScaled (377297999175599853/250000000000000000:ℚ) (18259823434622,18276013372556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34278235688331,34475209858639), powerIntervalFromScaled (732366321533/411159552000:ℚ) (34597415566084,34797723900976)⟩,⟨powerIntervalFromScaled (839455286825063069/500000000000000000:ℚ) (21340618011306,21364441671693), powerIntervalFromScaled (436573112103149853/250000000000000000:ℚ) (22605190356348,22632343342019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32810877878194,32992705726150), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33104444757257,33289278609764)⟩,⟨powerIntervalFromScaled (303664750480126679/200000000000000000:ℚ) (18421686180499,18438259143075), powerIntervalFromScaled (395433812595793549/250000000000000000:ℚ) (19558041547684,19577361596775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/5482127360:ℚ) (32250594262333,32426719383874), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32559554333901,32738818533209)⟩,⟨powerIntervalFromScaled (292459078162906679/200000000000000000:ℚ) (17435734816063,17450007898731), powerIntervalFromScaled (381672310681918549/250000000000000000:ℚ) (18570362815864,18587289449390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (732366321533/411159552000:ℚ) (34597415566084,34797723900976), powerIntervalFromScaled (367758329357/205579776000:ℚ) (34918178284582,35121851260782)⟩,⟨powerIntervalFromScaled (339395504237926679/200000000000000000:ℚ) (21677421013719,21702120856076), powerIntervalFromScaled (441248128871243549/250000000000000000:ℚ) (22960200561608,22988307235088)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33104444757257,33289278609764), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33399410753309,33587277257039)⟩,⟨powerIntervalFromScaled (766832951867352563/500000000000000000:ℚ) (18694645174126,18711868797881), powerIntervalFromScaled (399414368488308821/250000000000000000:ℚ) (19846735447555,19866769150625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32559554333901,32738818533209), powerIntervalFromScaled (715126540087/411159552000:ℚ) (32870090556330,33052523727765)⟩,⟨powerIntervalFromScaled (739588430699552563/500000000000000000:ℚ) (17730995352233,17745948751830), powerIntervalFromScaled (386045530256458821/250000000000000000:ℚ) (18882476182961,18900150966196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (34918178284582,35121851260782), powerIntervalFromScaled (49244466393/27410636800:ℚ) (35240524863276,35447593046433)⟩,⟨powerIntervalFromScaled (857519628233602563/500000000000000000:ℚ) (22015790339630,22041378215173), powerIntervalFromScaled (445922263223158821/250000000000000000:ℚ) (23316888922752,23345961951065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33399410753309,33587277257039), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33695776732513,33886702609499)⟩,⟨powerIntervalFromScaled (96811513828532539/62500000000000000:ℚ) (18968444281992,18986326477012), powerIntervalFromScaled (403389281210062749/250000000000000000:ℚ) (20136352329860,20157108194773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (32870090556330,33052523727765), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461)⟩,⟨powerIntervalFromScaled (93503262597413789/62500000000000000:ℚ) (18027712031904,18043356411109), powerIntervalFromScaled (390417618534112749/250000000000000000:ℚ) (19196149398361,19214583739392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49244466393/27410636800:ℚ) (35240524863276,35447593046433), powerIntervalFromScaled (185454333269/102789888000:ℚ) (35564456317909,35774950362321)⟩,⟨powerIntervalFromScaled (108318477015826289/62500000000000000:ℚ) (22355712344526,22382200055982), powerIntervalFromScaled (450595475030612749/250000000000000000:ℚ) (23675241522527,23705293524144)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33695776732513,33886702609499), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33993543558008,34187555605419)⟩,⟨powerIntervalFromScaled (156427854453809113/100000000000000000:ℚ) (19243068012264,19261616619667), powerIntervalFromScaled (325886805646388707/200000000000000000:ℚ) (20426876271894,20448362735934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461), powerIntervalFromScaled (721427214449/411159552000:ℚ) (33495895626502,33684756788025)⟩,⟨powerIntervalFromScaled (151292126866469113/100000000000000000:ℚ) (18325871135345,18342217110952), powerIntervalFromScaled (315830829298508707/200000000000000000:ℚ) (19511368489271,19530573750154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (35564456317909,35774950362321), powerIntervalFromScaled (744967670257/411159552000:ℚ) (35889973660551,36103924308891)⟩,⟨powerIntervalFromScaled (175114650307769113/100000000000000000:ℚ) (22697173531768,22724572833411), powerIntervalFromScaled (364214179715828707/200000000000000000:ℚ) (24035244590228,24066288135073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33993543558008,34187555605419), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34292712089928,34489837179843)⟩,⟨powerIntervalFromScaled (394887178735025863/250000000000000000:ℚ) (19518501025848,19537723817912), powerIntervalFromScaled (822644005631487537/500000000000000000:ℚ) (20718291502680,20740516932649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (33495895626502,33684756788025), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025)⟩,⟨powerIntervalFromScaled (382445980447375863/250000000000000000:ℚ) (18625459105309,18642517248252), powerIntervalFromScaled (798316492190587537/500000000000000000:ℚ) (19828119643385,19848107140148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (35889973660551,36103924308891), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36217077899624,36434515982667)⟩,⟨powerIntervalFromScaled (442297931298600863/250000000000000000:ℚ) (23040160549074,23068483146762), powerIntervalFromScaled (919877945772687537/500000000000000000:ℚ) (24396884498235,24428932107694)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34292712089928,34489837179843), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34593283185428,34793548264619)⟩,⟨powerIntervalFromScaled (1594794575575704043/1000000000000000000:ℚ) (19794728133056,19814632813348), powerIntervalFromScaled (1661118902976610457/1000000000000000000:ℚ) (21010582399719,21033555092046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34128017779477,34323427593905)⟩,⟨powerIntervalFromScaled (1546640021671504043/1000000000000000000:ℚ) (18926462542828,18944243378210), powerIntervalFromScaled (1614106835905210457/1000000000000000000:ℚ) (20146389204786,20167170207431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36217077899624,36434515982667), powerIntervalFromScaled (751268344619/411159552000:ℚ) (36545770039932,36766726476287)⟩,⟨powerIntervalFromScaled (1787231156545304043/1000000000000000000:ℚ) (23384660185106,23413917736313), powerIntervalFromScaled (1858436724143410457/1000000000000000000:ℚ) (24760147758681,24793211905615)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34593283185428,34793548264619), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34895257698704,35098689788412)⟩,⟨powerIntervalFromScaled (805007985637999/500000000000000:ℚ) (20071734290395,20092328493904), powerIntervalFromScaled (1676926534285645897/1000000000000000000:ℚ) (21303733485823,21327461666671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34128017779477,34323427593905), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016)⟩,⟨powerIntervalFromScaled (781744715340449/500000000000000:ℚ) (19228868203152,19247382210274), powerIntervalFromScaled (1631575550946045897/1000000000000000000:ℚ) (20466163669991,20487749402503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (36545770039932,36766726476287), powerIntervalFromScaled (3772093409/2055797760:ℚ) (36876051082688,37100556878530)⟩,⟨powerIntervalFromScaled (902632328363199/500000000000000:ℚ) (23730659366184,23760863480045), powerIntervalFromScaled (1877113243297445897/1000000000000000000:ℚ) (25125021020228,25159114128989)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34895257698704,35098689788412), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35198636481016,35405262676734)⟩,⟨powerIntervalFromScaled (203151593569495373/125000000000000000:ℚ) (20349504597461,20370795890733), powerIntervalFromScaled (846355368967969913/500000000000000000:ℚ) (21597729426083,21622221251456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34766465260444,34968545108652)⟩,⟨powerIntervalFromScaled (197541501598320373/125000000000000000:ℚ) (19532662991847,19551920604241), powerIntervalFromScaled (824519490563869913/500000000000000000:ℚ) (20787429684151,20809831324507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (36876051082688,37100556878530), powerIntervalFromScaled (252523006327/137053184000:ℚ) (37207922025545,37436008274345)⟩,⟨powerIntervalFromScaled (227911510869295373/125000000000000000:ℚ) (24078145153111,24109307390462), powerIntervalFromScaled (947892648848519913/500000000000000000:ℚ) (25491491064954,25526625511396)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35198636481016,35405262676734), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35503420380710,35713267851966)⟩,⟨powerIntervalFromScaled (1640384755581678061/1000000000000000000:ℚ) (20628024293944,20650020175214), powerIntervalFromScaled (21355891855885441/12500000000000000:ℚ) (21892555024927,21917818580782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34766465260444,34968545108652), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078)⟩,⟨powerIntervalFromScaled (1597167633524478061/1000000000000000000:ℚ) (19837833961050,19857845566515), powerIntervalFromScaled (20831212247275441/12500000000000000:ℚ) (21110174037394,21133402717569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (37207922025545,37436008274345), powerIntervalFromScaled (380359678081/205579776000:ℚ) (37541383862619,37773081744886)⟩,⟨powerIntervalFromScaled (1841313310034578061/1000000000000000000:ℚ) (24427104738118,24459236611534), powerIntervalFromScaled (23930659222035441/12500000000000000:ℚ) (25859544805364,25895732916866)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35503420380710,35713267851966), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35809610243240,36022706233383)⟩,⟨powerIntervalFromScaled (1655531842138580233/1000000000000000000:ℚ) (20907278756729,20929986656060), powerIntervalFromScaled (431052050548970571/250000000000000000:ℚ) (22188195223270,22214238525631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35411246254134,35620118230563)⟩,⟨powerIntervalFromScaled (1613996159966380233/1000000000000000000:ℚ) (20144368305848,20165144246482), powerIntervalFromScaled (420987350478470571/250000000000000000:ℚ) (21434383661283,21458450467271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (37541383862619,37773081744886), powerIntervalFromScaled (763869693343/411159552000:ℚ) (37876437584518,38111778367532)⟩,⟨powerIntervalFromScaled (1859328190329480233/1000000000000000000:ℚ) (24777525441893,24810638415737), powerIntervalFromScaled (483278853902695571/250000000000000000:ℚ) (26229169281459,26266423336943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35809610243240,36022706233383), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36117206911187,36333578737170)⟩,⟨powerIntervalFromScaled (1670653859599946507/1000000000000000000:ℚ) (21187253497086,21210680776504), powerIntervalFromScaled (1739921137144690079/1000000000000000000:ℚ) (22484635095757,22511466090830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35411246254134,35620118230563), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413)⟩,⟨powerIntervalFromScaled (1630817460689346507/1000000000000000000:ℚ) (20452253360792,20473803933034), powerIntervalFromScaled (1701396104168990079/1000000000000000000:ℚ) (21760045625430,21784961597254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (37876437584518,38111778367532), powerIntervalFromScaled (63918335877/34263296000:ℚ) (38213084178371,38452099215924)⟩,⟨powerIntervalFromScaled (1877336593727746507/1000000000000000000:ℚ) (25129394710719,25163500201184), powerIntervalFromScaled (1951773185020090079/1000000000000000000:ℚ) (26600351657956,26638683887907)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (217/256:ℚ) (6997690013800,7009265365462)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36117206911187,36333578737170), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36271533059719,36489553070424)⟩,⟨powerIntervalFromScaled (846801422560457861/500000000000000000:ℚ) (21614383814535,21638919076633), powerIntervalFromScaled (69599066897753217/40000000000000000:ℚ) (22485685029602,22512518824829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413), powerIntervalFromScaled (1490109486613/822319104000:ℚ) (35898993257171,36113039880994)⟩,⟨powerIntervalFromScaled (827741794985307861/500000000000000000:ℚ) (20906387285763,20929092903303), powerIntervalFromScaled (68093014140033217/40000000000000000:ℚ) (21777434635328,21802396152358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (38213084178371,38452099215924), powerIntervalFromScaled (1537190398229/822319104000:ℚ) (38382005109812,38622869059271)⟩,⟨powerIntervalFromScaled (951595285919657861/500000000000000000:ℚ) (25637296194001,25672847119727), powerIntervalFromScaled (78132330853141217/40000000000000000:ℚ) (26630964469009,26669385962835)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6997690013800,7009265365462), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36271533059719,36489553070424), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36426211224284,36645886276455)⟩,⟨powerIntervalFromScaled (68047331030016743/40000000000000000:ℚ) (21756063593472,21780969138463), powerIntervalFromScaled (8738880612396439/5000000000000000:ℚ) (22633293080529,22660521262224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1490109486613/822319104000:ℚ) (35898993257171,36113039880994), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36062368885778,36278155794001)⟩,⟨powerIntervalFromScaled (66557171819824743/40000000000000000:ℚ) (21062606871969,21085713200001), powerIntervalFromScaled (8555015371169439/5000000000000000:ℚ) (21940032504013,21965420885940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1537190398229/822319104000:ℚ) (38382005109812,38622869059271), powerIntervalFromScaled (154034073541/82231910400:ℚ) (38551324627851,38794045359989)⟩,⟨powerIntervalFromScaled (76489219230388743/40000000000000000:ℚ) (25815642522145,25851704541757), powerIntervalFromScaled (9812960154163439/5000000000000000:ℚ) (26816339168213,26855302303553)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (219/256:ℚ) (7137743923516,7148895051191)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36426211224284,36645886276455), powerIntervalFromScaled (250535803997/137053184000:ℚ) (36581241509406,36802578468928)⟩,⟨powerIntervalFromScaled (1708757376400642121/1000000000000000000:ℚ) (21897917278584,21923194925077), powerIntervalFromScaled (109723092628490191/62500000000000000:ℚ) (22781090779641,22808715277976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36062368885778,36278155794001), powerIntervalFromScaled (59856406439/32892764160:ℚ) (36226141371204,36443676283120)⟩,⟨powerIntervalFromScaled (1672373142550042121/1000000000000000000:ℚ) (21219159492486,21242669100546), powerIntervalFromScaled (107479953967190191/62500000000000000:ℚ) (22102983807702,22128801766514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (38551324627851,38794045359989), powerIntervalFromScaled (514497024197/274106368000:ℚ) (38721042854910,38965628251243)⟩,⟨powerIntervalFromScaled (1921268716757342121/1000000000000000000:ℚ) (25994346497818,26030922460437), powerIntervalFromScaled (123242153767958941/62500000000000000:ℚ) (27002093635052,27041601419030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7137743923516,7148895051191), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (36581241509406,36802578468928), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36736624019434,36959629761321)⟩,⟨powerIntervalFromScaled (1716325129002563649/1000000000000000000:ℚ) (22039943102925,22065594661043), powerIntervalFromScaled (440839182905281049/250000000000000000:ℚ) (22929076313871,22957099050372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/32892764160:ℚ) (36226141371204,36443676283120), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796)⟩,⟨powerIntervalFromScaled (1680815115182363649/1000000000000000000:ℚ) (21376043610983,21399959062895), powerIntervalFromScaled (432088475992156049/250000000000000000:ℚ) (22266286982605,22292537224570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (514497024197/274106368000:ℚ) (38721042854910,38965628251243), powerIntervalFromScaled (386660352443/205579776000:ℚ) (38891159913203,39137617865969)⟩,⟨powerIntervalFromScaled (1930305263552963649/1000000000000000000:ℚ) (26173406593538,26210499342259), powerIntervalFromScaled (495288885521481049/250000000000000000:ℚ) (27188226313341,27228281747059)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (221/256:ℚ) (7279289404673,7289998903626)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36736624019434,36959629761321), powerIntervalFromScaled (44386696433/24185856000:ℚ) (36892358858543,37117040266923)⟩,⟨powerIntervalFromScaled (861943257790199803/500000000000000000:ℚ) (22182139307342,22208166578731), powerIntervalFromScaled (1771137851722943287/1000000000000000000:ℚ) (23077247877920,23105670765469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796), powerIntervalFromScaled (500903611779/274106368000:ℚ) (36554877414193,36775931535234)⟩,⟨powerIntervalFromScaled (844627598764799803/500000000000000000:ℚ) (21533257699097,21557581552972), powerIntervalFromScaled (1737026978554043287/1000000000000000000:ℚ) (22429940472839,22456625698511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (38891159913203,39137617865969), powerIntervalFromScaled (91164220409/48371712000:ℚ) (39061675924726,39310014336877)⟩,⟨powerIntervalFromScaled (969670052478649803/500000000000000000:ℚ) (26352821289063,26390433660959), powerIntervalFromScaled (1990435258718343287/1000000000000000000:ℚ) (27374735654095,27415341732632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7279289404673,7289998903626), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (36892358858543,37117040266923), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37048446130732,37274810098835)⟩,⟨powerIntervalFromScaled (4328603795625599/2500000000000000:ℚ) (22324504140390,22350908918228), powerIntervalFromScaled (1778912823007930463/1000000000000000000:ℚ) (23225603674173,23254428617017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (500903611779/274106368000:ℚ) (36554877414193,36775931535234), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36719841222034,36942666570396)⟩,⟨powerIntervalFromScaled (4244233434538099/2500000000000000:ℚ) (21690800236316,21715535044556), powerIntervalFromScaled (1745698470164030463/1000000000000000000:ℚ) (22593942730329,22621065634546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91164220409/48371712000:ℚ) (39061675924726,39310014336877), powerIntervalFromScaled (258823680689/137053184000:ℚ) (39232591011270,39482817796449)⟩,⟨powerIntervalFromScaled (4870933062171349/2500000000000000:ℚ) (26532589071281,26570723897406), powerIntervalFromScaled (1999713592769330463/1000000000000000000:ℚ) (27561620115432,27602779827845)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (223/256:ℚ) (7422328628449,7432578934404)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37048446130732,37274810098835), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37204885939828,37432939369974)⟩,⟨powerIntervalFromScaled (434747529804848831/250000000000000000:ℚ) (22467035858262,22493819927270), powerIntervalFromScaled (1786681626221257311/1000000000000000000:ℚ) (23374141912635,23403370806394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36719841222034,36942666570396), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (36885202387253,37109806726009)⟩,⟨powerIntervalFromScaled (426532407087398831/250000000000000000:ℚ) (21848669709909,21873818019210), powerIntervalFromScaled (1754368361824757311/1000000000000000000:ℚ) (22758292214729,22785855486618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (39232591011270,39482817796449), powerIntervalFromScaled (311218484263/164463820800:ℚ) (39403905294411,39656028376941)⟩,⟨powerIntervalFromScaled (489351151818298831/250000000000000000:ℚ) (26712708434173,26751368539563), powerIntervalFromScaled (2008990526917957311/1000000000000000000:ℚ) (27748878162508,27790594491837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7422328628449,7432578934404), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37204885939828,37432939369974), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37361678389484,37591428193069)⟩,⟨powerIntervalFromScaled (349306460157157127/200000000000000000:ℚ) (22609732724720,22636897861168), powerIntervalFromScaled (1794444242205334719/1000000000000000000:ℚ) (23522860810855,23552495542530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (36885202387253,37109806726009), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557)⟩,⟨powerIntervalFromScaled (342912789105657127/200000000000000000:ℚ) (22006864614830,22032428966183), powerIntervalFromScaled (1763036636654134719/1000000000000000000:ℚ) (22922987393329,22950993716302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311218484263/164463820800:ℚ) (39403905294411,39656028376941), powerIntervalFromScaled (48726336203/25697472000:ℚ) (39575618895519,39829646210383)⟩,⟨powerIntervalFromScaled (393286847248817127/200000000000000000:ℚ) (26893177878709,26932366082390), powerIntervalFromScaled (2018266043936734719/1000000000000000000:ℚ) (27936508267445,27978784190710)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (225/256:ℚ) (7566863749576,7576637139745)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37361678389484,37591428193069), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37518823583182,37750276680663)⟩,⟨powerIntervalFromScaled (350813609067299219/200000000000000000:ℚ) (22752593011012,22780140982728), powerIntervalFromScaled (1802200651898772417/1000000000000000000:ℚ) (23671758593848,23701801041828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37217117287937,37445302940290)⟩,⟨powerIntervalFromScaled (344599261966279219/200000000000000000:ℚ) (22165383453621,22191366382317), powerIntervalFromScaled (1771703277861472417/1000000000000000000:ℚ) (23088026740967,23116478792731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (39575618895519,39829646210383), powerIntervalFromScaled (520797698559/274106368000:ℚ) (39747731935752,40003671428583)⟩,⟨powerIntervalFromScaled (395092419187999219/200000000000000000:ℚ) (27073995912787,27113715027773), powerIntervalFromScaled (2027540126690772417/1000000000000000000:ℚ) (28124508909256,28167347397466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7566863749576,7576637139745), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37518823583182,37750276680663), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37676321624229,37909484945117)⟩,⟨powerIntervalFromScaled (1761597335347853433/1000000000000000000:ℚ) (22895614995816,22923547562199), powerIntervalFromScaled (226243854541970507/125000000000000000:ℚ) (23820833494034,23851285528104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37217117287937,37445302940290), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221)⟩,⟨powerIntervalFromScaled (1731426705823353433/1000000000000000000:ℚ) (22324224736348,22350628771980), powerIntervalFromScaled (222546033593270507/125000000000000000:ℚ) (23253408739947,23282309192495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (520797698559/274106368000:ℚ) (39747731935752,40003671428583), powerIntervalFromScaled (782771716429/411159552000:ℚ) (39920244536064,40178104163123)⟩,⟨powerIntervalFromScaled (1984488170604853433/1000000000000000000:ℚ) (27255161051162,27295413884463), powerIntervalFromScaled (254601594767045507/125000000000000000:ℚ) (28312878573769,28356282591914)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (227/256:ℚ) (7712896906617,7722175500708)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37676321624229,37909484945117), powerIntervalFromScaled (763473121471/411159552000:ℚ) (37834172615766,38069053098606)⟩,⟨powerIntervalFromScaled (442280038345889887/250000000000000000:ℚ) (23038796965153,23067115877178), powerIntervalFromScaled (454423694161309033/250000000000000000:ℚ) (23970083751167,24000947232515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221), powerIntervalFromScaled (507204286141/274106368000:ℚ) (37550623110265,37782421259125)⟩,⟨powerIntervalFromScaled (434963779537839887/250000000000000000:ℚ) (22483386980494,22510214646960), powerIntervalFromScaled (447257898174284033/250000000000000000:ℚ) (23419131879951,23448483399574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (39920244536064,40178104163123), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40093156817199,40352944545365)⟩,⟨powerIntervalFromScaled (498378111141764887/250000000000000000:ℚ) (27436671815376,27477461167995), powerIntervalFromScaled (511520980330284033/250000000000000000:ℚ) (28501615753568,28545588260631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7712896906617,7722175500708), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (37834172615766,38069053098606), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37992376660758,38228981253122)⟩,⟨powerIntervalFromScaled (355327296418982979/200000000000000000:ℚ) (23182137212338,23210844212565), powerIntervalFromScaled (1825432454049907527/1000000000000000000:ℚ) (24119507612266,24150784393494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (37550623110265,37782421259125), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545)⟩,⟨powerIntervalFromScaled (349656306308962979/200000000000000000:ℚ) (22642868710884,22670122526391), powerIntervalFromScaled (1797693233192207527/1000000000000000000:ℚ) (23585194657968,23614999905249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40093156817199,40352944545365), powerIntervalFromScaled (26197401787/13705318400:ℚ) (40266468899694,40528192706445)⟩,⟨powerIntervalFromScaled (400506980447642979/200000000000000000:ℚ) (27618526733677,27659855400620), powerIntervalFromScaled (2055353599382207527/1000000000000000000:ℚ) (28690718947912,28735262896864)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (229/256:ℚ) (7860430222225,7869195983442)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37992376660758,38228981253122), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38150933862005,38389269520475)⟩,⟨powerIntervalFromScaled (892073152109514551/500000000000000000:ℚ) (23325634037888,23354730860475), powerIntervalFromScaled (1833163849865261819/1000000000000000000:ℚ) (24269103331545,24300795256672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545), powerIntervalFromScaled (305582706557/164463820800:ℚ) (37885720844748,38121162759790)⟩,⟨powerIntervalFromScaled (878352965407414551/500000000000000000:ℚ) (22802668459607,22830350936672), powerIntervalFromScaled (1806353173796761819/1000000000000000000:ℚ) (23751595578201,23781857208022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (40266468899694,40528192706445), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (40440180903884,40703848777283)⟩,⟨powerIntervalFromScaled (1005777764056314551/500000000000000000:ℚ) (27800724340958,27842595111234), powerIntervalFromScaled (2064621775546061819/1000000000000000000:ℚ) (28880186662676,28925305000481)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7860430222225,7869195983442), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38150933862005,38389269520475), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38309844322134,38549918012294)⟩,⟨powerIntervalFromScaled (447912400644811089/250000000000000000:ℚ) (23469285749486,23498774120195), powerIntervalFromScaled (73635557819972359/40000000000000000:ℚ) (24418869170356,24450978074830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (37885720844748,38121162759790), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935)⟩,⟨powerIntervalFromScaled (441282075213386089/250000000000000000:ℚ) (22962784765940,22990898411395), powerIntervalFromScaled (72600455926536359/40000000000000000:ℚ) (23918333151995,23949053813534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (40440180903884,40703848777283), powerIntervalFromScaled (789072390791/411159552000:ℚ) (40614292949896,40879912888575)⟩,⟨powerIntervalFromScaled (505143576691786089/250000000000000000:ℚ) (27983263178700,28025678835325), powerIntervalFromScaled (82955537325096359/40000000000000000:ℚ) (29070017410280,29115713077897)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (231/256:ℚ) (8009465803398,8017700539424)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38309844322134,38549918012294), powerIntervalFromScaled (256468658737/137053184000:ℚ) (38469108143606,38710926840024)⟩,⟨powerIntervalFromScaled (56223323752596717/31250000000000000:ℚ) (23613090661884,23642972298090), powerIntervalFromScaled (1848607722450932123/1000000000000000000:ℚ) (24568803397114,24601331107819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38222411478420,38461528515823)⟩,⟨powerIntervalFromScaled (27711697291137421/15625000000000000:ℚ) (23123216176253,23151763491245), powerIntervalFromScaled (1823667890030832123/1000000000000000000:ℚ) (24085405897754,24116588234494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (40614292949896,40879912888575), powerIntervalFromScaled (527098372921/274106368000:ℚ) (40788805157655,41056385170799)⟩,⟨powerIntervalFromScaled (63424725714352967/31250000000000000:ℚ) (28166141794885,28209105114884), powerIntervalFromScaled (2083153555528432123/1000000000000000000:ℚ) (29260209709625,29306485642009)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8009465803398,8017700539424), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (38469108143606,38710926840024), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38628725428711,38872296114932)⟩,⟨powerIntervalFromScaled (903318279861334473/500000000000000000:ℚ) (23757047096866,23787323707568), powerIntervalFromScaled (928160081154905469/500000000000000000:ℚ) (24718904287241,24751852622504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38222411478420,38461528515823), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067)⟩,⟨powerIntervalFromScaled (890983446602034473/500000000000000000:ℚ) (23283961243947,23312944723946), powerIntervalFromScaled (916161316611655469/500000000000000000:ℚ) (24252812340873,24284458990595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (40788805157655,41056385170799), powerIntervalFromScaled (198055681993/102789888000:ℚ) (40963717646880,41233265754214)⟩,⟨powerIntervalFromScaled (1019303130563784473/500000000000000000:ℚ) (28349358743949,28392872498361), powerIntervalFromScaled (1046208563119005469/500000000000000000:ℚ) (29450762086025,29497621212130)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (233/256:ℚ) (8160005741736,8167691105698)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38628725428711,38872296114932), powerIntervalFromScaled (772372403581/411159552000:ℚ) (38788696279575,39034025948103)⟩,⟨powerIntervalFromScaled (907060092286321119/500000000000000000:ℚ) (23901153383154,23931826668985), powerIntervalFromScaled (14562705052772609/7812500000000000:ℚ) (24869170123093,24902540892691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067), powerIntervalFromScaled (513504960503/274106368000:ℚ) (38560695994857,38803519597049)⟩,⟨powerIntervalFromScaled (895191542848421119/500000000000000000:ℚ) (23445018529360,23474440664160), powerIntervalFromScaled (28765243932023343/15625000000000000:ℚ) (24420551013649,24452664608440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (40963717646880,41233265754214), powerIntervalFromScaled (12700766345/6578552832:ℚ) (41139030537090,41410554768863)⟩,⟨powerIntervalFromScaled (1023809703194771119/500000000000000000:ℚ) (28532912586694,28576979540576), powerIntervalFromScaled (16419368193991359/7812500000000000:ℚ) (29641673071146,29689118313927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8160005741736,8167691105698), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (38788696279575,39034025948103), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38949020798154,39196116450443)⟩,⟨powerIntervalFromScaled (182159721779120403/100000000000000000:ℚ) (24045407856386,24076479509617), powerIntervalFromScaled (233965744694309127/125000000000000000:ℚ) (25019599193913,25053394199085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (38560695994857,38803519597049), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921)⟩,⟨powerIntervalFromScaled (179879718931940403/100000000000000000:ℚ) (23606386599722,23636249873441), powerIntervalFromScaled (231203351162784127/125000000000000000:ℚ) (24588620455221,24621203621474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (41139030537090,41410554768863), powerIntervalFromScaled (265124355051/137053184000:ℚ) (41314743947601,41588252344569)⟩,⟨powerIntervalFromScaled (205663064354270403/100000000000000000:ℚ) (28716801890259,28761424802686), powerIntervalFromScaled (263867443370884127/125000000000000000:ℚ) (29832941202946,29880975479360)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (235/256:ℚ) (8312052113681,8319169605103)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38949020798154,39196116450443), powerIntervalFromScaled (775338830951/411159552000:ℚ) (39109699086240,39358567732681)⟩,⟨powerIntervalFromScaled (1829067642617539793/1000000000000000000:ℚ) (24189808859011,24221280563566), powerIntervalFromScaled (469854819141144749/250000000000000000:ℚ) (25170189795754,25204410829205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (38900575374212,39147137069608)⟩,⟨powerIntervalFromScaled (1807209189356439793/1000000000000000000:ℚ) (23768064029048,23798370920135), powerIntervalFromScaled (464569052564319749/250000000000000000:ℚ) (24757019211485,24790074569902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (41314743947601,41588252344569), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (41490857997529,41766358610940)⟩,⟨powerIntervalFromScaled (2065639957562239793/1000000000000000000:ℚ) (28901025228023,28946206852096), powerIntervalFromScaled (530049591097619749/250000000000000000:ℚ) (30024565025597,30073191246607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8312052113681,8319169605103), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (39109699086240,39358567732681), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39270731245458,39521379905366)⟩,⟨powerIntervalFromScaled (183653144237231849/100000000000000000:ℚ) (24334354740256,24366228171721), powerIntervalFromScaled (1887106185728907311/1000000000000000000:ℚ) (25320940231435,25355589077346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (38900575374212,39147137069608), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805)⟩,⟨powerIntervalFromScaled (181561907116951849/100000000000000000:ℚ) (23930049398084,23960802379322), powerIntervalFromScaled (1866923798672807311/1000000000000000000:ℚ) (24925745835032,24959276000625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (41490857997529,41766358610940), powerIntervalFromScaled (399261701167/205579776000:ℚ) (41667372805787,41944873697370)⟩,⟨powerIntervalFromScaled (207464733350121849/100000000000000000:ℚ) (29085581179563,29131324262409), powerIntervalFromScaled (2129455564929307311/1000000000000000000:ℚ) (30216543089454,30265764160031)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (237/256:ℚ) (8465606980755,8472137946502)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39270731245458,39521379905366), powerIntervalFromScaled (259435086107/137053184000:ℚ) (39432117377268,39684553078870)⟩,⟨powerIntervalFromScaled (921994300228357981/500000000000000000:ℚ) (24479043856064,24511320681690), powerIntervalFromScaled (947393333538713199/500000000000000000:ℚ) (25471848810465,25506927244501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39242050593233,39492381995983)⟩,⟨powerIntervalFromScaled (912013410097907981/500000000000000000:ℚ) (24092341294230,24123542832738), powerIntervalFromScaled (937784779394363199/500000000000000000:ℚ) (25094798885072,25128806467165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (41667372805787,41944873697370), powerIntervalFromScaled (533399047283/274106368000:ℚ) (41844288491093,42123797733036)⟩,⟨powerIntervalFromScaled (1041826378244807981/500000000000000000:ℚ) (29270468330589,29316775613367), powerIntervalFromScaled (1069355566247013199/500000000000000000:ℚ) (30408873950963,30458692770086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8465606980755,8472137946502), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (39432117377268,39684553078870), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39593857582967,39848087363389)⟩,⟨powerIntervalFromScaled (18514391003512617/10000000000000000:ℚ) (24623874569017,24656556447739), powerIntervalFromScaled (380492140545227881/200000000000000000:ℚ) (25622913848997,25658423638315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39242050593233,39492381995983), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386)⟩,⟨powerIntervalFromScaled (18324324219477617/10000000000000000:ℚ) (24254938311474,24286590868710), powerIntervalFromScaled (376842694985167881/200000000000000000:ℚ) (25264176927366,25298664529599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (41844288491093,42123797733036), powerIntervalFromScaled (9431455759/4837171200:ℚ) (42021605171961,42303130846903)⟩,⟨powerIntervalFromScaled (20926562117337617/10000000000000000:ℚ) (29455685272883,29502559490785), powerIntervalFromScaled (429593010215507881/200000000000000000:ℚ) (30601556172622,30651975633284)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (239/256:ℚ) (8620672389796,8626598024996)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39593857582967,39848087363389), powerIntervalFromScaled (781271685691/411159552000:ℚ) (39755951963685,40011982868940)⟩,⟨powerIntervalFromScaled (464720731403981519/250000000000000000:ℚ) (24768845248301,24801933830740), powerIntervalFromScaled (191012827487576927/100000000000000000:ℚ) (25774133669760,25810076573019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386), powerIntervalFromScaled (103961126973/54821273600:ℚ) (39585122625293,39839255435031)⟩,⟨powerIntervalFromScaled (460208965503006519/250000000000000000:ℚ) (24417839050315,24449945082080), powerIntervalFromScaled (189285553148486927/100000000000000000:ℚ) (25433878534152,25468848754480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (42021605171961,42303130846903), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42199322966710,42482873167723)⟩,⟨powerIntervalFromScaled (525414421128831519/250000000000000000:ℚ) (29641230604237,29688674486495), powerIntervalFromScaled (215721730475406927/100000000000000000:ℚ) (30794588322917,30845611312124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8620672389796,8626598024996), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (39755951963685,40011982868940), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39918400620391,40176239705368)⟩,⟨powerIntervalFromScaled (1866320059888592653/1000000000000000000:ℚ) (24913954269632,24947451198105), powerIntervalFromScaled (479447341452973719/250000000000000000:ℚ) (25925506602018,25961884369383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (39585122625293,39839255435031), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713)⟩,⟨powerIntervalFromScaled (1849237126049392653/1000000000000000000:ℚ) (24581042117704,24613604074147), powerIntervalFromScaled (475373928236598719/250000000000000000:ℚ) (25603902284091,25639357714788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42199322966710,42482873167723), powerIntervalFromScaled (33534336529/17131648000:ℚ) (42377441993461,42663024824033)⟩,⟨powerIntervalFromScaled (2110657160191092653/1000000000000000000:ℚ) (29827102928403,29875119198288), powerIntervalFromScaled (541616969419598719/250000000000000000:ℚ) (30987968976261,31039598375036)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (241/256:ℚ) (8777250373182,8782551722141)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39918400620391,40176239705368), powerIntervalFromScaled (784238113061/411159552000:ℚ) (40081203653892,40340857982340)⟩,⟨powerIntervalFromScaled (1873750486884981571/1000000000000000000:ℚ) (25059200015203,25093106923738), powerIntervalFromScaled (1925443957903223361/1000000000000000000:ℚ) (26077030981495,26113845354650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39929792440417,40187758442002)⟩,⟨powerIntervalFromScaled (1857636199793481571/1000000000000000000:ℚ) (24744546126970,24777566452588), powerIntervalFromScaled (1910134003869423361/1000000000000000000:ℚ) (25774246762185,25810189989847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (42377441993461,42663024824033), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (42555962370138,42843585944162)⟩,⟨powerIntervalFromScaled (2119654624191981571/1000000000000000000:ℚ) (30013300855028,30061892229857), powerIntervalFromScaled (2175716754085423361/1000000000000000000:ℚ) (31181696712942,31233935396327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8777250373182,8782551722141), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (40081203653892,40340857982340), powerIntervalFromScaled (392860663373/205579776000:ℚ) (40244361164829,40505837809351)⟩,⟨powerIntervalFromScaled (940587095198992851/500000000000000000:ℚ) (25204580873640,25238899387978), powerIntervalFromScaled (966546016800869521/500000000000000000:ℚ) (26228705150336,26265957862489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39929792440417,40187758442002), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248)⟩,⟨powerIntervalFromScaled (933016534525242851/500000000000000000:ℚ) (24908349697755,24941830831399), powerIntervalFromScaled (959385194445719521/500000000000000000:ℚ) (25944910559726,25981344165272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (42555962370138,42843585944162), powerIntervalFromScaled (807974413877/411159552000:ℚ) (42734884214469,43024556656225)⟩,⟨powerIntervalFromScaled (1064325031011292851/500000000000000000:ℚ) (30199822999601,30248992190740), powerIntervalFromScaled (1092481959144569521/500000000000000000:ℚ) (31375770119064,31428620956124)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (243/256:ℚ) (8935342949056,8940000906158)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (40244361164829,40505837809351), powerIntervalFromScaled (262401513477/137053184000:ℚ) (40407873253686,40671179295720)⟩,⟨powerIntervalFromScaled (944295577148184249/500000000000000000:ℚ) (25350095239924,25384826977534), powerIntervalFromScaled (77629343017647029/40000000000000000:ℚ) (26380527457038,26418220232930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40276061005299,40537892068576)⟩,⟨powerIntervalFromScaled (937213859849184249/500000000000000000:ℚ) (25072451455952,25106395830828), powerIntervalFromScaled (77096194109071029/40000000000000000:ℚ) (26115892274217,26152818832892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (42734884214469,43024556656225), powerIntervalFromScaled (107939944329/54821273600:ℚ) (42914207643986,43205937088130)⟩,⟨powerIntervalFromScaled (1068821729630184249/500000000000000000:ℚ) (30386667983398,30436417696265), powerIntervalFromScaled (87768374187287029/40000000000000000:ℚ) (31570187786494,31623653640317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8935342949056,8940000906158), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (40407873253686,40671179295720), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40571740020782,40836882550595)⟩,⟨powerIntervalFromScaled (379200272505042583/200000000000000000:ℚ) (25495741515365,25530888085451), powerIntervalFromScaled (60886517688668873/31250000000000000:ℚ) (26532496256416,26570630812330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40276061005299,40537892068576), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891)⟩,⟨powerIntervalFromScaled (376564027537302583/200000000000000000:ℚ) (25236850033640,25271260077316), powerIntervalFromScaled (60501168130218873/31250000000000000:ℚ) (26287190509325,26324612590701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (42914207643986,43205937088130), powerIntervalFromScaled (405562375529/205579776000:ℚ) (43093932776028,43387727367573)⟩,⟨powerIntervalFromScaled (429326960311042583/200000000000000000:ℚ) (30573834433425,30624167367494), powerIntervalFromScaled (68857907741725123/31250000000000000:ℚ) (31764948312812,31819032040512)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (245/256:ℚ) (9094952121541,9098947432133)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40571740020782,40836882550595), powerIntervalFromScaled (790170967801/411159552000:ℚ) (40735961566278,41002947682949)⟩,⟨powerIntervalFromScaled (1903404799103993723/1000000000000000000:ℚ) (25641518107520,25677081111032), powerIntervalFromScaled (1955996988086226617/1000000000000000000:ℚ) (26684609909521,26723187953292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891), powerIntervalFromScaled (526106309227/274106368000:ℚ) (40623929283337,40889657362879)⟩,⟨powerIntervalFromScaled (1891210309034793723/1000000000000000000:ℚ) (25401544069020,25436422203427), powerIntervalFromScaled (1944667956079226617/1000000000000000000:ℚ) (26458803874802,26496724042781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (43093932776028,43387727367573), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43274059727738,43569927622043)⟩,⟨powerIntervalFromScaled (2155624074628593723/1000000000000000000:ℚ) (30761320982365,30812239831170), powerIntervalFromScaled (2212694981995626617/1000000000000000000:ℚ) (31960050301242,32014754753961)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9094952121541,9098947432133), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (40735961566278,41002947682949), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40900537990174,41169374801584)⟩,⟨powerIntervalFromScaled (29856272626985187/15625000000000000:ℚ) (25787423430165,25823404459805), powerIntervalFromScaled (1963618824364342971/1000000000000000000:ℚ) (26836866783621,26875890014641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (40623929283337,40889657362879), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005)⟩,⟨powerIntervalFromScaled (59362444369779749/31250000000000000:ℚ) (25566532206353,25601880847788), powerIntervalFromScaled (1953296565406442971/1000000000000000000:ℚ) (26630730986439,26669151799257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43274059727738,43569927622043), powerIntervalFromScaled (271425029413/137053184000:ℚ) (43454588616069,43752537978821)⟩,⟨powerIntervalFromScaled (33822051004266437/15625000000000000:ℚ) (30949126268525,31000633719663), powerIntervalFromScaled (2221935142088042971/1000000000000000000:ℚ) (32155492360622,32210820383535)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (247/256:ℚ) (9256079880949,9259393142221)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40900537990174,41169374801584), powerIntervalFromScaled (793137395171/411159552000:ℚ) (41065469392310,41336164015132)⟩,⟨powerIntervalFromScaled (1918191293762280051/1000000000000000000:ℚ) (25933455903226,25969856543463), powerIntervalFromScaled (1971234057727531389/1000000000000000000:ℚ) (26989265252126,27028735361355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40973398234649,41243055369517)⟩,⟨powerIntervalFromScaled (1907983856240180051/1000000000000000000:ℚ) (25731813095898,25767634655029), powerIntervalFromScaled (1961923193166031389/1000000000000000000:ℚ) (26802970465997,26841894476224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (43454588616069,43752537978821), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (43635519557777,43935558564981)⟩,⟨powerIntervalFromScaled (2173596356351780051/1000000000000000000:ℚ) (31137248935787,31189347670922), powerIntervalFromScaled (2231173512712431389/1000000000000000000:ℚ) (32351273105332,32407227537648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9256079880949,9259393142221), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (41065469392310,41336164015132), powerIntervalFromScaled (99327576107/51394944000:ℚ) (41230755872368,41503315432053)⟩,⟨powerIntervalFromScaled (1925574320250657883/1000000000000000000:ℚ) (26079613952734,26116435779809), powerIntervalFromScaled (1978842671110562219/1000000000000000000:ℚ) (27141803694550,27181722364523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40973398234649,41243055369517), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444)⟩,⟨powerIntervalFromScaled (1916367204484557883/1000000000000000000:ℚ) (25897385393856,25933682275725), powerIntervalFromScaled (1970547824449662219/1000000000000000000:ℚ) (26975520941148,27014950695693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (43635519557777,43935558564981), powerIntervalFromScaled (40871271271/20557977600:ℚ) (43816852669431,44118989507390)⟩,⟨powerIntervalFromScaled (2182579336797357883/1000000000000000000:ℚ) (31325687633542,31378380328408), powerIntervalFromScaled (2240410078644262219/1000000000000000000:ℚ) (32547391155255,32603974830220)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (249/256:ℚ) (9418728203993,9421339865839)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (41230755872368,41503315432053), powerIntervalFromScaled (265367940847/137053184000:ℚ) (41396397529872,41670829160635)⟩,⟨powerIntervalFromScaled (1932950511906001809/1000000000000000000:ℚ) (26225896010781,26263140592717), powerIntervalFromScaled (993222323762922269/500000000000000000:ℚ) (27294480496447,27334849401283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41324468816103,41598087129598)⟩,⟨powerIntervalFromScaled (1924748250862201809/1000000000000000000:ℚ) (26063247762308,26100022366333), powerIntervalFromScaled (989585222211072269/500000000000000000:ℚ) (27148381045417,27188319085527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (43816852669431,44118989507390), powerIntervalFromScaled (546000396007/274106368000:ℚ) (43998588067405,44302830932711)⟩,⟨powerIntervalFromScaled (2191560191612301809/1000000000000000000:ℚ) (31514441016667,31567730341073), powerIntervalFromScaled (1124822412366722269/500000000000000000:ℚ) (32743845135721,32801060880618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9418728203993,9421339865839), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (41396397529872,41670829160635), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41562394464187,41838705308999)⟩,⟨powerIntervalFromScaled (1940319853113949687/1000000000000000000:ℚ) (26372300515460,26409969412074), powerIntervalFromScaled (1994039970063813383/1000000000000000000:ℚ) (27447294049380,27488114854792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41324468816103,41598087129598), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576)⟩,⟨powerIntervalFromScaled (1933126981737049687/1000000000000000000:ℚ) (26229398869158,26266653589140), powerIntervalFromScaled (1987791038321513383/1000000000000000000:ℚ) (27321549418129,27361998279394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (43998588067405,44302830932711), powerIntervalFromScaled (820575762601/411159552000:ℚ) (44180725867885,44487082967399)⟩,⟨powerIntervalFromScaled (2200538906867249687/1000000000000000000:ℚ) (31703507745442,31757396363276), powerIntervalFromScaled (2258877735903813383/1000000000000000000:ℚ) (32940633677456,32998484313612)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (251/256:ℚ) (9582899053986,9584789419852)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41562394464187,41838705308999), powerIntervalFromScaled (799070249911/411159552000:ℚ) (41728746774522,42006943985097)⟩,⟨powerIntervalFromScaled (486920582082852453/250000000000000000:ℚ) (26518825910818,26556920673731), powerIntervalFromScaled (500407155472872323/250000000000000000:ℚ) (27600242750860,27641517114160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41677141981336,41954753680760)⟩,⟨powerIntervalFromScaled (485375845884927453/250000000000000000:ℚ) (26395837388068,26433574612192), powerIntervalFromScaled (499102397864447323/250000000000000000:ℚ) (27495024704346,27535986916702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (44180725867885,44487082967399), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44363266186865,44671745737708)⟩,⟨powerIntervalFromScaled (552378867175302453/250000000000000000:ℚ) (31892886485526,31947377054756), powerIntervalFromScaled (567027199288147323/250000000000000000:ℚ) (33137755416538,33196243759323)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9582899053986,9584789419852), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (41728746774522,42006943985097), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41895454559929,42175545296710)⟩,⟨powerIntervalFromScaled (488759480521489691/250000000000000000:ℚ) (26665470646811,26703992819453), powerIntervalFromScaled (1004605293126026383/500000000000000000:ℚ) (27753325004300,27795054574411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41677141981336,41954753680760), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314)⟩,⟨powerIntervalFromScaled (487469360691839691/250000000000000000:ℚ) (26562561998412,26600784109251), powerIntervalFromScaled (1002513044606226383/500000000000000000:ℚ) (27668805554812,27710283642539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44363266186865,44671745737708), powerIntervalFromScaled (137287683297/68526592000:ℚ) (44546209140153,44856819369688)⟩,⟨powerIntervalFromScaled (554622465830064691/250000000000000000:ℚ) (32082575907886,32137671080566), powerIntervalFromScaled (1138668996774926383/500000000000000000:ℚ) (33335208994349,33394337853180)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41895454559929,42175545296710), powerIntervalFromScaled (802036677281/411159552000:ℚ) (42062517919303,42344509351453)⟩,⟨powerIntervalFromScaled (1962386618975854177/1000000000000000000:ℚ) (26812233179262,26851184296885), powerIntervalFromScaled (2016785846464216579/1000000000000000000:ℚ) (27906539218969,27948725636432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42031418680783,42313056057192)⟩,⟨powerIntervalFromScaled (1958249145983554177/1000000000000000000:ℚ) (26729571385224,26768280759742), powerIntervalFromScaled (2013640517038116579/1000000000000000000:ℚ) (27842890625899,27884887107631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (44546209140153,44856819369688), powerIntervalFromScaled (330120507349/164463820800:ℚ) (44729554843365,45042303989185)⟩,⟨powerIntervalFromScaled (2227462076998254177/1000000000000000000:ℚ) (32272574688780,32328277111054), powerIntervalFromScaled (2286565310237416579/1000000000000000000:ℚ) (33532993057516,33592765235862)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (802036677281/411159552000:ℚ) (42062517919303,42344509351453), powerIntervalFromScaled (401759945483/205579776000:ℚ) (42229936951385,42513836256773)⟩,⟨powerIntervalFromScaled (393945680733646087/200000000000000000:ℚ) (26959111969792,26998493559480), powerIntervalFromScaled (1012177192961012889/500000000000000000:ℚ) (28059883809952,28102528706935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42031418680783,42313056057192), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133)⟩,⟨powerIntervalFromScaled (393323695963246087/200000000000000000:ℚ) (26896864239118,26936063248675), powerIntervalFromScaled (1011126430229012889/500000000000000000:ℚ) (28017278579561,28059795968283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (44729554843365,45042303989185), powerIntervalFromScaled (826876436963/411159552000:ℚ) (44913303411931,45228199721844)⟩,⟨powerIntervalFromScaled (447286419214886087/200000000000000000:ℚ) (32462881509667,32519193821773), powerIntervalFromScaled (1147895366214562889/500000000000000000:ℚ) (33731106257886,33791524553265)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (42229936951385,42513836256773), powerIntervalFromScaled (15784374601/8061952000:ℚ) (42397711754758,42683526119951)⟩,⟨powerIntervalFromScaled (494265815224962437/250000000000000000:ℚ) (27106105485802,27145919066480), powerIntervalFromScaled (507979047023341537/250000000000000000:ℚ) (28213357198088,28256462198395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42387299861696,42672995289664)⟩,⟨powerIntervalFromScaled (493746357739762437/250000000000000000:ℚ) (27064439256268,27104130266623), powerIntervalFromScaled (507715776266166537/250000000000000000:ℚ) (28191968083262,28235008886313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (44913303411931,45228199721844), powerIntervalFromScaled (32488298257/16123904000:ℚ) (45097454961095,45414506693109)⟩,⟨powerIntervalFromScaled (561349976738612437/250000000000000000:ℚ) (32653495057201,32710419893473), powerIntervalFromScaled (576253561352291537/250000000000000000:ℚ) (33929547252453,33990614456440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (15784374601/8061952000:ℚ) (42397711754758,42683526119951), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (992195587737787231/500000000000000000:ℚ) (27253212200405,27293459282848), powerIntervalFromScaled (8157884946080359/4000000000000000:ℚ) (28366957809938,28410524529016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42387299861696,42672995289664), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (991674993084687231/500000000000000000:ℚ) (27232295138329,27272480509644), powerIntervalFromScaled (8157884946080359/4000000000000000:ℚ) (28366957809938,28410524529016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (45097454961095,45414506693109), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45282009605913,45601225028223)⟩,⟨powerIntervalFromScaled (1127182748054637231/500000000000000000:ℚ) (32844414023163,32901954012036), powerIntervalFromScaled (9256943338129159/4000000000000000:ℚ) (34128314703329,34190033601558)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T1Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T1Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T1Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T1Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T1Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T1Pack4Fast.wy smallRowParametersB5T1Pack4Fast.wz smallRowParametersB5T1Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4502090273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4167226273129/8000000000000:ℚ)):ℝ)*|v|^p+(((18957/62500:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5067890273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4056354273129/8000000000000:ℚ)):ℝ)*|v|^p+(((63901/250000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB5T0Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB5T1Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
