-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_9_10_11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:30:33.598151+00:00
-- url     : https://prove2.me/submissions/357f252e-73e6-428d-ab61-831b3bc1b9dc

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

def smallRowParametersB7T9Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)]⟩,(5985687273129/8000000000000:ℚ),(5580119273129/8000000000000:ℚ),(-45707/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (747574441/6424368000:ℚ) (91938284388,93937317679)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (91938284388,93937317679), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (26431839729703703/62500000000000000:ℚ) (2844534085502,2849713610726), powerIntervalFromScaled (34785693443585299/40000000000000000:ℚ) (8154307177392,8156715131609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (23960026313172453/62500000000000000:ℚ) (2464456881966,2469456812845), powerIntervalFromScaled (33926349011977299/40000000000000000:ℚ) (7861714860515,7864452254167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769), powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294)⟩,⟨powerIntervalFromScaled (22557581066122453/62500000000000000:ℚ) (2256602892690,2261469447431), powerIntervalFromScaled (33729089240105299/40000000000000000:ℚ) (7795028750052,7797839045984)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059)⟩,⟨powerIntervalFromScaled (368237801406370029/500000000000000000:ℚ) (6396479627990,6400616909864), powerIntervalFromScaled (26312973698158611/31250000000000000:ℚ) (7778665959111,7781494017371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164)⟩,⟨powerIntervalFromScaled (347986377901120029/500000000000000000:ℚ) (5889170130228,5893683969445), powerIntervalFromScaled (12541722822358993/15625000000000000:ℚ) (7253457754671,7256828917616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082)⟩,⟨powerIntervalFromScaled (333499430755220029/500000000000000000:ℚ) (5534479054987,5539218920239), powerIntervalFromScaled (6096273585574809/7812500000000000:ℚ) (6960353441918,6964004035345)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059), powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192)⟩,⟨powerIntervalFromScaled (776854635078736277/1000000000000000000:ℚ) (6915205475290,6918897542922), powerIntervalFromScaled (830070209555225311/1000000000000000000:ℚ) (7617992745889,7620992560566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2021928448834,2036809179168)⟩,⟨powerIntervalFromScaled (736461221781136277/1000000000000000000:ℚ) (6396297166897,6400434594952), powerIntervalFromScaled (789722362497025311/1000000000000000000:ℚ) (7083169464665,7086705101335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028)⟩,⟨powerIntervalFromScaled (703880488895136277/1000000000000000000:ℚ) (5987174758260,5991620615279), powerIntervalFromScaled (760833102019225311/1000000000000000000:ℚ) (6707860984201,6711738008244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479)⟩,⟨powerIntervalFromScaled (195055605227706503/250000000000000000:ℚ) (6959042652179,6962694455715), powerIntervalFromScaled (416422147588114671/500000000000000000:ℚ) (7655212989664,7658173448863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2021928448834,2036809179168), powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977)⟩,⟨powerIntervalFromScaled (185085141490256503/250000000000000000:ℚ) (6445576280144,6449673954909), powerIntervalFromScaled (396290481175464671/500000000000000000:ℚ) (7120655363320,7124155297178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028), powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321)⟩,⟨powerIntervalFromScaled (175980965706656503/250000000000000000:ℚ) (5987713719448,5992159196161), powerIntervalFromScaled (380038915098464671/500000000000000000:ℚ) (6698135794101,6702021267953)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438)⟩,⟨powerIntervalFromScaled (3044283621458673/3906250000000000:ℚ) (6947503885223,6951166325839), powerIntervalFromScaled (207850220445717929/250000000000000000:ℚ) (7635839395195,7638820372129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921)⟩,⟨powerIntervalFromScaled (23136752923285009/31250000000000000:ℚ) (6446028136309,6450125444037), powerIntervalFromScaled (197906159057317929/250000000000000000:ℚ) (7108107750986,7111619667445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962)⟩,⟨powerIntervalFromScaled (5467908445632971/7812500000000000:ℚ) (5937683056934,5942163536874), powerIntervalFromScaled (188819007679417929/250000000000000000:ℚ) (6636410087477,6640348714973)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798)⟩,⟨powerIntervalFromScaled (387105228084870643/500000000000000000:ℚ) (6880848513670,6884571857196), powerIntervalFromScaled (825755396791979289/1000000000000000000:ℚ) (7560214248240,7563274634789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963)⟩,⟨powerIntervalFromScaled (368294107326620643/500000000000000000:ℚ) (6397908461219,6402044598107), powerIntervalFromScaled (786876948906779289/1000000000000000000:ℚ) (7045918528434,7049489360021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453)⟩,⟨powerIntervalFromScaled (345902113952120643/500000000000000000:ℚ) (5837713222456,5842261813663), powerIntervalFromScaled (746449119346679289/1000000000000000000:ℚ) (6523414297658,6527448072608)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913)⟩,⟨powerIntervalFromScaled (764860477873178597/1000000000000000000:ℚ) (6759794200052,6763625757140), powerIntervalFromScaled (815927213877464339/1000000000000000000:ℚ) (7429127066653,7432322503304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976)⟩,⟨powerIntervalFromScaled (729000139466878597/1000000000000000000:ℚ) (6301855579314,6306067655291), powerIntervalFromScaled (778364874645264339/1000000000000000000:ℚ) (6934852877013,6938526948194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3559503938344,3576410195019)⟩,⟨powerIntervalFromScaled (679681062562578597/1000000000000000000:ℚ) (5688875717498,5693521114538), powerIntervalFromScaled (733622007778064339/1000000000000000000:ℚ) (6360306476061,6364472591053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815)⟩,⟨powerIntervalFromScaled (751306744074124383/1000000000000000000:ℚ) (6585522391385,6589504215718), powerIntervalFromScaled (400970044843985033/500000000000000000:ℚ) (7243820775189,7247201401627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976), powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693)⟩,⟨powerIntervalFromScaled (717638245886324383/1000000000000000000:ℚ) (6158892384027,6163213556111), powerIntervalFromScaled (383059650266485033/500000000000000000:ℚ) (6776052680302,6779869884498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3559503938344,3576410195019), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658)⟩,⟨powerIntervalFromScaled (663547380489824383/1000000000000000000:ℚ) (5492692355864,5497456724562), powerIntervalFromScaled (358411799806735033/500000000000000000:ℚ) (6148681766463,6153010548042)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3726346679999,3743258742041)⟩,⟨powerIntervalFromScaled (174420380089948149/250000000000000000:ℚ) (5910304491544,5914803868756), powerIntervalFromScaled (795537955092592897/1000000000000000000:ℚ) (7159497136161,7162959774893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665)⟩,⟨powerIntervalFromScaled (167427505874348149/250000000000000000:ℚ) (5567372768939,5572093024406), powerIntervalFromScaled (761890872883092897/1000000000000000000:ℚ) (6721488755858,6725353905013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4650125712381,4666487267140)⟩,⟨powerIntervalFromScaled (151339666962473149/250000000000000000:ℚ) (4803500258020,4808599654311), powerIntervalFromScaled (707802630327792897/1000000000000000000:ℚ) (6035972808230,6040383948347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3726346679999,3743258742041), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553)⟩,⟨powerIntervalFromScaled (645865725103358733/1000000000000000000:ℚ) (5280197677039,5285079462457), powerIntervalFromScaled (742936701118215971/1000000000000000000:ℚ) (6478621418605,6482692130590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856)⟩,⟨powerIntervalFromScaled (625378560573058733/1000000000000000000:ℚ) (5037321445564,5042322254525), powerIntervalFromScaled (714958559848715971/1000000000000000000:ℚ) (6125325856749,6129671952146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4650125712381,4666487267140), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5465467342083,5480634599183)⟩,⟨powerIntervalFromScaled (549800026640358733/1000000000000000000:ℚ) (4173336908542,4178617574819), powerIntervalFromScaled (650558797880015971/1000000000000000000:ℚ) (5336339994247,5341191939683)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (338671616031012769/500000000000000000:ℚ) (5660313673615,5664977008246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (328417361984562769/500000000000000000:ℚ) (5411709714513,5416520258870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5465467342083,5480634599183), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (383043137958770289/1000000000000000000:ℚ) (2461477833879,2466476037792), powerIntervalFromScaled (290571632895962769/500000000000000000:ℚ) (4525410295987,4530605434190)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373)⟩,⟨powerIntervalFromScaled (387518324627/10000000000000:ℚ) (86643437502,87240848062), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809)⟩,⟨powerIntervalFromScaled (1030443187191/10000000000000:ℚ) (361573361247,363314550821), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (927505853/856582400:ℚ) (11884149356344,11893606790289)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251656720045235033/500000000000000000:ℚ) (3668064192964,3673391443143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (176871749264979971/500000000000000000:ℚ) (2191345223816,2196164300039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11884149356344,11893606790289), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (293606169823635033/500000000000000000:ℚ) (4594615465972,4599789031123)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569)⟩,⟨powerIntervalFromScaled (147518178328718643/1000000000000000000:ℚ) (610695967895,613171593906), powerIntervalFromScaled (26449617807413299/40000000000000000:ℚ) (5464818309408,5469598767852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17553893919481299/40000000000000000:ℚ) (3002485921366,3007717841764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631)⟩,⟨powerIntervalFromScaled (230823012152118643/1000000000000000000:ℚ) (1174517079125,1178162780195), powerIntervalFromScaled (29227086327661299/40000000000000000:ℚ) (6323044474789,6327239979755)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667)⟩,⟨powerIntervalFromScaled (40333403994599933/100000000000000000:ℚ) (2654260972423,2659360446670), powerIntervalFromScaled (694854625398455381/1000000000000000000:ℚ) (5875353790479,5879877024800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119)⟩,⟨powerIntervalFromScaled (18262542514959933/100000000000000000:ℚ) (834193651738,837197386302), powerIntervalFromScaled (438606877543655381/1000000000000000000:ℚ) (3000082810030,3005314025031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713)⟩,⟨powerIntervalFromScaled (47222157983939933/100000000000000000:ℚ) (3341816644416,3347121209950), powerIntervalFromScaled (755462020003055381/1000000000000000000:ℚ) (6638797566734,6642734153691)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667), powerIntervalFromScaled (25230546241/17131648000:ℚ) (23165234348227,23255087244015)⟩,⟨powerIntervalFromScaled (270348044974944659/500000000000000000:ℚ) (4072772961838,4078070319286), powerIntervalFromScaled (174893066398203077/250000000000000000:ℚ) (5933717442200,5938200670618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763)⟩,⟨powerIntervalFromScaled (143244622900744659/500000000000000000:ℚ) (1610377998001,1614639026191), powerIntervalFromScaled (106393335291903077/250000000000000000:ℚ) (2870746755996,2875935836598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23718376368685,23812964162246)⟩,⟨powerIntervalFromScaled (300400272597894659/500000000000000000:ℚ) (4750755969684,4755875356991), powerIntervalFromScaled (188839989353978077/250000000000000000:ℚ) (6637487391541,6641425098437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (23165234348227,23255087244015), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974)⟩,⟨powerIntervalFromScaled (36548983613128703/62500000000000000:ℚ) (4566882553781,4572064946346), powerIntervalFromScaled (5994913594287659/8000000000000000:ℚ) (6560663338157,6564666058064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895)⟩,⟨powerIntervalFromScaled (19563687970153703/62500000000000000:ℚ) (1832798902609,1837304452868), powerIntervalFromScaled (3656493021424459/8000000000000000:ℚ) (3186259209741,3191536988214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23718376368685,23812964162246), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835)⟩,⟨powerIntervalFromScaled (40006121240991203/62500000000000000:ℚ) (5211455931863,5216373077251), powerIntervalFromScaled (6400481284576459/8000000000000000:ℚ) (7219027606785,7222432494822)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25180573788751,25287963198791)⟩,⟨powerIntervalFromScaled (628467255951292673/1000000000000000000:ℚ) (5073706647721,5078690684978), powerIntervalFromScaled (798791868361958421/1000000000000000000:ℚ) (7202316077105,7205737248950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621)⟩,⟨powerIntervalFromScaled (338602456945792673/1000000000000000000:ℚ) (2055689107162,2060400379398), powerIntervalFromScaled (487630808444958421/1000000000000000000:ℚ) (3502307974626,3507629194740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447)⟩,⟨powerIntervalFromScaled (678723540391192673/1000000000000000000:ℚ) (5677171871161,5681824643611), powerIntervalFromScaled (844122611927558421/1000000000000000000:ℚ) (7807123215785,7809920350873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25180573788751,25287963198791), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627)⟩,⟨powerIntervalFromScaled (134347112381655993/200000000000000000:ℚ) (5591988112357,5596693509288), powerIntervalFromScaled (847842652588372461/1000000000000000000:ℚ) (7857435396402,7860177493055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052)⟩,⟨powerIntervalFromScaled (72645262751095993/200000000000000000:ℚ) (2277686946510,2282568253079), powerIntervalFromScaled (517265936030872461/1000000000000000000:ℚ) (3817550506589,3822873882946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596)⟩,⟨powerIntervalFromScaled (143332981740435993/200000000000000000:ℚ) (6146693387548,6151023648123), powerIntervalFromScaled (887533261885272461/1000000000000000000:ℚ) (8400528140531,8402647083934)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383)⟩,⟨powerIntervalFromScaled (714578061207588219/1000000000000000000:ℚ) (6120564313848,6124913923208), powerIntervalFromScaled (179300900125001847/200000000000000000:ℚ) (8524859987446,8526829008856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432)⟩,⟨powerIntervalFromScaled (386877826278988219/1000000000000000000:ℚ) (2497558677821,2502577448517), powerIntervalFromScaled (109190534705981847/200000000000000000:ℚ) (4130743875408,4136032044058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667)⟩,⟨powerIntervalFromScaled (753910122939588219/1000000000000000000:ℚ) (6618884711214,6622838279317), powerIntervalFromScaled (186055731710681847/200000000000000000:ℚ) (8998062996060,8999437768039)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27827679492707,27959234316209)⟩,⟨powerIntervalFromScaled (31573946419281123/40000000000000000:ℚ) (7078273584211,7081813862737), powerIntervalFromScaled (889595095370480667/1000000000000000000:ℚ) (8429051940287,8431136722759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033)⟩,⟨powerIntervalFromScaled (17676351321013123/40000000000000000:ℚ) (3033132974963,3038373647956), powerIntervalFromScaled (528845214552880667/1000000000000000000:ℚ) (3943031332042,3948344902586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690)⟩,⟨powerIntervalFromScaled (32912471577529123/40000000000000000:ℚ) (7520876907472,7523978168243), powerIntervalFromScaled (920306978618580667/1000000000000000000:ℚ) (8857513985229,8859069101549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27827679492707,27959234316209), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297)⟩,⟨powerIntervalFromScaled (811068703198933433/1000000000000000000:ℚ) (7364592537477,7367853234998), powerIntervalFromScaled (456494070867114189/500000000000000000:ℚ) (8754801543187,8756486418610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033), powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009)⟩,⟨powerIntervalFromScaled (453552606974933433/1000000000000000000:ℚ) (3150587674601,3155857780074), powerIntervalFromScaled (270949752352714189/500000000000000000:ℚ) (4086021696584,4091317058648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788)⟩,⟨powerIntervalFromScaled (841495098661033433/1000000000000000000:ℚ) (7771648561124,7774484221755), powerIntervalFromScaled (470284079141664189/500000000000000000:ℚ) (9143821191700,9145005584463)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28926552901299,29068490122615)⟩,⟨powerIntervalFromScaled (416339100011109271/500000000000000000:ℚ) (7652982860611,7655945685256), powerIntervalFromScaled (29258625980129109/31250000000000000:ℚ) (9082930307882,9084194643554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619)⟩,⟨powerIntervalFromScaled (232473971876059271/500000000000000000:ℚ) (3266889446905,3272182449081), powerIntervalFromScaled (17334614405141609/31250000000000000:ℚ) (4227867636862,4233137780873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167)⟩,⟨powerIntervalFromScaled (429999737079609271/500000000000000000:ℚ) (8022560812554,8025119015784), powerIntervalFromScaled (30020450678729109/31250000000000000:ℚ) (9430476371672,9431276609385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28926552901299,29068490122615), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487)⟩,⟨powerIntervalFromScaled (106771995648939859/125000000000000000:ℚ) (7943325251087,7945972315105), powerIntervalFromScaled (479728729996833289/500000000000000000:ℚ) (9413316204747,9414139797498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713)⟩,⟨powerIntervalFromScaled (59511669146702359/125000000000000000:ℚ) (3381918523776,3387228275752), powerIntervalFromScaled (283634053358133289/500000000000000000:ℚ) (4368444124036,4373682480811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316)⟩,⟨powerIntervalFromScaled (109790446845964859/125000000000000000:ℚ) (8273492731952,8275762109942), powerIntervalFromScaled (490282149388283289/500000000000000000:ℚ) (9717353501271,9717756678496)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30048406261026,30201143335697)⟩,⟨powerIntervalFromScaled (875560836273339121/1000000000000000000:ℚ) (8235503666944,8237817485715), powerIntervalFromScaled (30704098411037339/31250000000000000:ℚ) (9745840282316,9746203357619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404)⟩,⟨powerIntervalFromScaled (486987420561339121/1000000000000000000:ℚ) (3495559532615,3500880270278), powerIntervalFromScaled (9055926459748357/15625000000000000:ℚ) (4507630210752,4512830645203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803)⟩,⟨powerIntervalFromScaled (896466084144239121/1000000000000000000:ℚ) (8524326348401,8526296018912), powerIntervalFromScaled (31259260833243589/31250000000000000:ℚ) (10004323148809,10004329415056)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30048406261026,30201143335697), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560)⟩,⟨powerIntervalFromScaled (179366334666450717/200000000000000000:ℚ) (8529405134007,8531368624893), powerIntervalFromScaled (31421745163888637/31250000000000000:ℚ) (10080269705647,10080386494733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741)⟩,⟨powerIntervalFromScaled (99525751174890717/200000000000000000:ℚ) (3607701268697,3613027604288), powerIntervalFromScaled (9244370307227131/15625000000000000:ℚ) (4645308836232,4650465640805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047)⟩,⟨powerIntervalFromScaled (182885141982310717/200000000000000000:ℚ) (8774946513840,8776606076287), powerIntervalFromScaled (3983785738254439/3906250000000000:ℚ) (10290856106431,10291283680379)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31193308176776,31357267921970)⟩,⟨powerIntervalFromScaled (458993679071943219/500000000000000000:ℚ) (8824919570585,8826516051622), powerIntervalFromScaled (1028350318663164937/1000000000000000000:ℚ) (10416225970141,10416841544129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741), powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356)⟩,⟨powerIntervalFromScaled (254007996441793219/500000000000000000:ℚ) (3718236491182,3723563406576), powerIntervalFromScaled (603447830201764937/1000000000000000000:ℚ) (4781366650309,4786474538175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047), powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067)⟩,⟨powerIntervalFromScaled (466100591420743219/500000000000000000:ℚ) (9025240778034,9026580309442), powerIntervalFromScaled (1039221314872864937/1000000000000000000:ℚ) (10577238250624,10578098481575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31193308176776,31357267921970), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423)⟩,⟨powerIntervalFromScaled (939026793446929311/1000000000000000000:ℚ) (9121939627632,9123152816094), powerIntervalFromScaled (1051093362965750761/1000000000000000000:ℚ) (10753961882052,10755094736332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100)⟩,⟨powerIntervalFromScaled (518147788385029311/1000000000000000000:ℚ) (3827061739843,3832384579547), powerIntervalFromScaled (615002215133450761/1000000000000000000:ℚ) (4915693854180,4920747952209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227)⟩,⟨powerIntervalFromScaled (949791256079229311/1000000000000000000:ℚ) (9275099273446,9276109324305), powerIntervalFromScaled (1058411478046150761/1000000000000000000:ℚ) (10863354786747,10864658512983)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016)⟩,⟨powerIntervalFromScaled (59996806389491511/62500000000000000:ℚ) (9420360542648,9421174553500), powerIntervalFromScaled (1073723794077057823/1000000000000000000:ℚ) (11093369642190,11095037848429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659)⟩,⟨powerIntervalFromScaled (33001426340847761/62500000000000000:ℚ) (3934077169972,3939391633900), powerIntervalFromScaled (626301409041357823/1000000000000000000:ℚ) (5048184055958,5053179897494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947)⟩,⟨powerIntervalFromScaled (60449669025354011/62500000000000000:ℚ) (9524414609030,9525086199068), powerIntervalFromScaled (1077418296070157823/1000000000000000000:ℚ) (11149093327150,11150850879928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (490376313531987231/500000000000000000:ℚ) (9720080005831,9720479350069), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (268819896364687231/500000000000000000:ℚ) (4039186403329,4044488539352), powerIntervalFromScaled (127468798042448001/200000000000000000:ℚ) (5178734139427,5183667656879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (492205161766887231/500000000000000000:ℚ) (9773081772048,9773406385921), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T9Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T9Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831), powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571)⟩,⟨powerIntervalFromScaled (23318269264391203/62500000000000000:ℚ) (2368626676355,2373568404604), powerIntervalFromScaled (641342025051355381/1000000000000000000:ℚ) (5226259168097,5231168809077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026), powerIntervalFromScaled (649651937/2141456000:ℚ) (742502720449,751412358050)⟩,⟨powerIntervalFromScaled (28031191698897453/62500000000000000:ℚ) (3099438283286,3104696364685), powerIntervalFromScaled (692242700302755381/1000000000000000000:ℚ) (5843119081846,5847664052881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (356089335258,361578993769), powerIntervalFromScaled (2782517559/8565824000:ℚ) (861862354868,871608032614)⟩,⟨powerIntervalFromScaled (27279968732872453/62500000000000000:ℚ) (2978849587830,2984074448809), powerIntervalFromScaled (687311206005955381/1000000000000000000:ℚ) (5782410507201,5786995716272)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (480070865045818643/1000000000000000000:ℚ) (3423272378477,3428586758143), powerIntervalFromScaled (29183843575889299/40000000000000000:ℚ) (6309382752721,6313588953768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (742502720449,751412358050), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (580733346755918643/1000000000000000000:ℚ) (4520747979329,4525944516112), powerIntervalFromScaled (32183435699341299/40000000000000000:ℚ) (7278759946445,7282106174662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (861862354868,871608032614), powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294)⟩,⟨powerIntervalFromScaled (558294222803118643/1000000000000000000:ℚ) (4267860347998,4273122127454), powerIntervalFromScaled (31705997161665299/40000000000000000:ℚ) (7121560520401,7125059588624)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382)⟩,⟨powerIntervalFromScaled (291154066740220029/500000000000000000:ℚ) (4538667481692,4543858605119), powerIntervalFromScaled (10973732130140243/15625000000000000:ℚ) (5967780229268,5972239724886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164)⟩,⟨powerIntervalFromScaled (347986377901120029/500000000000000000:ℚ) (5889170130228,5893683969445), powerIntervalFromScaled (12541722822358993/15625000000000000:ℚ) (7253457754671,7256828917616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082)⟩,⟨powerIntervalFromScaled (333499430755220029/500000000000000000:ℚ) (5534479054987,5539218920239), powerIntervalFromScaled (6096273585574809/7812500000000000:ℚ) (6960353441918,6964004035345)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162)⟩,⟨powerIntervalFromScaled (616211500181736277/1000000000000000000:ℚ) (4929820303297,4934868433453), powerIntervalFromScaled (676291929600525311/1000000000000000000:ℚ) (5647484356901,5652155680853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2021928448834,2036809179168)⟩,⟨powerIntervalFromScaled (736461221781136277/1000000000000000000:ℚ) (6396297166897,6400434594952), powerIntervalFromScaled (789722362497025311/1000000000000000000:ℚ) (7083169464665,7086705101335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2086012259254,2101063877082), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028)⟩,⟨powerIntervalFromScaled (703880488895136277/1000000000000000000:ℚ) (5987174758260,5991620615279), powerIntervalFromScaled (760833102019225311/1000000000000000000:ℚ) (6707860984201,6711738008244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271)⟩,⟨powerIntervalFromScaled (153363175982906503/250000000000000000:ℚ) (4897611703438,4902673354760), powerIntervalFromScaled (336260745726364671/500000000000000000:ℚ) (5601548336642,5606247920458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2021928448834,2036809179168), powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977)⟩,⟨powerIntervalFromScaled (185085141490256503/250000000000000000:ℚ) (6445576280144,6449673954909), powerIntervalFromScaled (396290481175464671/500000000000000000:ℚ) (7120655363320,7124155297178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2346959770374,2362616508028), powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321)⟩,⟨powerIntervalFromScaled (175980965706656503/250000000000000000:ℚ) (5987713719448,5992159196161), powerIntervalFromScaled (380038915098464671/500000000000000000:ℚ) (6698135794101,6702021267953)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256)⟩,⟨powerIntervalFromScaled (9481235143931567/15625000000000000:ℚ) (4820205778363,4825298667840), powerIntervalFromScaled (166219895071767929/250000000000000000:ℚ) (5508809311641,5513564283737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921)⟩,⟨powerIntervalFromScaled (23136752923285009/31250000000000000:ℚ) (6446028136309,6450125444037), powerIntervalFromScaled (197906159057317929/250000000000000000:ℚ) (7108107750986,7111619667445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2624630587621,2640784794321), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962)⟩,⟨powerIntervalFromScaled (5467908445632971/7812500000000000:ℚ) (5937683056934,5942163536874), powerIntervalFromScaled (188819007679417929/250000000000000000:ℚ) (6636410087477,6640348714973)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256), powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300)⟩,⟨powerIntervalFromScaled (298136392959770643/500000000000000000:ℚ) (4698545277857,4703683619710), powerIntervalFromScaled (653391867025479289/1000000000000000000:ℚ) (5370321988292,5375155456493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963)⟩,⟨powerIntervalFromScaled (368294107326620643/500000000000000000:ℚ) (6397908461219,6402044598107), powerIntervalFromScaled (786876948906779289/1000000000000000000:ℚ) (7045918528434,7049489360021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2919179884926,2935714308962), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453)⟩,⟨powerIntervalFromScaled (345902113952120643/500000000000000000:ℚ) (5837713222456,5842261813663), powerIntervalFromScaled (746449119346679289/1000000000000000000:ℚ) (6523414297658,6527448072608)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322)⟩,⟨powerIntervalFromScaled (581898823432278597/1000000000000000000:ℚ) (4534007790981,4539200331931), powerIntervalFromScaled (638087264938364339/1000000000000000000:ℚ) (5187559150821,5192488282126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976)⟩,⟨powerIntervalFromScaled (729000139466878597/1000000000000000000:ℚ) (6301855579314,6306067655291), powerIntervalFromScaled (778364874645264339/1000000000000000000:ℚ) (6934852877013,6938526948194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3230756594502,3247544699453), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3559503938344,3576410195019)⟩,⟨powerIntervalFromScaled (679681062562578597/1000000000000000000:ℚ) (5688875717498,5693521114538), powerIntervalFromScaled (733622007778064339/1000000000000000000:ℚ) (6360306476061,6364472591053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4537755407076,4554232586322), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (563705114257224383/1000000000000000000:ℚ) (4328419878039,4333667960875), powerIntervalFromScaled (309499226370135033/500000000000000000:ℚ) (4962425165618,4967459298245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976), powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693)⟩,⟨powerIntervalFromScaled (717638245886324383/1000000000000000000:ℚ) (6158892384027,6163213556111), powerIntervalFromScaled (383059650266485033/500000000000000000:ℚ) (6776052680302,6779869884498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3559503938344,3576410195019), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658)⟩,⟨powerIntervalFromScaled (663547380489824383/1000000000000000000:ℚ) (5492692355864,5497456724562), powerIntervalFromScaled (358411799806735033/500000000000000000:ℚ) (6148681766463,6153010548042)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5685515932733,5700261635007)⟩,⟨powerIntervalFromScaled (125495307765798149/250000000000000000:ℚ) (3653889775284,3659216940723), powerIntervalFromScaled (607877737700792897/1000000000000000000:ℚ) (4832728365274,4837816322259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665)⟩,⟨powerIntervalFromScaled (167427505874348149/250000000000000000:ℚ) (5567372768939,5572093024406), powerIntervalFromScaled (761890872883092897/1000000000000000000:ℚ) (6721488755858,6725353905013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3905559892699,3922440049658), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4650125712381,4666487267140)⟩,⟨powerIntervalFromScaled (151339666962473149/250000000000000000:ℚ) (4803500258020,4808599654311), powerIntervalFromScaled (707802630327792897/1000000000000000000:ℚ) (6035972808230,6040383948347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5685515932733,5700261635007), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6528986649036,6541767604579)⟩,⟨powerIntervalFromScaled (443686726100758733/1000000000000000000:ℚ) (3050976404340,3056221966551), powerIntervalFromScaled (547019775844815971/1000000000000000000:ℚ) (4142543667027,4147829820606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856)⟩,⟨powerIntervalFromScaled (625378560573058733/1000000000000000000:ℚ) (5037321445564,5042322254525), powerIntervalFromScaled (714958559848715971/1000000000000000000:ℚ) (6125325856749,6129671952146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4650125712381,4666487267140), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5465467342083,5480634599183)⟩,⟨powerIntervalFromScaled (549800026640358733/1000000000000000000:ℚ) (4173336908542,4178617574819), powerIntervalFromScaled (650558797880015971/1000000000000000000:ℚ) (5336339994247,5341191939683)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6528986649036,6541767604579), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (237395667548312769/500000000000000000:ℚ) (3368416039555,3373724122489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (328417361984562769/500000000000000000:ℚ) (5411709714513,5416520258870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5465467342083,5480634599183), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (383043137958770289/1000000000000000000:ℚ) (2461477833879,2466476037792), powerIntervalFromScaled (290571632895962769/500000000000000000:ℚ) (4525410295987,4530605434190)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809)⟩,⟨powerIntervalFromScaled (1030443187191/10000000000000:ℚ) (361573361247,363314550821), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (927505853/856582400:ℚ) (11884149356344,11893606790289)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (336660527465435033/500000000000000000:ℚ) (5611279691885,5615973334296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (176871749264979971/500000000000000000:ℚ) (2191345223816,2196164300039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11884149356344,11893606790289), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (293606169823635033/500000000000000000:ℚ) (4594615465972,4599789031123)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267)⟩,⟨powerIntervalFromScaled (99854841522380219/250000000000000000:ℚ) (2616711846693,2621793233629), powerIntervalFromScaled (25475816162205299/40000000000000000:ℚ) (5173410303396,5178346456349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (649651937/513949440:ℚ) (16627231323102,16666236574386)⟩,⟨powerIntervalFromScaled (17629412466030219/250000000000000000:ℚ) (207758835824,208926766348), powerIntervalFromScaled (11603192878681299/40000000000000000:ℚ) (1639946731171,1644242706022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994), powerIntervalFromScaled (927505853/685265920:ℚ) (19286917796992,19345386225791)⟩,⟨powerIntervalFromScaled (78484799524580219/250000000000000000:ℚ) (1840675077172,1845188539615), powerIntervalFromScaled (22319791484301299/40000000000000000:ℚ) (4264516885265,4269779384852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267), powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353)⟩,⟨powerIntervalFromScaled (472619098356418643/1000000000000000000:ℚ) (3345926985828,3351232114852), powerIntervalFromScaled (45532780720508373/62500000000000000:ℚ) (6295849920186,6300066674233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16627231323102,16666236574386), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586)⟩,⟨powerIntervalFromScaled (128356361042718643/1000000000000000000:ℚ) (498367642099,500535114531), powerIntervalFromScaled (22874806521964623/62500000000000000:ℚ) (2303111316055,2308010035588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19286917796992,19345386225791), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631)⟩,⟨powerIntervalFromScaled (394325008431718643/1000000000000000000:ℚ) (2568100840693,2573157651497), powerIntervalFromScaled (41114169659745873/62500000000000000:ℚ) (5423653349696,5428457193442)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647)⟩,⟨powerIntervalFromScaled (590370910402408547/1000000000000000000:ℚ) (4630763238505,4635924934492), powerIntervalFromScaled (730325650196455381/1000000000000000000:ℚ) (6318601362441,6322800350712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18868338828291,18923624794384)⟩,⟨powerIntervalFromScaled (230646822675308547/1000000000000000000:ℚ) (1173207645989,1176851182220), powerIntervalFromScaled (359902618970155381/1000000000000000000:ℚ) (2247304744723,2252164703368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21000284374343,21072209936631), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21886512124326,21965656661921)⟩,⟨powerIntervalFromScaled (520242977365108547/1000000000000000000:ℚ) (3849689350802,3855010776466), powerIntervalFromScaled (664105805723855381/1000000000000000000:ℚ) (5499446371986,5504206811231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134)⟩,⟨powerIntervalFromScaled (62651843992789933/100000000000000000:ℚ) (5050739742216,5055734410132), powerIntervalFromScaled (192881451541474547/250000000000000000:ℚ) (6846020972264,6849775766920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18868338828291,18923624794384), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119)⟩,⟨powerIntervalFromScaled (25902702523419933/100000000000000000:ℚ) (1389943630318,1393918286614), powerIntervalFromScaled (98295389991099547/250000000000000000:ℚ) (2557229491257,2562280624468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21886512124326,21965656661921), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713)⟩,⟨powerIntervalFromScaled (56084435483769933/100000000000000000:ℚ) (4296368280967,4301623766644), powerIntervalFromScaled (177509175605949547/250000000000000000:ℚ) (6063824230019,6068215299498)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785)⟩,⟨powerIntervalFromScaled (330885964848344659/500000000000000000:ℚ) (5471236119639,5476012891711), powerIntervalFromScaled (202966049167453077/250000000000000000:ℚ) (7375146738107,7378396818365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763)⟩,⟨powerIntervalFromScaled (143244622900744659/500000000000000000:ℚ) (1610377998001,1614639026191), powerIntervalFromScaled (106393335291903077/250000000000000000:ℚ) (2870746755996,2875935836598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22792521801333,22879218804713), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23718376368685,23812964162246)⟩,⟨powerIntervalFromScaled (300400272597894659/500000000000000000:ℚ) (4750755969684,4755875356991), powerIntervalFromScaled (188839989353978077/250000000000000000:ℚ) (6637487391541,6641425098437)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625)⟩,⟨powerIntervalFromScaled (361546103093691761/500000000000000000:ℚ) (6227388720598,6231658214694), powerIntervalFromScaled (6448183692408459/8000000000000000:ℚ) (7297759385978,7301086807074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20853108496908,20923851833259)⟩,⟨powerIntervalFromScaled (169997332485041761/500000000000000000:ℚ) (2068048067383,2072769685402), powerIntervalFromScaled (3325995143315659/8000000000000000:ℚ) (2774456973361,2779609227245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23718376368685,23812964162246), powerIntervalFromScaled (102953149683/68526592000:ℚ) (24188764898749,24287426452815)⟩,⟨powerIntervalFromScaled (333536798651741761/500000000000000000:ℚ) (5535384977481,5540124306440), powerIntervalFromScaled (6016854838960459/8000000000000000:ℚ) (6595770155895,6599743326825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253)⟩,⟨powerIntervalFromScaled (46286553785034953/62500000000000000:ℚ) (6448683533154,6452778683008), powerIntervalFromScaled (824974757938812161/1000000000000000000:ℚ) (7549775756627,7552847018395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20853108496908,20923851833259), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895)⟩,⟨powerIntervalFromScaled (22098197042384953/62500000000000000:ℚ) (2189785764902,2194603672432), powerIntervalFromScaled (430712263403012161/1000000000000000000:ℚ) (2921527155057,2926733763817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102953149683/68526592000:ℚ) (24188764898749,24287426452815), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835)⟩,⟨powerIntervalFromScaled (42946049553891203/62500000000000000:ℚ) (5780267079504,5784853692463), powerIntervalFromScaled (773710796297012161/1000000000000000000:ℚ) (6874362283267,6878091503556)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865)⟩,⟨powerIntervalFromScaled (151569471570699519/200000000000000000:ℚ) (6669441314895,6673351601081), powerIntervalFromScaled (843700347969358421/1000000000000000000:ℚ) (7801418697495,7804222043449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21677049095386,21754472100802)⟩,⟨powerIntervalFromScaled (73382342791139519/200000000000000000:ℚ) (2311525610326,2316430003017), powerIntervalFromScaled (445442758563058421/1000000000000000000:ℚ) (3068632312880,3073882564248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24664137829153,24766959509835), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25144502765363,25251571526052)⟩,⟨powerIntervalFromScaled (141406559480219519/200000000000000000:ℚ) (6026384935938,6030802942431), powerIntervalFromScaled (795152701088058421/1000000000000000000:ℚ) (7154432831335,7157900350021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965)⟩,⟨powerIntervalFromScaled (774877975115992673/1000000000000000000:ℚ) (6889516781975,6893232257930), powerIntervalFromScaled (215549461359178379/250000000000000000:ℚ) (8052536628068,8055060918619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21677049095386,21754472100802), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621)⟩,⟨powerIntervalFromScaled (380014667014492673/1000000000000000000:ℚ) (2433100070692,2438081561290), powerIntervalFromScaled (114984758825578379/250000000000000000:ℚ) (3215604341629,3220887998652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25144502765363,25251571526052), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447)⟩,⟨powerIntervalFromScaled (726760034012192673/1000000000000000000:ℚ) (6273587190607,6277821213738), powerIntervalFromScaled (204107709696228379/250000000000000000:ℚ) (7435826758871,7439015373872)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025)⟩,⟨powerIntervalFromScaled (158335004893609831/200000000000000000:ℚ) (7108768702768,7112279988836), powerIntervalFromScaled (880465402828172461/1000000000000000000:ℚ) (8302981886852,8305216593646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22518230090831,22602622633330)⟩,⟨powerIntervalFromScaled (78575672898949831/200000000000000000:ℚ) (2554349298090,2559398915911), powerIntervalFromScaled (474199288558672461/1000000000000000000:ℚ) (3362281902295,3367589201131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25629867256690,25741270634447), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26120238797194,26236064909194)⟩,⟨powerIntervalFromScaled (149263391888289831/200000000000000000:ℚ) (6521727137621,6525762311913), powerIntervalFromScaled (837543516145072461/1000000000000000000:ℚ) (7718393414508,7721286470548)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143)⟩,⟨powerIntervalFromScaled (161647370347295993/200000000000000000:ℚ) (7327059705874,7330357983136), powerIntervalFromScaled (898501209802545943/1000000000000000000:ℚ) (8552610553717,8554545753781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22518230090831,22602622633330), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052)⟩,⟨powerIntervalFromScaled (81100238423255993/200000000000000000:ℚ) (2675120501731,2680229690977), powerIntervalFromScaled (488221749793445943/1000000000000000000:ℚ) (3508509925600,3513831572503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26120238797194,26236064909194), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596)⟩,⟨powerIntervalFromScaled (153140412550515993/200000000000000000:ℚ) (6770662428939,6774484397874), powerIntervalFromScaled (858489075647845943/1000000000000000000:ℚ) (8001986275532,8004567661793)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668)⟩,⟨powerIntervalFromScaled (824561835169280573/1000000000000000000:ℚ) (7544256105132,7547333109052), powerIntervalFromScaled (183260698350701847/200000000000000000:ℚ) (8801282287393,8802908657086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23376702982244,23468358880836)⟩,⟨powerIntervalFromScaled (417881567407980573/1000000000000000000:ℚ) (2795267403976,2800428021078), powerIntervalFromScaled (100400937114061847/200000000000000000:ℚ) (3654139176449,3659466344066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26615624826569,26735962366596), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27116032731005,27240970965995)⟩,⟨powerIntervalFromScaled (784913864068580573/1000000000000000000:ℚ) (7020254811285,7023849724558), powerIntervalFromScaled (175853178817241847/200000000000000000:ℚ) (8286462711703,8288716859222)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970)⟩,⟨powerIntervalFromScaled (171247001534005191/200000000000000000:ℚ) (7971312543257,7973928350110), powerIntervalFromScaled (909827950269434173/1000000000000000000:ℚ) (8710568444228,8712308665083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23376702982244,23468358880836), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23594029028265,23687547133602)⟩,⟨powerIntervalFromScaled (89120912391345191/200000000000000000:ℚ) (3070260770461,3075511446905), powerIntervalFromScaled (493517233532634173/1000000000000000000:ℚ) (3564240392453,3569565165965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27116032731005,27240970965995), powerIntervalFromScaled (43592775091/27410636800:ℚ) (27368122180133,27495394415883)⟩,⟨powerIntervalFromScaled (163907507366565191/200000000000000000:ℚ) (7477197070136,7480343368730), powerIntervalFromScaled (874301961760734173/1000000000000000000:ℚ) (8218211800646,8220545764162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826)⟩,⟨powerIntervalFromScaled (864358154548988219/1000000000000000000:ℚ) (8082027780569,8084518549357), powerIntervalFromScaled (918410797668168387/1000000000000000000:ℚ) (8830866751211,8832455697794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23594029028265,23687547133602), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432)⟩,⟨powerIntervalFromScaled (451750543109188219/1000000000000000000:ℚ) (3132317800664,3137583750305), powerIntervalFromScaled (500086685428768387/1000000000000000000:ℚ) (3633762060437,3639088968753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43592775091/27410636800:ℚ) (27368122180133,27495394415883), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667)⟩,⟨powerIntervalFromScaled (829159858295988219/1000000000000000000:ℚ) (7605790929903,7608803589232), powerIntervalFromScaled (884412670452268387/1000000000000000000:ℚ) (8357415344791,8359585655490)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157)⟩,⟨powerIntervalFromScaled (872421376156652663/1000000000000000000:ℚ) (8192401495788,8194765430032), powerIntervalFromScaled (926934111965280667/1000000000000000000:ℚ) (8950844450824,8952280167288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432), powerIntervalFromScaled (51322503023/34263296000:ℚ) (24031936020452,24129234604995)⟩,⟨powerIntervalFromScaled (457835220780152663/1000000000000000000:ℚ) (3194140326158,3199419721683), powerIntervalFromScaled (506595124249080667/1000000000000000000:ℚ) (3703054351973,3708381472652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27621469844030,27751098610667), powerIntervalFromScaled (219818887161/137053184000:ℚ) (27876076631292,28008084529638)⟩,⟨powerIntervalFromScaled (838738227193052663/1000000000000000000:ℚ) (7734482250330,7737358022552), powerIntervalFromScaled (894480116713380667/1000000000000000000:ℚ) (8496753855947,8498756998970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325)⟩,⟨powerIntervalFromScaled (35216979197209123/40000000000000000:ℚ) (8302418141397,8304653512424), powerIntervalFromScaled (935397684997194017/1000000000000000000:ℚ) (9070485347695,9071765949729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (24031936020452,24129234604995), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033)⟩,⟨powerIntervalFromScaled (18554336283217123/40000000000000000:ℚ) (3255712148879,3261003214273), powerIntervalFromScaled (513042346767994017/1000000000000000000:ℚ) (3772100592448,3777426058324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (27876076631292,28008084529638), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690)⟩,⟨powerIntervalFromScaled (33930898726577123/40000000000000000:ℚ) (7863255061031,7865990761225), powerIntervalFromScaled (904504110833694017/1000000000000000000:ℚ) (8636210882138,8638043408421)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154)⟩,⟨powerIntervalFromScaled (44418363754357717/50000000000000000:ℚ) (8412062365402,8414167511913), powerIntervalFromScaled (471900655259964189/500000000000000000:ℚ) (9189773440005,9190897114421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24474188087769,24575342307385)⟩,⟨powerIntervalFromScaled (23490995793287717/50000000000000000:ℚ) (3317017376457,3322318386671), powerIntervalFromScaled (259714075821514189/500000000000000000:ℚ) (3840884400379,3846206399216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28131943447328,28266353148690), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28389071194378,28525905440347)⟩,⟨powerIntervalFromScaled (42888120377592717/50000000000000000:ℚ) (7992093596310,7994686102259), powerIntervalFromScaled (457242232469614189/500000000000000000:ℚ) (8775770172072,8777428698135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945)⟩,⟨powerIntervalFromScaled (896249572591933433/1000000000000000000:ℚ) (8521319007667,8523292335306), powerIntervalFromScaled (952144784174176241/1000000000000000000:ℚ) (9308692915956,9309657920273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24474188087769,24575342307385), powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009)⟩,⟨powerIntervalFromScaled (475719562705133433/1000000000000000000:ℚ) (3378040413181,3383349693784), powerIntervalFromScaled (525752339380576241/1000000000000000000:ℚ) (3909389679155,3914706453296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28389071194378,28525905440347), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788)⟩,⟨powerIntervalFromScaled (867207873366033433/1000000000000000000:ℚ) (8120982289963,8123428541930), powerIntervalFromScaled (924420992958476241/1000000000000000000:ℚ) (8915415670182,8916896877923)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498)⟩,⟨powerIntervalFromScaled (226017796281491179/250000000000000000:ℚ) (8630173096432,8632013077346), powerIntervalFromScaled (7503342995722121/7812500000000000:ℚ) (9427228150397,9428032812414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24920791442003,25025876932000)⟩,⟨powerIntervalFromScaled (120389291212541179/250000000000000000:ℚ) (3438765951473,3444081878295), powerIntervalFromScaled (8312729879728617/15625000000000000:ℚ) (3977600609234,3982910455236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28647460771543,28786742373788), powerIntervalFromScaled (223528910573/137053184000:ℚ) (28907113074807,29048864914873)⟩,⟨powerIntervalFromScaled (219152173814316179/250000000000000000:ℚ) (8249905770345,8252202770838), powerIntervalFromScaled (29197297205935359/31250000000000000:ℚ) (9055131511906,9056432148384)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123)⟩,⟨powerIntervalFromScaled (455915963528459271/500000000000000000:ℚ) (8738609844943,8740315017340), powerIntervalFromScaled (48432523383267827/50000000000000000:ℚ) (9545363701544,9546006418916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24920791442003,25025876932000), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619)⟩,⟨powerIntervalFromScaled (243666270602609271/500000000000000000:ℚ) (3499178963835,3504499962595), powerIntervalFromScaled (26910753725747827/50000000000000000:ℚ) (4045501640758,4050802909016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (28907113074807,29048864914873), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167)⟩,⟨powerIntervalFromScaled (442982352242809271/500000000000000000:ℚ) (8378848855626,8380993669169), powerIntervalFromScaled (47208091763487827/50000000000000000:ℚ) (9194902019149,9196018896362)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665)⟩,⟨powerIntervalFromScaled (459765807205200697/500000000000000000:ℚ) (8846614648235,8848183615940), powerIntervalFromScaled (488406138955733289/500000000000000000:ℚ) (9663084307874,9663563547682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25371752251938,25480845124308)⟩,⟨powerIntervalFromScaled (246522756149450697/500000000000000000:ℚ) (3559264695248,3564589241173), powerIntervalFromScaled (272176615937883289/500000000000000000:ℚ) (4113077486564,4118368580926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29168028997061,29312274026167), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29430209428125,29576970666964)⟩,⟨powerIntervalFromScaled (447637866946500697/500000000000000000:ℚ) (8507796549270,8509786302163), powerIntervalFromScaled (476982893070683289/500000000000000000:ℚ) (9334711695945,9335641690611)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516)⟩,⟨powerIntervalFromScaled (115896258104977359/125000000000000000:ℚ) (8954173080009,8955604512017), powerIntervalFromScaled (984913137045175457/1000000000000000000:ℚ) (9780374885094,9780689183411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25371752251938,25480845124308), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713)⟩,⟨powerIntervalFromScaled (62336987531927359/125000000000000000:ℚ) (3619008655969,3624335273399), powerIntervalFromScaled (550428991964875457/1000000000000000000:ℚ) (4180313115548,4185592492917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29430209428125,29576970666964), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316)⟩,⟨powerIntervalFromScaled (113067702234264859/125000000000000000:ℚ) (8636734035678,8638565915755), powerIntervalFromScaled (963725184025175457/1000000000000000000:ℚ) (9474545224300,9475285277631)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632)⟩,⟨powerIntervalFromScaled (934747097600132367/1000000000000000000:ℚ) (9061270889664,9062563519688), powerIntervalFromScaled (15514888275729607/15625000000000000:ℚ) (9897220523245,9897368484700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25827076644015,25940253484705)⟩,⟨powerIntervalFromScaled (504283528767332367/1000000000000000000:ℚ) (3678396614722,3683723876709), powerIntervalFromScaled (17388817626687339/31250000000000000:ℚ) (4247193746379,4252459916315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29693655254772,29842955793316), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29958367360754,30110230358051)⟩,⟨powerIntervalFromScaled (913762192350232367/1000000000000000000:ℚ) (8765646676038,8767317932425), powerIntervalFromScaled (30419995355893589/31250000000000000:ℚ) (9614387460193,9614934577658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556)⟩,⟨powerIntervalFromScaled (942262533519139121/1000000000000000000:ℚ) (9167893999406,9169046625423), powerIntervalFromScaled (100093122199366107/100000000000000000:ℚ) (10013586781255,10013606483923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25827076644015,25940253484705), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404)⟩,⟨powerIntervalFromScaled (509808223068539121/1000000000000000000:ℚ) (3737414592241,3742741120138), powerIntervalFromScaled (56239255907846107/100000000000000000:ℚ) (4313704841542,4318956365843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29958367360754,30110230358051), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803)⟩,⟨powerIntervalFromScaled (922937294742439121/1000000000000000000:ℚ) (8894520004336,8896027947200), powerIntervalFromScaled (98310961231836107/100000000000000000:ℚ) (9754223429758,9754574680856)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30651168586267,30809789293425)⟩,⟨powerIntervalFromScaled (949716194972431053/1000000000000000000:ℚ) (9274028501502,9275039985298), powerIntervalFromScaled (15763250969233381/15625000000000000:ℚ) (10129329571197,10129518197563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26286770702966,26404108569192)⟩,⟨powerIntervalFromScaled (515269809908531053/1000000000000000000:ℚ) (3796048855158,3801373318196), powerIntervalFromScaled (17758749675238637/31250000000000000:ℚ) (4379832101653,4385067593941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30224346626819,30378795310803), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30491593930738,30648651598032)⟩,⟨powerIntervalFromScaled (932066763945631053/1000000000000000000:ℚ) (9023339723526,9024681723822), powerIntervalFromScaled (31022946640363637/31250000000000000:ℚ) (9894038325596,9894190843614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30651168586267,30809789293425), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995)⟩,⟨powerIntervalFromScaled (191421581171270717/200000000000000000:ℚ) (9379660655601,9380529922307), powerIntervalFromScaled (1588598717725199/1562500000000000:ℚ) (10244582518465,10244941260884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26286770702966,26404108569192), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741)⟩,⟨powerIntervalFromScaled (104133623505250717/200000000000000000:ℚ) (3854285910190,3859607025053), powerIntervalFromScaled (1794075843183523/3125000000000000:ℚ) (4445561460093,4450779585380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30491593930738,30648651598032), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047)⟩,⟨powerIntervalFromScaled (188230088060690717/200000000000000000:ℚ) (9152091701855,9153265191076), powerIntervalFromScaled (195764398271353/195312500000000:ℚ) (10033768485020,10033817503252)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31155146108491,31318728586654)⟩,⟨powerIntervalFromScaled (964437491563504927/1000000000000000000:ℚ) (9484776886180,9485502923814), powerIntervalFromScaled (1024496385131564937/1000000000000000000:ℚ) (10359331450322,10359861434373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26750840472430,26872416890028)⟩,⟨powerIntervalFromScaled (526002975625804927/1000000000000000000:ℚ) (3912112498641,3917429029027), powerIntervalFromScaled (579865215468964937/1000000000000000000:ℚ) (4510879077871,4516078552128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30760110147324,30919800163047), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31029896148456,31192241946032)⟩,⟨powerIntervalFromScaled (950188165583704927/1000000000000000000:ℚ) (9280761969338,9281764439253), powerIntervalFromScaled (1011847721069364937/1000000000000000000:ℚ) (10173293183477,10173546477812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31155146108491,31318728586654), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437)⟩,⟨powerIntervalFromScaled (485852389479093219/500000000000000000:ℚ) (9589363780072,9589945639074), powerIntervalFromScaled (1032227492177837711/1000000000000000000:ℚ) (10473562354946,10474264639880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26750840472430,26872416890028), powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356)⟩,⟨powerIntervalFromScaled (265637107676043219/500000000000000000:ℚ) (3969515591165,3974826347343), powerIntervalFromScaled (585562643869737711/1000000000000000000:ℚ) (4575771338761,4580950928474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31029896148456,31192241946032), powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067)⟩,⟨powerIntervalFromScaled (479589891477343219/500000000000000000:ℚ) (9409336714375,9410165716771), powerIntervalFromScaled (1021336128540837711/1000000000000000000:ℚ) (10312750673415,10313210920653)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31663557977098,31832184326045)⟩,⟨powerIntervalFromScaled (489454798175720109/500000000000000000:ℚ) (9693408084076,9693844876838), powerIntervalFromScaled (1039896314827950761/1000000000000000000:ℚ) (10587261379107,10588136958306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27219291955567,27345184916376)⟩,⟨powerIntervalFromScaled (268240834633420109/500000000000000000:ℚ) (4026482382790,4031786221150), powerIntervalFromScaled (591196373861050761/1000000000000000000:ℚ) (4640224844661,4645383366385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31300952803099,31465977884067), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31573280977329,31741008911152)⟩,⟨powerIntervalFromScaled (484062568480520109/500000000000000000:ℚ) (9537802280479,9538455426897), powerIntervalFromScaled (1030778773338650761/1000000000000000000:ℚ) (10452126842162,10452796656294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31663557977098,31832184326045), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856)⟩,⟨powerIntervalFromScaled (986051773479129311/1000000000000000000:ℚ) (9796896702682,9797187603080), powerIntervalFromScaled (523751334480962467/500000000000000000:ℚ) (10700414825930,10701464627360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27219291955567,27345184916376), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100)⟩,⟨powerIntervalFromScaled (541625171326029311/1000000000000000000:ℚ) (4083000288201,4088296110796), powerIntervalFromScaled (298383112893162467/500000000000000000:ℚ) (4704226411176,4709362731078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31573280977329,31741008911152), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227)⟩,⟨powerIntervalFromScaled (977024073502229311/1000000000000000000:ℚ) (9666145163163,9666620124635), powerIntervalFromScaled (520087744349512467/500000000000000000:ℚ) (10591407726924,10592289659383)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32176409818920,32350162579948)⟩,⟨powerIntervalFromScaled (993131141477777449/1000000000000000000:ℚ) (9899816695839,9899960938760), powerIntervalFromScaled (1055046371970257823/1000000000000000000:ℚ) (10813009152731,10814234039407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27692131115646,27822419074927)⟩,⟨powerIntervalFromScaled (546704556856677449/1000000000000000000:ℚ) (4139056937230,4144343691312), powerIntervalFromScaled (602272021468157823/1000000000000000000:ℚ) (4767763063409,4772876096807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31846881534348,32017335958227), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32121755334510,32294959953195)⟩,⟨powerIntervalFromScaled (985876439808777449/1000000000000000000:ℚ) (9794352006907,9794646513686), powerIntervalFromScaled (1049526109294957823/1000000000000000000:ℚ) (10730579511864,10731676051781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32176409818920,32350162579948), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106)⟩,⟨powerIntervalFromScaled (62509220803929011/62500000000000000:ℚ) (10002152157699,10002155276836), powerIntervalFromScaled (531263621364850909/500000000000000000:ℚ) (10925030968937,10926431739381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27692131115646,27822419074927), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659)⟩,⟨powerIntervalFromScaled (34482478908466511/62500000000000000:ℚ) (4194640170587,4199916848138), powerIntervalFromScaled (303856792092500909/500000000000000000:ℚ) (4830822031953,4835910742850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32121755334510,32294959953195), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947)⟩,⟨powerIntervalFromScaled (62167630276366511/62500000000000000:ℚ) (9922409602277,9922521443564), powerIntervalFromScaled (529415235606900909/500000000000000000:ℚ) (10869628525318,10870942099778)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (494035123934687231/500000000000000000:ℚ) (9826206735206,9826456028208), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (268819896364687231/500000000000000000:ℚ) (4039186403329,4044488539352), powerIntervalFromScaled (127468798042448001/200000000000000000:ℚ) (5178734139427,5183667656879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32397903235340,32573881820947), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (492205161766887231/500000000000000000:ℚ) (9773081772048,9773406385921), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T9Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T9Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T9Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T9Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T9Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T9Pack4Fast.wy smallRowParametersB7T9Pack4Fast.wz smallRowParametersB7T9Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T10Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(5861768273129/8000000000000:ℚ),(4563888273129/8000000000000:ℚ),(100433/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (559686231/4282912000:ℚ) (118393518739,120827523327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (747574441/6424368000:ℚ) (91938284388,93937317679)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (118393518739,120827523327), powerIntervalFromScaled (6508454567/25697472000:ℚ) (500980356825,507907730526)⟩,⟨powerIntervalFromScaled (29553095620922453/62500000000000000:ℚ) (3348310377939,3353615830357), powerIntervalFromScaled (711080787657855381/1000000000000000000:ℚ) (6076854348675,6081235964663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (91938284388,93937317679), powerIntervalFromScaled (2978362567/12848736000:ℚ) (413005092499,419087044194)⟩,⟨powerIntervalFromScaled (30108224910497453/62500000000000000:ℚ) (3440585740233,3445901842136), powerIntervalFromScaled (713726311092955381/1000000000000000000:ℚ) (6109909786283,6114267239149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785), powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124)⟩,⟨powerIntervalFromScaled (26468328860934953/62500000000000000:ℚ) (2850272407165,2855454053979), powerIntervalFromScaled (681979575288555381/1000000000000000000:ℚ) (5717001575833,5721629106557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (500980356825,507907730526), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1184597014881,1196245480246)⟩,⟨powerIntervalFromScaled (601388680707918643/1000000000000000000:ℚ) (4757551248273,4762668107388), powerIntervalFromScaled (33149525153837299/40000000000000000:ℚ) (7600140406629,7603159004589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (413005092499,419087044194), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (620282361420418643/1000000000000000000:ℚ) (4977468548231,4982496118026), powerIntervalFromScaled (33501426211141299/40000000000000000:ℚ) (7718287589443,7721180759009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (534050438314318643/1000000000000000000:ℚ) (3999854136511,4005161354660), powerIntervalFromScaled (31189819747693299/40000000000000000:ℚ) (6952829363538,6956486898272)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1184597014881,1196245480246), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1405348560675,1418055735204)⟩,⟨powerIntervalFromScaled (367649837849120029/500000000000000000:ℚ) (6381565332747,6385714538530), powerIntervalFromScaled (793037252108637229/1000000000000000000:ℚ) (7126644637270,7130138840274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1186193122644,1197849884426)⟩,⟨powerIntervalFromScaled (378660130388020029/500000000000000000:ℚ) (6662666019450,6666582138266), powerIntervalFromScaled (811825945127837229/1000000000000000000:ℚ) (7374639127094,7377889718496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833)⟩,⟨powerIntervalFromScaled (331927639717670029/500000000000000000:ℚ) (5496415994201,5501178197989), powerIntervalFromScaled (725973331651937229/1000000000000000000:ℚ) (6263669135267,6267910815024)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1405348560675,1418055735204), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1646647415108,1660329146624)⟩,⟨powerIntervalFromScaled (743819753742751899/1000000000000000000:ℚ) (6489873576097,6493935051337), powerIntervalFromScaled (25035978460702361/31250000000000000:ℚ) (7233414815104,7236805639360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1186193122644,1197849884426), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059)⟩,⟨powerIntervalFromScaled (769223021999251899/1000000000000000000:ℚ) (6816191773085,6819973301504), powerIntervalFromScaled (6430209801137309/7812500000000000:ℚ) (7524282946127,7527380679527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833), powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907)⟩,⟨powerIntervalFromScaled (668442168714451899/1000000000000000000:ℚ) (5551982613887,5556712079376), powerIntervalFromScaled (22810918390408611/31250000000000000:ℚ) (6313846451513,6318049162526)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1646647415108,1660329146624), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1908764372973,1923320327159)⟩,⟨powerIntervalFromScaled (747810106982036277/1000000000000000000:ℚ) (6540796740624,6544816061753), powerIntervalFromScaled (804769586433825311/1000000000000000000:ℚ) (7281187686647,7284531515689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059), powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192)⟩,⟨powerIntervalFromScaled (776854635078736277/1000000000000000000:ℚ) (6915205475290,6918897542922), powerIntervalFromScaled (830070209555225311/1000000000000000000:ℚ) (7617992745889,7620992560566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079)⟩,⟨powerIntervalFromScaled (668679459290036277/1000000000000000000:ℚ) (5554861999269,5559589746317), powerIntervalFromScaled (729599796393125311/1000000000000000000:ℚ) (6309429582976,6313635747431)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1908764372973,1923320327159), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2047710066131,2062660653176)⟩,⟨powerIntervalFromScaled (190434069235281503/250000000000000000:ℚ) (6719496477499,6723363365168), powerIntervalFromScaled (791526613325329533/1000000000000000000:ℚ) (7106822022096,7110335164581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1739020763856,1753031048184)⟩,⟨powerIntervalFromScaled (198174809360081503/250000000000000000:ℚ) (7122207693410,7125706142615), powerIntervalFromScaled (820473538564529533/1000000000000000000:ℚ) (7489675513367,7492808983111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2855571934690,2872036305714)⟩,⟨powerIntervalFromScaled (170199677921831503/250000000000000000:ℚ) (5702546417601,5707183155693), powerIntervalFromScaled (712566670418929533/1000000000000000000:ℚ) (6095413278478,6099781360033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2047710066131,2062660653176), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2191955061472,2207269459189)⟩,⟨powerIntervalFromScaled (760303957797055743/1000000000000000000:ℚ) (6701047039081,6704929985614), powerIntervalFromScaled (395001400310614671/500000000000000000:ℚ) (7086844193605,7090376342996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1739020763856,1753031048184), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479)⟩,⟨powerIntervalFromScaled (793250982368055743/1000000000000000000:ℚ) (7129450613732,7132942129326), powerIntervalFromScaled (410435865424364671/500000000000000000:ℚ) (7494986061510,7498114062460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2855571934690,2872036305714), powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657)⟩,⟨powerIntervalFromScaled (677606917550255743/1000000000000000000:ℚ) (5663532936274,5668194259540), powerIntervalFromScaled (354608306882664671/500000000000000000:ℚ) (6053595763624,6057994225606)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2191955061472,2207269459189), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2341529232124,2357174790273)⟩,⟨powerIntervalFromScaled (23679569778435009/31250000000000000:ℚ) (6668141288464,6672052694572), powerIntervalFromScaled (393677735176779009/500000000000000000:ℚ) (7052178791346,7055743728060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1992405576831,2007204454926)⟩,⟨powerIntervalFromScaled (1548326692274649/1953125000000000:ℚ) (7122785590016,7126283486395), powerIntervalFromScaled (410106384401929009/500000000000000000:ℚ) (7486198363792,7489335411350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3184498651223,3201258151952)⟩,⟨powerIntervalFromScaled (10520904636594067/15625000000000000:ℚ) (5611484728086,5616178245050), powerIntervalFromScaled (352395011713129009/500000000000000000:ℚ) (5998479769119,6002917634312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2341529232124,2357174790273), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2496461707172,2512403984577)⟩,⟨powerIntervalFromScaled (47129030591988279/62500000000000000:ℚ) (6620864589106,6624816472696), powerIntervalFromScaled (195896541566842929/250000000000000000:ℚ) (7002914364275,7006525472296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1992405576831,2007204454926), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438)⟩,⟨powerIntervalFromScaled (49448611442857029/62500000000000000:ℚ) (7102247144631,7105764646830), powerIntervalFromScaled (204624632949167929/250000000000000000:ℚ) (7463353113027,7466513609103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3184498651223,3201258151952), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815)⟩,⟨powerIntervalFromScaled (41749609046750779/62500000000000000:ℚ) (5546542531733,5551275238013), powerIntervalFromScaled (174822306089367929/250000000000000000:ℚ) (5930210706569,5934696362234)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2496461707172,2512403984577), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2822514602919,2838940006572)⟩,⟨powerIntervalFromScaled (366332348596170643/500000000000000000:ℚ) (6348185783053,6352361492830), powerIntervalFromScaled (788720937122079289/1000000000000000000:ℚ) (7070052166948,7073600229306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798)⟩,⟨powerIntervalFromScaled (387105228084870643/500000000000000000:ℚ) (6880848513670,6884571857196), powerIntervalFromScaled (825755396791979289/1000000000000000000:ℚ) (7560214248240,7563274634789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377)⟩,⟨powerIntervalFromScaled (321709250505920643/500000000000000000:ℚ) (5250996414832,5255893380165), powerIntervalFromScaled (702741016904479289/1000000000000000000:ℚ) (5973021249471,5977477068479)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2822514602919,2838940006572), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3170333339863,3187083466486)⟩,⟨powerIntervalFromScaled (718613735415878597/1000000000000000000:ℚ) (6171126008595,6175438031303), powerIntervalFromScaled (774446206936364339/1000000000000000000:ℚ) (6883909533018,6887630100077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913)⟩,⟨powerIntervalFromScaled (764860477873178597/1000000000000000000:ℚ) (6759794200052,6763625757140), powerIntervalFromScaled (815927213877464339/1000000000000000000:ℚ) (7429127066653,7432322503304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4092458976792,4109265699612)⟩,⟨powerIntervalFromScaled (626395512103278597/1000000000000000000:ℚ) (5049292133391,5054287466306), powerIntervalFromScaled (685248750299964339/1000000000000000000:ℚ) (5757080278659,5761682004805)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3170333339863,3187083466486), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3540127852834,3557031141543)⟩,⟨powerIntervalFromScaled (700088271301324383/1000000000000000000:ℚ) (5940112170648,5944590965133), powerIntervalFromScaled (377870329730785033/500000000000000000:ℚ) (6642374870673,6646308397844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815)⟩,⟨powerIntervalFromScaled (751306744074124383/1000000000000000000:ℚ) (6585522391385,6589504215718), powerIntervalFromScaled (400970044843985033/500000000000000000:ℚ) (7243820775189,7247201401627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4092458976792,4109265699612), powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293)⟩,⟨powerIntervalFromScaled (605106271726324383/1000000000000000000:ℚ) (4800574856149,4805675383247), powerIntervalFromScaled (331764047884335033/500000000000000000:ℚ) (5492459158670,5497223662827)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3540127852834,3557031141543), powerIntervalFromScaled (19109803291/25697472000:ℚ) (5242971257848,5258523495867)⟩,⟨powerIntervalFromScaled (136538761244298149/250000000000000000:ℚ) (4132980840079,4138268630461), powerIntervalFromScaled (761558583834715971/1000000000000000000:ℚ) (6717206776071,6721075660740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553)⟩,⟨powerIntervalFromScaled (155002408277148149/250000000000000000:ℚ) (4974271826440,4979300796347), powerIntervalFromScaled (812750704613015971/1000000000000000000:ℚ) (7386914088050,7390152304906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6283797201494,6297203772067)⟩,⟨powerIntervalFromScaled (110571754339298149/250000000000000000:ℚ) (3036926167783,3042167892822), powerIntervalFromScaled (666538472424315971/1000000000000000000:ℚ) (5528899402912,5533642566506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/25697472000:ℚ) (5242971257848,5258523495867), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (383043137958770289/1000000000000000000:ℚ) (2461477833879,2466476037792), powerIntervalFromScaled (301696437107712769/500000000000000000:ℚ) (4780730561522,4785838691237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4503467679382,4519977614553), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (338671616031012769/500000000000000000:ℚ) (5660313673615,5664977008246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6283797201494,6297203772067), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (249655139925412769/500000000000000000:ℚ) (3625523640246,3630850396839)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12576506419477,12589799644435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373)⟩,⟨powerIntervalFromScaled (387518324627/10000000000000:ℚ) (86643437502,87240848062), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12576506419477,12589799644435), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (380824135911035033/500000000000000000:ℚ) (6718362438491,6722230315371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251656720045235033/500000000000000000:ℚ) (3668064192964,3673391443143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (426101261988535033/500000000000000000:ℚ) (7916530645290,7919207500893)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23386298452949,23478036374961)⟩,⟨powerIntervalFromScaled (403966756756918643/1000000000000000000:ℚ) (2660345747824,2665448080395), powerIntervalFromScaled (38850392080981299/40000000000000000:ℚ) (9582949518708,9583540267744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569)⟩,⟨powerIntervalFromScaled (147518178328718643/1000000000000000000:ℚ) (610695967895,613171593906), powerIntervalFromScaled (26449617807413299/40000000000000000:ℚ) (5464818309408,5469598767852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042)⟩,⟨powerIntervalFromScaled (493821673227818643/1000000000000000000:ℚ) (3567452774499,3572777689605), powerIntervalFromScaled (41847429669305299/40000000000000000:ℚ) (10680796921945,10681816392747)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23386298452949,23478036374961), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25540349242228,25650949928122)⟩,⟨powerIntervalFromScaled (71082298769999933/100000000000000000:ℚ) (6073636200996,6078020155546), powerIntervalFromScaled (1032635132343955381/1000000000000000000:ℚ) (10479596363609,10480307800430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667)⟩,⟨powerIntervalFromScaled (40333403994599933/100000000000000000:ℚ) (2654260972423,2659360446670), powerIntervalFromScaled (694854625398455381/1000000000000000000:ℚ) (5875353790479,5879877024800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182)⟩,⟨powerIntervalFromScaled (78510842773199933/100000000000000000:ℚ) (7022797053593,7026389587383), powerIntervalFromScaled (1098026465749955381/1000000000000000000:ℚ) (11461528443556,11463794381142)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25540349242228,25650949928122), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26655829978195,26776535554290)⟩,⟨powerIntervalFromScaled (437791644642644659/500000000000000000:ℚ) (8235812184967,8238125643843), powerIntervalFromScaled (262929274155078077/250000000000000000:ℚ) (10763272019702,10764419353788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667), powerIntervalFromScaled (25230546241/17131648000:ℚ) (23165234348227,23255087244015)⟩,⟨powerIntervalFromScaled (270348044974944659/500000000000000000:ℚ) (4072772961838,4078070319286), powerIntervalFromScaled (174893066398203077/250000000000000000:ℚ) (5933717442200,5938200670618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624)⟩,⟨powerIntervalFromScaled (470195123344144659/500000000000000000:ℚ) (9141294674233,9142482395710), powerIntervalFromScaled (277976280888428077/250000000000000000:ℚ) (11673463193456,11676081043095)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26655829978195,26776535554290), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27797062890512,27928331295648)⟩,⟨powerIntervalFromScaled (58365206300428703/62500000000000000:ℚ) (9048475057619,9049784368080), powerIntervalFromScaled (8929578713226859/8000000000000000:ℚ) (11739254455617,11741982690734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (23165234348227,23255087244015), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974)⟩,⟨powerIntervalFromScaled (36548983613128703/62500000000000000:ℚ) (4566882553781,4572064946346), powerIntervalFromScaled (5994913594287659/8000000000000000:ℚ) (6560663338157,6564666058064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166)⟩,⟨powerIntervalFromScaled (62092631734247453/62500000000000000:ℚ) (9904927871669,9905064790909), powerIntervalFromScaled (9367113958441259/8000000000000000:ℚ) (12587662513589,12591861145588)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27797062890512,27928331295648), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28964132699166,29106428459632)⟩,⟨powerIntervalFromScaled (992016046527092673/1000000000000000000:ℚ) (9883582920307,9883750398920), powerIntervalFromScaled (1180638394446058421/1000000000000000000:ℚ) (12740839660795,12745312783404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25180573788751,25287963198791)⟩,⟨powerIntervalFromScaled (628467255951292673/1000000000000000000:ℚ) (5073706647721,5078690684978), powerIntervalFromScaled (798791868361958421/1000000000000000000:ℚ) (7202316077105,7205737248950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883)⟩,⟨powerIntervalFromScaled (1046198770906492673/1000000000000000000:ℚ) (10680990958523,10682010729063), powerIntervalFromScaled (1229539796971158421/1000000000000000000:ℚ) (13517890248291,13523796362419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28964132699166,29106428459632), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30157122789071,30310916932004)⟩,⟨powerIntervalFromScaled (210018290589955993/200000000000000000:ℚ) (10739012213330,10740121841271), powerIntervalFromScaled (1245028718426072461/1000000000000000000:ℚ) (13767010076487,13773389515904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25180573788751,25287963198791), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627)⟩,⟨powerIntervalFromScaled (134347112381655993/200000000000000000:ℚ) (5591988112357,5596693509288), powerIntervalFromScaled (847842652588372461/1000000000000000000:ℚ) (7857435396402,7860177493055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187)⟩,⟨powerIntervalFromScaled (219705741603135993/200000000000000000:ℚ) (11469176642352,11471455181258), powerIntervalFromScaled (1287843701144372461/1000000000000000000:ℚ) (14463023847271,14470760030866)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30157122789071,30310916932004), powerIntervalFromScaled (345048994369/205579776000:ℚ) (30763363643474,30923085621313)⟩,⟨powerIntervalFromScaled (1139063660318780573/1000000000000000000:ℚ) (12091702259637,12095030877200), powerIntervalFromScaled (249495471923601847/200000000000000000:ℚ) (13806524152329,13812979272602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26751716415505,26873300869079)⟩,⟨powerIntervalFromScaled (745581802336580573/1000000000000000000:ℚ) (6512344598137,6516387542854), powerIntervalFromScaled (168499776878921847/200000000000000000:ℚ) (7785194884375,7788015861239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304)⟩,⟨powerIntervalFromScaled (1181464634916680573/1000000000000000000:ℚ) (12753848182091,12758344739348), powerIntervalFromScaled (257427538503421847/200000000000000000:ℚ) (14451459477677,14459172714812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (345048994369/205579776000:ℚ) (30763363643474,30923085621313), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31376115255601,31541885225064)⟩,⟨powerIntervalFromScaled (1168684004630088219/1000000000000000000:ℚ) (12553095004201,12557232064936), powerIntervalFromScaled (1278951042678834173/1000000000000000000:ℚ) (14317575439567,14325024000004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26751716415505,26873300869079), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383)⟩,⟨powerIntervalFromScaled (767519281833188219/1000000000000000000:ℚ) (6794148776474,6797949939224), powerIntervalFromScaled (866098223310734173/1000000000000000000:ℚ) (8105806796327,8108270422880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700)⟩,⟨powerIntervalFromScaled (1207957347644688219/1000000000000000000:ℚ) (13173159442895,13178421592492), powerIntervalFromScaled (1315382184942434173/1000000000000000000:ℚ) (14916363027018,14925009217070)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31376115255601,31541885225064), powerIntervalFromScaled (351349668731/205579776000:ℚ) (31995387692963,32167326600194)⟩,⟨powerIntervalFromScaled (47931053223813123/40000000000000000:ℚ) (13019439659710,13024418859721), powerIntervalFromScaled (1310404323768980667/1000000000000000000:ℚ) (14834091980870,14842571520871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27827679492707,27959234316209)⟩,⟨powerIntervalFromScaled (31573946419281123/40000000000000000:ℚ) (7078273584211,7081813862737), powerIntervalFromScaled (889595095370480667/1000000000000000000:ℚ) (8429051940287,8431136722759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523)⟩,⟨powerIntervalFromScaled (49373952726261123/40000000000000000:ℚ) (13595084113506,13601136188193), powerIntervalFromScaled (1343531551201880667/1000000000000000000:ℚ) (15384279723315,15393886160509)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (31995387692963,32167326600194), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32621190947752,32799420523388)⟩,⟨powerIntervalFromScaled (1227839523224533433/1000000000000000000:ℚ) (13490630741077,13496485464803), powerIntervalFromScaled (670917986621664189/500000000000000000:ℚ) (15355966329440,15365514068744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27827679492707,27959234316209), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297)⟩,⟨powerIntervalFromScaled (811068703198933433/1000000000000000000:ℚ) (7364592537477,7367853234998), powerIntervalFromScaled (456494070867114189/500000000000000000:ℚ) (8754801543187,8756486418610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523), powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435)⟩,⟨powerIntervalFromScaled (1260637761370733433/1000000000000000000:ℚ) (14019504257016,14026370111524), powerIntervalFromScaled (685792190024014189/500000000000000000:ℚ) (15855087589473,15865681067652)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32621190947752,32799420523388), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33253534938068,33438177692382)⟩,⟨powerIntervalFromScaled (628686245890059271/500000000000000000:ℚ) (13966565491033,13973328811085), powerIntervalFromScaled (5364237454456373/3906250000000000:ℚ) (15883093659873,15893746498128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28926552901299,29068490122615)⟩,⟨powerIntervalFromScaled (416339100011109271/500000000000000000:ℚ) (7652982860611,7655945685256), powerIntervalFromScaled (29258625980129109/31250000000000000:ℚ) (9082930307882,9084194643554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558)⟩,⟨powerIntervalFromScaled (643411459062809271/500000000000000000:ℚ) (14446304433884,14454007446516), powerIntervalFromScaled (341684396693953/244140625000000:ℚ) (16328667086589,16340273900459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33253534938068,33438177692382), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33892429509122,34083608727237)⟩,⟨powerIntervalFromScaled (160859271108552359/125000000000000000:ℚ) (14447143725207,14454848402306), powerIntervalFromScaled (702314796084333289/500000000000000000:ℚ) (16415371624678,16427166141106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28926552901299,29068490122615), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487)⟩,⟨powerIntervalFromScaled (106771995648939859/125000000000000000:ℚ) (7943325251087,7945972315105), powerIntervalFromScaled (479728729996833289/500000000000000000:ℚ) (9413316204747,9414139797498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411)⟩,⟨powerIntervalFromScaled (164112881779739859/125000000000000000:ℚ) (14875371584672,14883934658962), powerIntervalFromScaled (713697461293033289/500000000000000000:ℚ) (16804901003163,16817546949619)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33892429509122,34083608727237), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34537884434408,34735724171581)⟩,⟨powerIntervalFromScaled (1316343509579239121/1000000000000000000:ℚ) (14932267689947,14940946172952), powerIntervalFromScaled (44874663523174839/31250000000000000:ℚ) (16952700222215,16965672675369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30048406261026,30201143335697)⟩,⟨powerIntervalFromScaled (875560836273339121/1000000000000000000:ℚ) (8235503666944,8237817485715), powerIntervalFromScaled (30704098411037339/31250000000000000:ℚ) (9745840282316,9746203357619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815)⟩,⟨powerIntervalFromScaled (1338876959609539121/1000000000000000000:ℚ) (15306594921440,15316040487883), powerIntervalFromScaled (45473436023906089/31250000000000000:ℚ) (17283674352265,17297384731795)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34537884434408,34735724171581), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35189909416840,35394534493816)⟩,⟨powerIntervalFromScaled (269155898134090717/200000000000000000:ℚ) (15421841931554,15431526357569), powerIntervalFromScaled (45853830689688637/31250000000000000:ℚ) (17494981674872,17509168002477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30048406261026,30201143335697), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560)⟩,⟨powerIntervalFromScaled (179366334666450717/200000000000000000:ℚ) (8529405134007,8531368624893), powerIntervalFromScaled (31421745163888637/31250000000000000:ℚ) (10080269705647,10080386494733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783)⟩,⟨powerIntervalFromScaled (272948689476270717/200000000000000000:ℚ) (15739865827018,15750215844863), powerIntervalFromScaled (2896099758919407/1953125000000000:ℚ) (17764874275939,17779673894092)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35189909416840,35394534493816), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35848514089870,36060050088301)⟩,⟨powerIntervalFromScaled (687590554896543219/500000000000000000:ℚ) (15915773175749,15926495370303), powerIntervalFromScaled (1498628535296264937/1000000000000000000:ℚ) (18042120316514,18057556135376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31193308176776,31357267921970)⟩,⟨powerIntervalFromScaled (458993679071943219/500000000000000000:ℚ) (8824919570585,8826516051622), powerIntervalFromScaled (1028350318663164937/1000000000000000000:ℚ) (10416225970141,10416841544129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783), powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383)⟩,⟨powerIntervalFromScaled (695250676563893219/500000000000000000:ℚ) (16175077761378,16186353720476), powerIntervalFromScaled (1510353015904464937/1000000000000000000:ℚ) (18248389956176,18264303125099)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35848514089870,36060050088301), powerIntervalFromScaled (49576914721/27410636800:ℚ) (36180286802089,36395325590913)⟩,⟨powerIntervalFromScaled (711440632819070109/500000000000000000:ℚ) (16727441320816,16739916902221), powerIntervalFromScaled (1496210441314750761/1000000000000000000:ℚ) (17999670425436,18015008430299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31193308176776,31357267921970), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31483142938209,31649975038398)⟩,⟨powerIntervalFromScaled (478680337164370109/500000000000000000:ℚ) (9383279543085,9384143906960), powerIntervalFromScaled (1021675386063250761/1000000000000000000:ℚ) (10317748014813,10318215729051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183)⟩,⟨powerIntervalFromScaled (717241707486820109/500000000000000000:ℚ) (16926774774944,16939689819780), powerIntervalFromScaled (1506028440641750761/1000000000000000000:ℚ) (18172221575630,18187958078937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (36180286802089,36395325590913), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36513708018577,36732281276506)⟩,⟨powerIntervalFromScaled (1437724655978229311/1000000000000000000:ℚ) (16982594224947,16995632945710), powerIntervalFromScaled (755835010263462467/500000000000000000:ℚ) (18271606140678,18287573249342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31483142938209,31649975038398), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423)⟩,⟨powerIntervalFromScaled (968010269590229311/1000000000000000000:ℚ) (9536149172758,9536804598062), powerIntervalFromScaled (516428686809312467/500000000000000000:ℚ) (10482886504084,10483602933244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592)⟩,⟨powerIntervalFromScaled (1447439815809529311/1000000000000000000:ℚ) (17150250818734,17163662605134), powerIntervalFromScaled (759781263617762467/500000000000000000:ℚ) (18410929704284,18427221411081)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36513708018577,36732281276506), powerIntervalFromScaled (749954395177/411159552000:ℚ) (36848778924460,37070918424058)⟩,⟨powerIntervalFromScaled (1452559088231677449/1000000000000000000:ℚ) (17238803304253,17252413097791), powerIntervalFromScaled (1527121956381257823/1000000000000000000:ℚ) (18544685181099,18561289954431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32067150943476,32239808354458)⟩,⟨powerIntervalFromScaled (978630637634977449/1000000000000000000:ℚ) (9689373071836,9689815520701), powerIntervalFromScaled (1044010949421257823/1000000000000000000:ℚ) (10648424433534,10649393968644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446)⟩,⟨powerIntervalFromScaled (1460368603860677449/1000000000000000000:ℚ) (17374167160726,17388080909319), powerIntervalFromScaled (1533069937920057823/1000000000000000000:ℚ) (18650141717389,18666994309544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (36848778924460,37070918424058), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37185500700722,37411238308132)⟩,⟨powerIntervalFromScaled (91711527713554011/62500000000000000:ℚ) (17496057600091,17510246360632), powerIntervalFromScaled (771283059966150909/500000000000000000:ℚ) (18818896348477,18836147307573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32067150943476,32239808354458), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016)⟩,⟨powerIntervalFromScaled (61826352832404011/62500000000000000:ℚ) (9842938410780,9843163895470), powerIntervalFromScaled (527567984610350909/500000000000000000:ℚ) (10814348671458,10815575651376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118)⟩,⟨powerIntervalFromScaled (92079352530435261/62500000000000000:ℚ) (17598511136114,17612932009021), powerIntervalFromScaled (773275261315450909/500000000000000000:ℚ) (18889844535866,18907263634739)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37185500700722,37411238308132), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37523874524232,37753242198908)⟩,⟨powerIntervalFromScaled (74110030185475891/50000000000000000:ℚ) (17754346265779,17769121848387), powerIntervalFromScaled (311600476697208001/200000000000000000:ℚ) (19094228554935,19112134181135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32656950530310,32835541264737)⟩,⟨powerIntervalFromScaled (49989158035075891/50000000000000000:ℚ) (9996832505845,9996837088653), powerIntervalFromScaled (213246458013788001/200000000000000000:ℚ) (10980646228814,10982134940326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118), powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536)⟩,⟨powerIntervalFromScaled (74307139414725891/50000000000000000:ℚ) (17823270190902,17838203291865), powerIntervalFromScaled (312000826529768001/200000000000000000:ℚ) (19130025190603,19148016357152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37523874524232,37753242198908), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (748503726211487231/500000000000000000:ℚ) (18013658563969,18029028784571), powerIntervalFromScaled (786715310289364031/500000000000000000:ℚ) (19370670820403,19389239555293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32656950530310,32835541264737), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (505157526515387231/500000000000000000:ℚ) (10150822608626,10151042815501), powerIntervalFromScaled (538649885149614031/500000000000000000:ℚ) (11147304255797,11149058933713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (749493955557937231/500000000000000000:ℚ) (18048431879791,18063882254297), powerIntervalFromScaled (786715310289364031/500000000000000000:ℚ) (19370670820403,19389239555293)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T10Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T10Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (4253796047/12848736000:ℚ) (898291812451,908276920286)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (898291812451,908276920286), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1664642250652,1678389816376)⟩,⟨powerIntervalFromScaled (22237582584359953/62500000000000000:ℚ) (2209992309571,2214825236140), powerIntervalFromScaled (633090958286655381/1000000000000000000:ℚ) (5128328536263,5133286687936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831), powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571)⟩,⟨powerIntervalFromScaled (23318269264391203/62500000000000000:ℚ) (2368626676355,2373568404604), powerIntervalFromScaled (641342025051355381/1000000000000000000:ℚ) (5226259168097,5231168809077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785), powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124)⟩,⟨powerIntervalFromScaled (26468328860934953/62500000000000000:ℚ) (2850272407165,2855454053979), powerIntervalFromScaled (681979575288555381/1000000000000000000:ℚ) (5717001575833,5721629106557)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1664642250652,1678389816376), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2144574150602,2159774005328)⟩,⟨powerIntervalFromScaled (505035828199718643/1000000000000000000:ℚ) (3686415670808,3691742913007), powerIntervalFromScaled (39970093489227123/62500000000000000:ℚ) (5204601378333,5209521978003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1914355269363,1928927979372)⟩,⟨powerIntervalFromScaled (528120430795318643/1000000000000000000:ℚ) (3935139598175,3940453957642), powerIntervalFromScaled (41046602860102123/62500000000000000:ℚ) (5410637613231,5415448757195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1386681654459,1399305871155)⟩,⟨powerIntervalFromScaled (581082641617018643/1000000000000000000:ℚ) (4524720676252,4529916021762), powerIntervalFromScaled (44180940628545873/62500000000000000:ℚ) (6024669870974,6029089103390)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2144574150602,2159774005328), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458)⟩,⟨powerIntervalFromScaled (133353657258230219/250000000000000000:ℚ) (3992899585561,3998207644243), powerIntervalFromScaled (26575149978729299/40000000000000000:ℚ) (5502748512049,5507507025758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1914355269363,1928927979372), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (140796762748005219/250000000000000000:ℚ) (4322609990256,4327859440534), powerIntervalFromScaled (27496025503685299/40000000000000000:ℚ) (5783509662296,5788094151004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1386681654459,1399305871155), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (154291656065130219/250000000000000000:ℚ) (4940986766672,4946030137992), powerIntervalFromScaled (29606719963301299/40000000000000000:ℚ) (6443381637311,6447481094108)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2989349168715,3005953493738)⟩,⟨powerIntervalFromScaled (288254949922420029/500000000000000000:ℚ) (4472799948091,4478010463201), powerIntervalFromScaled (642407408734337229/1000000000000000000:ℚ) (5238946577737,5243849738648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2655180948401,2671381372481)⟩,⟨powerIntervalFromScaled (304983555985270029/500000000000000000:ℚ) (4857013220489,4862091478307), powerIntervalFromScaled (672129643115737229/1000000000000000000:ℚ) (5596781161129,5601483646588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833)⟩,⟨powerIntervalFromScaled (331927639717670029/500000000000000000:ℚ) (5496415994201,5501178197989), powerIntervalFromScaled (725973331651937229/1000000000000000000:ℚ) (6263669135267,6267910815024)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2989349168715,3005953493738), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3304863739213,3321691351051)⟩,⟨powerIntervalFromScaled (577683533300051899/1000000000000000000:ℚ) (4486107810609,4491314520277), powerIntervalFromScaled (20085976560577361/31250000000000000:ℚ) (5243043374580,5247944433563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2655180948401,2671381372481), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382)⟩,⟨powerIntervalFromScaled (615055552666951899/1000000000000000000:ℚ) (4916316655153,4921370491310), powerIntervalFromScaled (21130252249058611/31250000000000000:ℚ) (5645973494894,5650645756947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833), powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907)⟩,⟨powerIntervalFromScaled (668442168714451899/1000000000000000000:ℚ) (5551982613887,5556712079376), powerIntervalFromScaled (22810918390408611/31250000000000000:ℚ) (6313846451513,6318049162526)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3304863739213,3321691351051), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3469063416877,3485951634890)⟩,⟨powerIntervalFromScaled (591546976208936277/1000000000000000000:ℚ) (4644245352800,4649402517237), powerIntervalFromScaled (312688513985041929/500000000000000000:ℚ) (5037303411831,5042304229011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3075109167069,3091788671205)⟩,⟨powerIntervalFromScaled (630963272577436277/1000000000000000000:ℚ) (5103170305712,5108140485070), powerIntervalFromScaled (331360501773641929/500000000000000000:ℚ) (5482702335216,5487472494033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2545962602841,2561990231711)⟩,⟨powerIntervalFromScaled (683943116526836277/1000000000000000000:ℚ) (5741063168356,5745675255642), powerIntervalFromScaled (358014435169941929/500000000000000000:ℚ) (6138725936279,6143062113866)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3469063416877,3485951634890), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3637581136310,3654494475864)⟩,⟨powerIntervalFromScaled (294462296829235021/500000000000000000:ℚ) (4614200000548,4619367185952), powerIntervalFromScaled (622527986256925311/1000000000000000000:ℚ) (5003814731972,5008830649650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3075109167069,3091788671205), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162)⟩,⟨powerIntervalFromScaled (315221700864335021/500000000000000000:ℚ) (5097029172665,5102002260779), powerIntervalFromScaled (661923411237725311/1000000000000000000:ℚ) (5473065732748,5477841451900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2545962602841,2561990231711), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079)⟩,⟨powerIntervalFromScaled (341455680418485021/500000000000000000:ℚ) (5728415871285,5733036094199), powerIntervalFromScaled (714838067660525311/1000000000000000000:ℚ) (6123817896540,6128165105373)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3637581136310,3654494475864), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3810433843784,3827335745546)⟩,⟨powerIntervalFromScaled (146317191926031503/250000000000000000:ℚ) (4572417017806,4577597668156), powerIntervalFromScaled (618644936991629533/1000000000000000000:ℚ) (4958285592653,4963321519648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880)⟩,⟨powerIntervalFromScaled (157237138917681503/250000000000000000:ℚ) (5079383851104,5084365237356), powerIntervalFromScaled (660150734841029533/1000000000000000000:ℚ) (5451667213960,5456455192290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2855571934690,2872036305714)⟩,⟨powerIntervalFromScaled (170199677921831503/250000000000000000:ℚ) (5702546417601,5707183155693), powerIntervalFromScaled (712566670418929533/1000000000000000000:ℚ) (6095413278478,6099781360033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3810433843784,3827335745546), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3987638189028,4004491034414)⟩,⟨powerIntervalFromScaled (580581800274555743/1000000000000000000:ℚ) (4519024711412,4524221763373), powerIntervalFromScaled (306865211427964671/500000000000000000:ℚ) (4900851021286,4905911326567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271)⟩,⟨powerIntervalFromScaled (626481265388855743/1000000000000000000:ℚ) (5050301957782,5055296826870), powerIntervalFromScaled (328702883572464671/500000000000000000:ℚ) (5418584099313,5423390791658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2855571934690,2872036305714), powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657)⟩,⟨powerIntervalFromScaled (677606917550255743/1000000000000000000:ℚ) (5663532936274,5668194259540), powerIntervalFromScaled (354608306882664671/500000000000000000:ℚ) (6053595763624,6057994225606)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3987638189028,4004491034414), powerIntervalFromScaled (137623675727/205579776000:ℚ) (4169210536504,4185975662601)⟩,⟨powerIntervalFromScaled (17964567052410009/31250000000000000:ℚ) (4454182354536,4459398097271), powerIntervalFromScaled (303893578798979009/500000000000000000:ℚ) (4831676418969,4836764792109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467)⟩,⟨powerIntervalFromScaled (19470131562203759/31250000000000000:ℚ) (5009877386158,5014890594072), powerIntervalFromScaled (326845733654029009/500000000000000000:ℚ) (5373919599488,5378751093298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3184498651223,3201258151952)⟩,⟨powerIntervalFromScaled (10520904636594067/15625000000000000:ℚ) (5611484728086,5616178245050), powerIntervalFromScaled (352395011713129009/500000000000000000:ℚ) (5998479769119,6002917634312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (137623675727/205579776000:ℚ) (4169210536504,4185975662601), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4355166976038,4371804690019)⟩,⟨powerIntervalFromScaled (35507776182975779/62500000000000000:ℚ) (4378080662797,4383316598425), powerIntervalFromScaled (150204508957342929/250000000000000000:ℚ) (4750958011092,4756077323433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256)⟩,⟨powerIntervalFromScaled (38665014075244529/62500000000000000:ℚ) (4958230426264,4963266377138), powerIntervalFromScaled (162252742711717929/250000000000000000:ℚ) (5317802943367,5322664836266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3184498651223,3201258151952), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815)⟩,⟨powerIntervalFromScaled (41749609046750779/62500000000000000:ℚ) (5546542531733,5551275238013), powerIntervalFromScaled (174822306089367929/250000000000000000:ℚ) (5930210706569,5934696362234)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4355166976038,4371804690019), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4740295176989,4756554937868)⟩,⟨powerIntervalFromScaled (270451602031370643/500000000000000000:ℚ) (4075052172773,4080349191386), powerIntervalFromScaled (602850410235479289/1000000000000000000:ℚ) (4774453237624,4779563747482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256), powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300)⟩,⟨powerIntervalFromScaled (298136392959770643/500000000000000000:ℚ) (4698545277857,4703683619710), powerIntervalFromScaled (653391867025479289/1000000000000000000:ℚ) (5370321988292,5375155456493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377)⟩,⟨powerIntervalFromScaled (321709250505920643/500000000000000000:ℚ) (5250996414832,5255893380165), powerIntervalFromScaled (702741016904479289/1000000000000000000:ℚ) (5973021249471,5977477068479)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4740295176989,4756554937868), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5563840386800,5578824105433)⟩,⟨powerIntervalFromScaled (479439671521178597/1000000000000000000:ℚ) (3416699334323,3422013026986), powerIntervalFromScaled (299372237874485033/500000000000000000:ℚ) (4727024375535,4732152481795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (545235810866078597/1000000000000000000:ℚ) (4122822924609,4128112418585), powerIntervalFromScaled (327081795578985033/500000000000000000:ℚ) (5379590422259,5384418796817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377), powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293)⟩,⟨powerIntervalFromScaled (586636968335178597/1000000000000000000:ℚ) (4588040346460,4593216026433), powerIntervalFromScaled (350662538259785033/500000000000000000:ℚ) (5955448427500,5959916547690)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5563840386800,5578824105433), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (285652980660112769/500000000000000000:ℚ) (4413942869543,4419169525869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (318604559051662769/500000000000000000:ℚ) (5177133290974,5182067601739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (339328551653212769/500000000000000000:ℚ) (5676360089136,5681013371854)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14781041840804,14807682615035)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (706156523007/2000000000000:ℚ) (2185327808481,2190142366250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14781041840804,14807682615035), powerIntervalFromScaled (15788353/12092928:ℚ) (17836006947754,17883630429220)⟩,⟨powerIntervalFromScaled (3377935875275317/15625000000000000:ℚ) (1067338203687,1070799481917), powerIntervalFromScaled (302878518184935033/500000000000000000:ℚ) (4808118699367,4813216305163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15584268147494,15616164242109)⟩,⟨powerIntervalFromScaled (973312420697509/31250000000000000:ℚ) (62967661341,63431116491), powerIntervalFromScaled (189505208829385033/500000000000000000:ℚ) (2423712871122,2428688727843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16792181777222,16832339687955)⟩,⟨powerIntervalFromScaled (809083064932971/7812500000000000:ℚ) (364233272198,365983389080), powerIntervalFromScaled (250313981121685033/500000000000000000:ℚ) (3639509023726,3644836021874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17836006947754,17883630429220), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782)⟩,⟨powerIntervalFromScaled (202662971997020029/500000000000000000:ℚ) (2673431769223,2678540180754), powerIntervalFromScaled (433496006206264671/500000000000000000:ℚ) (8118029489771,8120479125644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15584268147494,15616164242109), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (90076031984020029/500000000000000000:ℚ) (817741147578,820709297073), powerIntervalFromScaled (297660434358664671/500000000000000000:ℚ) (4687591667120,4692733879374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16792181777222,16832339687955), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (150471713470420029/500000000000000000:ℚ) (1730435059259,1734833239441), powerIntervalFromScaled (387101168881764671/500000000000000000:ℚ) (6880743110853,6884466549947)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23003767913183,23092250166096)⟩,⟨powerIntervalFromScaled (167247977250655219/250000000000000000:ℚ) (5558654116030,5563379596618), powerIntervalFromScaled (37307247245521299/40000000000000000:ℚ) (9032030310819,9033361019976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267)⟩,⟨powerIntervalFromScaled (99854841522380219/250000000000000000:ℚ) (2616711846693,2621793233629), powerIntervalFromScaled (25475816162205299/40000000000000000:ℚ) (5173410303396,5178346456349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (296642737/205579776:ℚ) (22160508843423,22241919349042)⟩,⟨powerIntervalFromScaled (144234464793505219/250000000000000000:ℚ) (4477651146064,4482860280578), powerIntervalFromScaled (33905923977305299/40000000000000000:ℚ) (7854801610904,7857546600333)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23003767913183,23092250166096), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23934196886723,24030648443639)⟩,⟨powerIntervalFromScaled (808847505627792849/1000000000000000000:ℚ) (7335148081797,7338438284019), powerIntervalFromScaled (59604410328545873/62500000000000000:ℚ) (9330491974866,9331427654519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20877116357872,20948052214732)⟩,⟨powerIntervalFromScaled (515456583933392849/1000000000000000000:ℚ) (3798059101915,3803383470809), powerIntervalFromScaled (40338183897877123/62500000000000000:ℚ) (5274767162676,5279651788798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22160508843423,22241919349042), powerIntervalFromScaled (296642737/201548800:ℚ) (23133540290885,23223123731060)⟩,⟨powerIntervalFromScaled (724521598651792849/1000000000000000000:ℚ) (6245379956928,6249635696154), powerIntervalFromScaled (54557380874927123/62500000000000000:ℚ) (8199216265479,8201572297870)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23934196886723,24030648443639), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24884546885453,24989311932814)⟩,⟨powerIntervalFromScaled (859052917404818643/1000000000000000000:ℚ) (8009664936686,8012237679698), powerIntervalFromScaled (504646827749347303/500000000000000000:ℚ) (10135856492400,10136054702020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20877116357872,20948052214732), powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353)⟩,⟨powerIntervalFromScaled (553344864519718643/1000000000000000000:ℚ) (4212702661281,4217975834238), powerIntervalFromScaled (344140616426297303/500000000000000000:ℚ) (5794336099233,5798913476387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (23133540290885,23223123731060), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042)⟩,⟨powerIntervalFromScaled (778987257821018643/1000000000000000000:ℚ) (6942954861198,6946621487747), powerIntervalFromScaled (466546019710747303/500000000000000000:ℚ) (9037843143518,9039166293677)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24884546885453,24989311932814), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25854878773959,25968306197778)⟩,⟨powerIntervalFromScaled (908669228476108547/1000000000000000000:ℚ) (8694367570525,8696127981133), powerIntervalFromScaled (1064370759309555381/1000000000000000000:ℚ) (10952692296070,10954136754474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647)⟩,⟨powerIntervalFromScaled (590370910402408547/1000000000000000000:ℚ) (4630763238505,4635924934492), powerIntervalFromScaled (730325650196455381/1000000000000000000:ℚ) (6318601362441,6322800350712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25147421199589,25254515894434)⟩,⟨powerIntervalFromScaled (833129825257708547/1000000000000000000:ℚ) (7659047228523,7662003618639), powerIntervalFromScaled (992991728975155381/1000000000000000000:ℚ) (9897786641060,9897933791741)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25854878773959,25968306197778), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26347556702381,26465447599563)⟩,⟨powerIntervalFromScaled (49100918390531631/50000000000000000:ℚ) (9738410904029,9738784449561), powerIntervalFromScaled (267164895477199547/250000000000000000:ℚ) (11017129628412,11018676251130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22970579447483,23058780624270)⟩,⟨powerIntervalFromScaled (32542789396876631/50000000000000000:ℚ) (5339899125898,5344749150745), powerIntervalFromScaled (181998221094874547/250000000000000000:ℚ) (6289139843007,6293361814028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25147421199589,25254515894434), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25665074301302,25776793772864)⟩,⟨powerIntervalFromScaled (45563630518681631/50000000000000000:ℚ) (8730780535388,8732495506606), powerIntervalFromScaled (249948549809724547/250000000000000000:ℚ) (9996993744351,9996998093910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26347556702381,26465447599563), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26845252524863,26967695853342)⟩,⟨powerIntervalFromScaled (100694881264319933/100000000000000000:ℚ) (10101524761178,10101672631129), powerIntervalFromScaled (136898551567113953/125000000000000000:ℚ) (11418340429416,11420535348757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22970579447483,23058780624270), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134)⟩,⟨powerIntervalFromScaled (66925108715339933/100000000000000000:ℚ) (5561800309784,5566523907126), powerIntervalFromScaled (93478726427013953/125000000000000000:ℚ) (6541048511479,6545067622764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25665074301302,25776793772864), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182)⟩,⟨powerIntervalFromScaled (93870057253529933/100000000000000000:ℚ) (9117310642698,9118529913097), powerIntervalFromScaled (128613144177613953/125000000000000000:ℚ) (10424424902931,10425052848318)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26845252524863,26967695853342), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27347973603262,27475058892552)⟩,⟨powerIntervalFromScaled (206345037994438869/200000000000000000:ℚ) (10466128634347,10466819651363), powerIntervalFromScaled (280392357611628077/250000000000000000:ℚ) (11821761735075,11824629158167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167)⟩,⟨powerIntervalFromScaled (137484700424018869/200000000000000000:ℚ) (5783790688380,5788374992860), powerIntervalFromScaled (191862124452003077/250000000000000000:ℚ) (6793233459929,6797035435744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26717463752125,26838734068278)⟩,⟨powerIntervalFromScaled (193208363822338869/200000000000000000:ℚ) (9507834373769,9508528767987), powerIntervalFromScaled (264484237004778077/250000000000000000:ℚ) (10856250850050,10857543431204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27347973603262,27475058892552), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27855727247149,27987544594962)⟩,⟨powerIntervalFromScaled (528172862694344659/500000000000000000:ℚ) (10832440171517,10833695446282), powerIntervalFromScaled (71737543083863951/62500000000000000:ℚ) (12227232486318,12230795968907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785)⟩,⟨powerIntervalFromScaled (352685577100294659/500000000000000000:ℚ) (6005706424482,6010139164806), powerIntervalFromScaled (49177930332757701/62500000000000000:ℚ) (7045525279791,7049096481406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26717463752125,26838734068278), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624)⟩,⟨powerIntervalFromScaled (496647370137494659/500000000000000000:ℚ) (9902199106760,9902339936456), powerIntervalFromScaled (67930488263001451/62500000000000000:ℚ) (11292320964340,11294310016280)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27855727247149,27987544594962), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28368520714626,28505160783537)⟩,⟨powerIntervalFromScaled (540404342574941761/500000000000000000:ℚ) (11200307307099,11202147332172), powerIntervalFromScaled (9391042303538059/8000000000000000:ℚ) (12634595353732,12638877802485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625)⟩,⟨powerIntervalFromScaled (361546103093691761/500000000000000000:ℚ) (6227388720598,6231658214694), powerIntervalFromScaled (6448183692408459/8000000000000000:ℚ) (7297759385978,7301086807074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27792690573598,27923918088496)⟩,⟨powerIntervalFromScaled (510228882597791761/500000000000000000:ℚ) (10299815717079,10300256653301), powerIntervalFromScaled (8926048147505259/8000000000000000:ℚ) (11732484511476,11735201363133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28368520714626,28505160783537), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28886361213115,29027915227274)⟩,⟨powerIntervalFromScaled (69069523403122453/62500000000000000:ℚ) (11569581608788,11572026261561), powerIntervalFromScaled (1199806368040912161/1000000000000000000:ℚ) (13043696550759,13048720225748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253)⟩,⟨powerIntervalFromScaled (46286553785034953/62500000000000000:ℚ) (6448683533154,6452778683008), powerIntervalFromScaled (824974757938812161/1000000000000000000:ℚ) (7549775756627,7552847018395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27792690573598,27923918088496), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166)⟩,⟨powerIntervalFromScaled (65470585021697453/62500000000000000:ℚ) (10700812557215,10701862974106), powerIntervalFromScaled (1144539880530112161/1000000000000000000:ℚ) (12176594732531,12180070206716)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28886361213115,29027915227274), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29147176337642,29291221708085)⟩,⟨powerIntervalFromScaled (1143159130958395197/1000000000000000000:ℚ) (12155172720609,12158611055285), powerIntervalFromScaled (1199117719291358421/1000000000000000000:ℚ) (13032777101566,13037780747646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25398437312024,25507768490803)⟩,⟨powerIntervalFromScaled (771751353014595197/1000000000000000000:ℚ) (6848944810299,6852696974405), powerIntervalFromScaled (820772397563158421/1000000000000000000:ℚ) (7493661177834,7496790543656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166), powerIntervalFromScaled (889928211/548212736:ℚ) (28614140286031,28753105679818)⟩,⟨powerIntervalFromScaled (1088412023077495197/1000000000000000000:ℚ) (11315428509237,11317455157862), powerIntervalFromScaled (1145306116464658421/1000000000000000000:ℚ) (12188487823364,12191983940318)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29147176337642,29291221708085), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29409255900135,29555815642022)⟩,⟨powerIntervalFromScaled (231067329649999519/200000000000000000:ℚ) (12344512379382,12348280861333), powerIntervalFromScaled (605907721467514069/500000000000000000:ℚ) (13234578022162,13239953953819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25398437312024,25507768490803), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865)⟩,⟨powerIntervalFromScaled (156092549137639519/200000000000000000:ℚ) (6962174206642,6965823118563), powerIntervalFromScaled (414969339109664069/500000000000000000:ℚ) (7616229395455,7619231068129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28614140286031,28753105679818), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28890825468350,29032422034059)⟩,⟨powerIntervalFromScaled (220406608617779519/200000000000000000:ℚ) (11522585653646,11524952396362), powerIntervalFromScaled (579738041069364069/500000000000000000:ℚ) (12409082779389,12412964818572)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29409255900135,29555815642022), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29672600787608,29821697985394)⟩,⟨powerIntervalFromScaled (36483550518677469/31250000000000000:ℚ) (12534134679604,12538238027079), powerIntervalFromScaled (306118393469903379/250000000000000000:ℚ) (13436717484746,13442470805308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988)⟩,⟨powerIntervalFromScaled (24659882632008719/31250000000000000:ℚ) (7075229231030,7078772393484), powerIntervalFromScaled (209761905309753379/250000000000000000:ℚ) (7738650494957,7741521781447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28890825468350,29032422034059), powerIntervalFromScaled (67337901299/41115955200:ℚ) (29168946763520,29313200581589)⟩,⟨powerIntervalFromScaled (1089482981854667/976562500000000:ℚ) (11730560385069,11733274002400), powerIntervalFromScaled (293405958374778379/250000000000000000:ℚ) (12630569141917,12634844390372)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29672600787608,29821697985394), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29937211884053,30088869691285)⟩,⟨powerIntervalFromScaled (1179569836236692673/1000000000000000000:ℚ) (12724022224835,12728465079675), powerIntervalFromScaled (1237091896184759491/1000000000000000000:ℚ) (13639177554883,13645313288621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965)⟩,⟨powerIntervalFromScaled (797711636314092673/1000000000000000000:ℚ) (7188092142449,7191527130020), powerIntervalFromScaled (848098997152759491/1000000000000000000:ℚ) (7860906115392,7863644398089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (29168946763520,29313200581589), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883)⟩,⟨powerIntervalFromScaled (1129204433827892673/1000000000000000000:ℚ) (11939336094214,11942403305561), powerIntervalFromScaled (1187749175544559491/1000000000000000000:ℚ) (12852929938940,12857605621120)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29937211884053,30088869691285), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30203090070457,30357331709583)⟩,⟨powerIntervalFromScaled (1191625109508386591/1000000000000000000:ℚ) (12914157806625,12918944734474), powerIntervalFromScaled (1249670196183972461/1000000000000000000:ℚ) (13841940484218,13848463576536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860)⟩,⟨powerIntervalFromScaled (806248711798686591/1000000000000000000:ℚ) (7300745441747,7304069900507), powerIntervalFromScaled (857092578811672461/1000000000000000000:ℚ) (7982978134049,7985580870403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29729502001617,29879148902225)⟩,⟨powerIntervalFromScaled (1142754446085586591/1000000000000000000:ℚ) (12148896376070,12152323839776), powerIntervalFromScaled (1201851915448172461/1000000000000000000:ℚ) (13076148399057,13081231676861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30203090070457,30357331709583), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30470236224826,30627084986999)⟩,⟨powerIntervalFromScaled (240727848163629831/200000000000000000:ℚ) (13104524400309,13109659890838), powerIntervalFromScaled (50488330497570803/40000000000000000:ℚ) (14044988706388,14051904024017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025)⟩,⟨powerIntervalFromScaled (162945452525449831/200000000000000000:ℚ) (7413171866036,7416383513149), powerIntervalFromScaled (34641125653674803/40000000000000000:ℚ) (8104848661061,8107313383216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29729502001617,29879148902225), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30011938089342,30164320987739)⟩,⟨powerIntervalFromScaled (231256086786829831/200000000000000000:ℚ) (12359225024235,12363019337652), powerIntervalFromScaled (48637274500530803/40000000000000000:ℚ) (13300207945994,13305705918815)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30470236224826,30627084986999), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30738651222211,30898130467095)⟩,⟨powerIntervalFromScaled (607806018297704003/500000000000000000:ℚ) (13295105160980,13300593628105), powerIntervalFromScaled (1274705885697745943/1000000000000000000:ℚ) (14248304833099,14255617164297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26778297853763,26900126231123)⟩,⟨powerIntervalFromScaled (411573541408054003/500000000000000000:ℚ) (7525354383320,7528451006655), powerIntervalFromScaled (874905462100545943/1000000000000000000:ℚ) (8226500034257,8228824348670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30011938089342,30164320987739), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30295814579576,30450959891424)⟩,⟨powerIntervalFromScaled (584891111523504003/500000000000000000:ℚ) (12570306025477,12574473725042), powerIntervalFromScaled (1229988828130645943/1000000000000000000:ℚ) (13525092193360,13531011898136)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30738651222211,30898130467095), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31008335934722,31170469090301)⟩,⟨powerIntervalFromScaled (245508661050855993/200000000000000000:ℚ) (13485883419602,13491729201714), powerIntervalFromScaled (257432571769654961/200000000000000000:ℚ) (14451871650338,14459585705091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26778297853763,26900126231123), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143)⟩,⟨powerIntervalFromScaled (166301593681895993/200000000000000000:ℚ) (7637276187387,7640255645114), powerIntervalFromScaled (176744864126494961/200000000000000000:ℚ) (8347914814220,8350096401283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30295814579576,30450959891424), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187)⟩,⟨powerIntervalFromScaled (236651928198155993/200000000000000000:ℚ) (12782123554525,12786671115834), powerIntervalFromScaled (248804525147374961/200000000000000000:ℚ) (13750784939627,13757133350889)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31008335934722,31170469090301), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31279291231558,31444101793945)⟩,⟨powerIntervalFromScaled (1239432857155050807/1000000000000000000:ℚ) (13676842679271,13683050039463), powerIntervalFromScaled (259915795376241847/200000000000000000:ℚ) (14655672114749,14663792524978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423)⟩,⟨powerIntervalFromScaled (839809717440450807/1000000000000000000:ℚ) (7748920692891,7751780913078), powerIntervalFromScaled (178496899725801847/200000000000000000:ℚ) (8469075779578,8471112393229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30867893014685,31028642732875)⟩,⟨powerIntervalFromScaled (1196712517187850807/1000000000000000000:ℚ) (12994661969080,12999595806969), powerIntervalFromScaled (251606614154841847/200000000000000000:ℚ) (13977270163309,13984054193243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31279291231558,31444101793945), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31551517979021,31719029512271)⟩,⟨powerIntervalFromScaled (1251280504567480573/1000000000000000000:ℚ) (13867966611622,13874539737921), powerIntervalFromScaled (1311954036847101883/1000000000000000000:ℚ) (14859689350111,14868220669878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668)⟩,⟨powerIntervalFromScaled (848052129893880573/1000000000000000000:ℚ) (7860271530671,7863010510875), powerIntervalFromScaled (901185779886801883/1000000000000000000:ℚ) (8589965922470,8591855389799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30867893014685,31028642732875), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304)⟩,⟨powerIntervalFromScaled (1210140682880180573/1000000000000000000:ℚ) (13207905805028,13213232273658), powerIntervalFromScaled (1272019980650401883/1000000000000000000:ℚ) (14204532018329,14211758516836)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31551517979021,31719029512271), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31825017040544,31995253176462)⟩,⟨powerIntervalFromScaled (252617212326885191/200000000000000000:ℚ) (14059239053357,14066182058958), powerIntervalFromScaled (1324287837818634173/1000000000000000000:ℚ) (15063906643972,15072853349692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970)⟩,⟨powerIntervalFromScaled (171247001534005191/200000000000000000:ℚ) (7971312543257,7973928350110), powerIntervalFromScaled (909827950269434173/1000000000000000000:ℚ) (8710568444228,8712308665083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31445745763241,31612206545294)⟩,⟨powerIntervalFromScaled (244708794218865191/200000000000000000:ℚ) (13421839771861,13427565164802), powerIntervalFromScaled (1285983174701834173/1000000000000000000:ℚ) (14432554829602,14440230584364)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31825017040544,31995253176462), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32099789276707,32272773714664)⟩,⟨powerIntervalFromScaled (1274849344337088219/1000000000000000000:ℚ) (14250644002911,14257960926412), powerIntervalFromScaled (1336580180851968387/1000000000000000000:ℚ) (15268307444383,15277673935041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826)⟩,⟨powerIntervalFromScaled (864358154548988219/1000000000000000000:ℚ) (8082027780569,8084518549357), powerIntervalFromScaled (918410797668168387/1000000000000000000:ℚ) (8830866751211,8832455697794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31445745763241,31612206545294), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700)⟩,⟨powerIntervalFromScaled (1236922216606788219/1000000000000000000:ℚ) (13636448748263,13642579298587), powerIntervalFromScaled (1299922474155568387/1000000000000000000:ℚ) (14661323088768,14669454825312)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32099789276707,32272773714664), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32375835545259,32551592052007)⟩,⟨powerIntervalFromScaled (1286570170460752663/1000000000000000000:ℚ) (14442165617226,14449860422871), powerIntervalFromScaled (1348830868950280667/1000000000000000000:ℚ) (15472875356763,15482665954126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157)⟩,⟨powerIntervalFromScaled (872421376156652663/1000000000000000000:ℚ) (8192401495788,8194765430032), powerIntervalFromScaled (926934111965280667/1000000000000000000:ℚ) (8950844450824,8952280167288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32029381221506,32201660383439)⟩,⟨powerIntervalFromScaled (1250275255911352663/1000000000000000000:ℚ) (13851717777899,13858259658270), powerIntervalFromScaled (1313837702093480667/1000000000000000000:ℚ) (14890821450094,14899415831866)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32375835545259,32551592052007), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32653156701139,32831709110624)⟩,⟨powerIntervalFromScaled (51929934382445123/40000000000000000:ℚ) (14633788208638,14641864786556), powerIntervalFromScaled (1361039707027094017/1000000000000000000:ℚ) (15677594140851,15687813089694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325)⟩,⟨powerIntervalFromScaled (35216979197209123/40000000000000000:ℚ) (8302418141397,8304653512424), powerIntervalFromScaled (935397684997194017/1000000000000000000:ℚ) (9070485347695,9071765949729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32029381221506,32201660383439), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523)⟩,⟨powerIntervalFromScaled (50544117087433123/40000000000000000:ℚ) (14067632065334,14074591388105), powerIntervalFromScaled (1327728683416994017/1000000000000000000:ℚ) (15121034726545,15130098354983)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (221/256:ℚ) (7257917582584,7268595638701)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32653156701139,32831709110624), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32792295628233,32972254947764)⟩,⟨powerIntervalFromScaled (1317953408533226931/1000000000000000000:ℚ) (14958914642801,14967647285107), powerIntervalFromScaled (679559707840464189/500000000000000000:ℚ) (15645338492466,15655489690974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325), powerIntervalFromScaled (333424429757/205579776000:ℚ) (28558602522737,28697041269329)⟩,⟨powerIntervalFromScaled (896436950687426931/1000000000000000000:ℚ) (8523921665831,8525891828552), powerIntervalFromScaled (465799023918714189/500000000000000000:ℚ) (9016711771373,9018062374825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523), powerIntervalFromScaled (47166195183/27410636800:ℚ) (32470907735970,32647621502889)⟩,⟨powerIntervalFromScaled (1284974745861826931/1000000000000000000:ℚ) (14416048683488,14423691740802), powerIntervalFromScaled (663328035596714189/500000000000000000:ℚ) (15103218937862,15112246069454)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7257917582584,7268595638701), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32792295628233,32972254947764), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32931753596498,33113125809678)⟩,⟨powerIntervalFromScaled (66189881282117717/50000000000000000:ℚ) (15055773226402,15064703311202), powerIntervalFromScaled (170644309137173113/125000000000000000:ℚ) (15746781263967,15757145859473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333424429757/205579776000:ℚ) (28558602522737,28697041269329), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154)⟩,⟨powerIntervalFromScaled (45021415754637717/50000000000000000:ℚ) (8579420719061,8581323120303), powerIntervalFromScaled (116968660218123113/125000000000000000:ℚ) (9075466344031,9076740438543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (32470907735970,32647621502889), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32618807726639,32797013239092)⟩,⟨powerIntervalFromScaled (64582941820802717/50000000000000000:ℚ) (14525565785648,14533426299700), powerIntervalFromScaled (166692902004848113/125000000000000000:ℚ) (15217727332726,15226989573218)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (223/256:ℚ) (7401870405790,7412092458746)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32931753596498,33113125809678), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33071530712019,33254321810799)⟩,⟨powerIntervalFromScaled (664815552584736163/500000000000000000:ℚ) (15152649659546,15161778128323), powerIntervalFromScaled (1371178936659576241/1000000000000000000:ℚ) (15848251346075,15858830345444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154), powerIntervalFromScaled (111574577877/68526592000:ℚ) (28800649205482,28941386869008)⟩,⟨powerIntervalFromScaled (452202282091686163/500000000000000000:ℚ) (8634822439765,8636656680846), powerIntervalFromScaled (939885442480476241/1000000000000000000:ℚ) (9134127163331,9135324322588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32618807726639,32797013239092), powerIntervalFromScaled (142091871023/82231910400:ℚ) (32767070175453,32946774222298)⟩,⟨powerIntervalFromScaled (649168259091786163/500000000000000000:ℚ) (14635237785234,14643317265108), powerIntervalFromScaled (1340424177809476241/1000000000000000000:ℚ) (15332404159438,15341903108637)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7401870405790,7412092458746), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33071530712019,33254321810799), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33211627080713,33395843065378)⟩,⟨powerIntervalFromScaled (1335453825130133433/1000000000000000000:ℚ) (15249542032007,15258869817026), powerIntervalFromScaled (137719278274726749/100000000000000000:ℚ) (15949746770006,15960541170611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111574577877/68526592000:ℚ) (28800649205482,28941386869008), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945)⟩,⟨powerIntervalFromScaled (908365674476433433/1000000000000000000:ℚ) (8690124949584,8691890640200), powerIntervalFromScaled (94400650480396749/100000000000000000:ℚ) (9192692283238,9193812089649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (32767070175453,32946774222298), powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435)⟩,⟨powerIntervalFromScaled (1305007771473533433/1000000000000000000:ℚ) (14745062886714,14753362833959), powerIntervalFromScaled (134729893535296749/100000000000000000:ℚ) (15447247580181,15456984830206)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (225/256:ℚ) (7547354774177,7557102966478)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33211627080713,33395843065378), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33352042808320,33537689687485)⟩,⟨powerIntervalFromScaled (670632881822271209/500000000000000000:ℚ) (15346448442603,15355976466927), powerIntervalFromScaled (43224874620347859/31250000000000000:ℚ) (16051265575981,16062276365716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945), powerIntervalFromScaled (67204607501/41115955200:ℚ) (29043797671688,29186854244861)⟩,⟨powerIntervalFromScaled (456155811298121209/500000000000000000:ℚ) (8745326381748,8747023139942), powerIntervalFromScaled (29628513862147859/31250000000000000:ℚ) (9251159769255,9252201813925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435), powerIntervalFromScaled (142685156497/82231910400:ℚ) (33064682962475,33247404485194)⟩,⟨powerIntervalFromScaled (655836288346971209/500000000000000000:ℚ) (14855039303723,14863561212358), powerIntervalFromScaled (10579433340797121/7812500000000000:ℚ) (15562255766230,15572232901519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7547354774177,7557102966478), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33352042808320,33537689687485), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33492778000413,33679861791004)⟩,⟨powerIntervalFromScaled (336766724733741179/250000000000000000:ℚ) (15443366999085,15453096176588), powerIntervalFromScaled (1389188528571233887/1000000000000000000:ℚ) (16152805813131,16164033970423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67204607501/41115955200:ℚ) (29043797671688,29186854244861), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498)⟩,⟨powerIntervalFromScaled (229060596317941179/250000000000000000:ℚ) (8800424880949,8802052333085), powerIntervalFromScaled (952203233820633887/1000000000000000000:ℚ) (9309527698330,9310491581033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (33064682962475,33247404485194), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33214033557607,33398274042028)⟩,⟨powerIntervalFromScaled (329582728587616179/250000000000000000:ℚ) (14965165258955,14973910615476), powerIntervalFromScaled (1361029753673633887/1000000000000000000:ℚ) (15677426897852,15687645495166)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (227/256:ℚ) (7694373151181,7703629461244)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33492778000413,33679861791004), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33633832762395,33822359489642)⟩,⟨powerIntervalFromScaled (338214302331568841/250000000000000000:ℚ) (15540295818074,15550227053460), powerIntervalFromScaled (69758519080862827/50000000000000000:ℚ) (16254365539439,16265812033266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498), powerIntervalFromScaled (337322341379/205579776000:ℚ) (29288048647245,29433444179441)⟩,⟨powerIntervalFromScaled (230039484834243841/250000000000000000:ℚ) (8855418603262,8856976383997), powerIntervalFromScaled (47813942529857827/50000000000000000:ℚ) (9367794158758,9368679487909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33214033557607,33398274042028), powerIntervalFromScaled (47759480657/27410636800:ℚ) (33363747124733,33549513400155)⟩,⟨powerIntervalFromScaled (331245691261418841/250000000000000000:ℚ) (15075438984057,15084409267444), powerIntervalFromScaled (68394288633427827/50000000000000000:ℚ) (15792759164208,15803220792637)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7694373151181,7703629461244), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33633832762395,33822359489642), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33775207199497,33965182896923)⟩,⟨powerIntervalFromScaled (679318336622209271/500000000000000000:ℚ) (15637233024980,15647367213796), powerIntervalFromScaled (1401141523806769811/1000000000000000000:ℚ) (16355942821650,16367608611552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337322341379/205579776000:ℚ) (29288048647245,29433444179441), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123)⟩,⟨powerIntervalFromScaled (462029130864709271/500000000000000000:ℚ) (8910305716038,8911793468294), powerIntervalFromScaled (960339269126769811/1000000000000000000:ℚ) (9425957250084,9426763642715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (33363747124733,33549513400155), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558)⟩,⟨powerIntervalFromScaled (665814054739109271/500000000000000000:ℚ) (15185858719530,15195055401254), powerIntervalFromScaled (1374735503870269811/1000000000000000000:ℚ) (15908250763255,15918956984223)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33775207199497,33965182896923), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34058915519152,34251807290614)⟩,⟨powerIntervalFromScaled (677996777068300697/500000000000000000:ℚ) (15592877263112,15602918477476), powerIntervalFromScaled (710724724253183289/500000000000000000:ℚ) (16702893170695,16715314869420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665)⟩,⟨powerIntervalFromScaled (459765807205200697/500000000000000000:ℚ) (8846614648235,8848183615940), powerIntervalFromScaled (488406138955733289/500000000000000000:ℚ) (9663084307874,9663563547682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33815066936070,34005451660953)⟩,⟨powerIntervalFromScaled (664927606681600697/500000000000000000:ℚ) (15156375313939,15165511430124), powerIntervalFromScaled (698406942770133289/500000000000000000:ℚ) (16282303933826,16293810652429)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34058915519152,34251807290614), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34343903797872,34539735876687)⟩,⟨powerIntervalFromScaled (170926528372102359/125000000000000000:ℚ) (15784784613769,15795229398555), powerIntervalFromScaled (1433403192362275457/1000000000000000000:ℚ) (16908184425717,16921058340294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516)⟩,⟨powerIntervalFromScaled (115896258104977359/125000000000000000:ℚ) (8954173080009,8955604512017), powerIntervalFromScaled (984913137045175457/1000000000000000000:ℚ) (9780374885094,9780689183411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33815066936070,34005451660953), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411)⟩,⟨powerIntervalFromScaled (167878421083577359/125000000000000000:ℚ) (15375858981798,15385447953626), powerIntervalFromScaled (1410555807834675457/1000000000000000000:ℚ) (16516496201502,16528510477727)⟩⟩])

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34343903797872,34539735876687), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34630172871479,34828969556901)⟩,⟨powerIntervalFromScaled (1378787046660232367/1000000000000000000:ℚ) (15976687239871,15987538973340), powerIntervalFromScaled (45166055352299839/31250000000000000:ℚ) (17113516958170,17126846800768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632)⟩,⟨powerIntervalFromScaled (934747097600132367/1000000000000000000:ℚ) (9061270889664,9062563519688), powerIntervalFromScaled (15514888275729607/15625000000000000:ℚ) (9897220523245,9897368484700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34421916027250,34618554904426)⟩,⟨powerIntervalFromScaled (1356173067815532367/1000000000000000000:ℚ) (15595888535178,15605936055700), powerIntervalFromScaled (5563563695414433/3906250000000000:ℚ) (16751301218199,16763829221725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34630172871479,34828969556901), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34917723573139,35119509230187)⟩,⟨powerIntervalFromScaled (1390117845814939121/1000000000000000000:ℚ) (16168570597226,16179832585529), powerIntervalFromScaled (145718100425676107/100000000000000000:ℚ) (17318875664979,17332665072617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30151619748521,30305360340632), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556)⟩,⟨powerIntervalFromScaled (942262533519139121/1000000000000000000:ℚ) (9167893999406,9169046625423), powerIntervalFromScaled (100093122199366107/100000000000000000:ℚ) (10013586781255,10013606483923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34421916027250,34618554904426), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815)⟩,⟨powerIntervalFromScaled (1369292161392039121/1000000000000000000:ℚ) (15816450337176,15826962039978), powerIntervalFromScaled (143796321841956107/100000000000000000:ℚ) (16986704941544,16999752780728)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34917723573139,35119509230187), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35206556733382,35411355792665)⟩,⟨powerIntervalFromScaled (1401404458577631053/1000000000000000000:ℚ) (16360420273447,16372095750882), powerIntervalFromScaled (22953198624295881/15625000000000000:ℚ) (17524245574320,17538498109108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30651168586267,30809789293425)⟩,⟨powerIntervalFromScaled (949716194972431053/1000000000000000000:ℚ) (9274028501502,9275039985298), powerIntervalFromScaled (15763250969233381/15625000000000000:ℚ) (10129329571197,10129518197563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35034588940778,35237592521751)⟩,⟨powerIntervalFromScaled (1382384501415431053/1000000000000000000:ℚ) (16037530881510,16048512340827), powerIntervalFromScaled (5670423378373189/3906250000000000:ℚ) (17222693458449,17236267180421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35206556733382,35411355792665), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35496673180122,35704510137666)⟩,⟨powerIntervalFromScaled (282529344113570717/200000000000000000:ℚ) (16552221985737,16564314115010), powerIntervalFromScaled (9254904478820171/6250000000000000:ℚ) (17729611843469,17744330992846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30651168586267,30809789293425), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995)⟩,⟨powerIntervalFromScaled (191421581171270717/200000000000000000:ℚ) (9379660655601,9380529922307), powerIntervalFromScaled (1588598717725199/1562500000000000:ℚ) (10244582518465,10244941260884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35034588940778,35237592521751), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783)⟩,⟨powerIntervalFromScaled (279089988261490717/200000000000000000:ℚ) (16259116789731,16270573520566), powerIntervalFromScaled (1144740349002287/781250000000000:ℚ) (17459252982403,17473358573162)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35496673180122,35704510137666), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35788073738672,35998973155747)⟩,⟨powerIntervalFromScaled (1423844468863504927/1000000000000000000:ℚ) (16743961578757,16756473451243), powerIntervalFromScaled (1492520842040864937/1000000000000000000:ℚ) (17934959756691,17950148933673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31155146108491,31318728586654)⟩,⟨powerIntervalFromScaled (964437491563504927/1000000000000000000:ℚ) (9484776886180,9485502923814), powerIntervalFromScaled (1024496385131564937/1000000000000000000:ℚ) (10359331450322,10359861434373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35653093731524,35862573203865)⟩,⟨powerIntervalFromScaled (1408488335870004927/1000000000000000000:ℚ) (16481194808540,16493132266778), powerIntervalFromScaled (1478880846852664937/1000000000000000000:ℚ) (17696369850844,17711013235357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35788073738672,35998973155747), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36080759231764,36294745734715)⟩,⟨powerIntervalFromScaled (717498770988143219/500000000000000000:ℚ) (16935625022551,16948559658558), powerIntervalFromScaled (1504212913605637711/1000000000000000000:ℚ) (18140274723220,18155937266641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31155146108491,31318728586654), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437)⟩,⟨powerIntervalFromScaled (485852389479093219/500000000000000000:ℚ) (9589363780072,9589945639074), powerIntervalFromScaled (1032227492177837711/1000000000000000000:ℚ) (10473562354946,10474264639880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35653093731524,35862573203865), powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383)⟩,⟨powerIntervalFromScaled (710749770630743219/500000000000000000:ℚ) (16703751807182,16716175389713), powerIntervalFromScaled (1492467829572437711/1000000000000000000:ℚ) (17934030522637,17949217564943)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36080759231764,36294745734715), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36374730479564,36591828759643)⟩,⟨powerIntervalFromScaled (723052889913770109/500000000000000000:ℚ) (17127198410529,17140558759561), powerIntervalFromScaled (1515860758187750761/1000000000000000000:ℚ) (18345542275281,18361681450045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31663557977098,31832184326045)⟩,⟨powerIntervalFromScaled (489454798175720109/500000000000000000:ℚ) (9693408084076,9693844876838), powerIntervalFromScaled (1039896314827950761/1000000000000000000:ℚ) (10587261379107,10588136958306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183)⟩,⟨powerIntervalFromScaled (717241707486820109/500000000000000000:ℚ) (16926774774944,16939689819780), powerIntervalFromScaled (1506028440641750761/1000000000000000000:ℚ) (18172221575630,18187958078937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36374730479564,36591828759643), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36669988299695,36890223112888)⟩,⟨powerIntervalFromScaled (1457169023725729311/1000000000000000000:ℚ) (17318667957531,17332456898555), powerIntervalFromScaled (763732102082562467/500000000000000000:ℚ) (18550748066187,18567367063512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31663557977098,31832184326045), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856)⟩,⟨powerIntervalFromScaled (986051773479129311/1000000000000000000:ℚ) (9796896702682,9797187603080), powerIntervalFromScaled (523751334480962467/500000000000000000:ℚ) (10700414825930,10701464627360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592)⟩,⟨powerIntervalFromScaled (1447439815809529311/1000000000000000000:ℚ) (17150250818734,17163662605134), powerIntervalFromScaled (759781263617762467/500000000000000000:ℚ) (18410929704284,18427221411081)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36669988299695,36890223112888), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36966533507248,37189929674113)⟩,⟨powerIntervalFromScaled (1468187116343477449/1000000000000000000:ℚ) (17510019997937,17524240339648), powerIntervalFromScaled (1539023081386757823/1000000000000000000:ℚ) (18755877868485,18772979806159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32176409818920,32350162579948)⟩,⟨powerIntervalFromScaled (993131141477777449/1000000000000000000:ℚ) (9899816695839,9899960938760), powerIntervalFromScaled (1055046371970257823/1000000000000000000:ℚ) (10813009152731,10814234039407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446)⟩,⟨powerIntervalFromScaled (1460368603860677449/1000000000000000000:ℚ) (17374167160726,17388080909319), powerIntervalFromScaled (1533069937920057823/1000000000000000000:ℚ) (18650141717389,18666994309544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36966533507248,37189929674113), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37264366914803,37490949320301)⟩,⟨powerIntervalFromScaled (92447493855979011/62500000000000000:ℚ) (17701240983837,17715895464928), powerIntervalFromScaled (775268610574600909/500000000000000000:ℚ) (18960917572165,18978505494792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32176409818920,32350162579948), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106)⟩,⟨powerIntervalFromScaled (62509220803929011/62500000000000000:ℚ) (10002152157699,10002155276836), powerIntervalFromScaled (531263621364850909/500000000000000000:ℚ) (10925030968937,10926431739381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118)⟩,⟨powerIntervalFromScaled (92079352530435261/62500000000000000:ℚ) (17598511136114,17612932009021), powerIntervalFromScaled (773275261315450909/500000000000000000:ℚ) (18889844535866,18907263634739)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37264366914803,37490949320301), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37563489332447,37793282925775)⟩,⟨powerIntervalFromScaled (74504361255880891/50000000000000000:ℚ) (17892317483253,17907408772683), powerIntervalFromScaled (312401291234548001/200000000000000000:ℚ) (19165853182910,19183930062167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32693707226182,32872669379845)⟩,⟨powerIntervalFromScaled (50355039075345891/50000000000000000:ℚ) (10103748684522,10103899810227), powerIntervalFromScaled (213989020315948001/200000000000000000:ℚ) (11036467034069,11038044422779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118), powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536)⟩,⟨powerIntervalFromScaled (74307139414725891/50000000000000000:ℚ) (17823270190902,17838203291865), powerIntervalFromScaled (312000826529768001/200000000000000000:ℚ) (19130025190603,19148016357152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37563489332447,37793282925775), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (750484466622237231/500000000000000000:ℚ) (18083236178425,18098766875692), powerIntervalFromScaled (786715310289364031/500000000000000000:ℚ) (19370670820403,19389239555293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32693707226182,32872669379845), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (506995361308987231/500000000000000000:ℚ) (10204738092653,10205037809862), powerIntervalFromScaled (538649885149614031/500000000000000000:ℚ) (11147304255797,11149058933713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (749493955557937231/500000000000000000:ℚ) (18048431879791,18063882254297), powerIntervalFromScaled (786715310289364031/500000000000000000:ℚ) (19370670820403,19389239555293)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T10Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T10Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T10Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T10Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T10Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T10Pack4Fast.wy smallRowParametersB7T10Pack4Fast.wz smallRowParametersB7T10Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T11Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(6282655273129/8000000000000:ℚ),(3979383273129/8000000000000:ℚ),(3753/31250:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (12240313/401523000:ℚ) (4957913767,5134026998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (566198641870158421/1000000000000000000:ℚ) (4356418276374,4361659611455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (747574441/6424368000:ℚ) (91938284388,93937317679)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (559686231/4282912000:ℚ) (118393518739,120827523327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4957913767,5134026998), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (28469241144178703/62500000000000000:ℚ) (3170448480308,3175722929577), powerIntervalFromScaled (35133614926069299/40000000000000000:ℚ) (8273723886954,8275992993760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (91938284388,93937317679), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (26431839729703703/62500000000000000:ℚ) (2844534085502,2849713610726), powerIntervalFromScaled (34785693443585299/40000000000000000:ℚ) (8154307177392,8156715131609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (118393518739,120827523327), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1184597014881,1196245480246)⟩,⟨powerIntervalFromScaled (25250984685172453/62500000000000000:ℚ) (2660817142093,2665919695260), powerIntervalFromScaled (34679872506181299/40000000000000000:ℚ) (8118095149448,8120544710092)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1045017580248,1055900582966)⟩,⟨powerIntervalFromScaled (385757595461020029/500000000000000000:ℚ) (6845883373068,6849638291477), powerIntervalFromScaled (6831187133287309/7812500000000000:ℚ) (8219447538159,8221780063805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059)⟩,⟨powerIntervalFromScaled (368237801406370029/500000000000000000:ℚ) (6396479627990,6400616909864), powerIntervalFromScaled (26312973698158611/31250000000000000:ℚ) (7778665959111,7781494017371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1184597014881,1196245480246), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1646647415108,1660329146624)⟩,⟨powerIntervalFromScaled (355536167278120029/500000000000000000:ℚ) (6076748819070,6081130511783), powerIntervalFromScaled (25725827041308611/31250000000000000:ℚ) (7526414572812,7529510097517)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1045017580248,1055900582966), powerIntervalFromScaled (497627963/1284873600:ℚ) (1264552102476,1276604245171)⟩,⟨powerIntervalFromScaled (812481715180836277/1000000000000000000:ℚ) (7383342944417,7386584764433), powerIntervalFromScaled (864932569919825311/1000000000000000000:ℚ) (8089875051989,8092356874781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1393641183894,1406296464059), powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192)⟩,⟨powerIntervalFromScaled (776854635078736277/1000000000000000000:ℚ) (6915205475290,6918897542922), powerIntervalFromScaled (830070209555225311/1000000000000000000:ℚ) (7617992745889,7620992560566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1646647415108,1660329146624), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1908764372973,1923320327159)⟩,⟨powerIntervalFromScaled (747810106982036277/1000000000000000000:ℚ) (6540796740624,6544816061753), powerIntervalFromScaled (804769586433825311/1000000000000000000:ℚ) (7281187686647,7284531515689)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1264552102476,1276604245171), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1382854117411,1395461181567)⟩,⟨powerIntervalFromScaled (207114056025506503/250000000000000000:ℚ) (7596364057269,7599386620741), powerIntervalFromScaled (855947840375029533/1000000000000000000:ℚ) (7967407392553,7970027569349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1619295120581,1632875046192), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1739020763856,1753031048184)⟩,⟨powerIntervalFromScaled (198174809360081503/250000000000000000:ℚ) (7122207693410,7125706142615), powerIntervalFromScaled (820473538564529533/1000000000000000000:ℚ) (7489675513367,7492808983111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1908764372973,1923320327159), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2047710066131,2062660653176)⟩,⟨powerIntervalFromScaled (190434069235281503/250000000000000000:ℚ) (6719496477499,6723363365168), powerIntervalFromScaled (791526613325329533/1000000000000000000:ℚ) (7106822022096,7110335164581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1382854117411,1395461181567), powerIntervalFromScaled (674132563/1606092000:ℚ) (1506902845992,1520041706756)⟩,⟨powerIntervalFromScaled (829026733040355743/1000000000000000000:ℚ) (7604007114003,7607021648757), powerIntervalFromScaled (428244197746614671/500000000000000000:ℚ) (7974758832600,7977370780687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1739020763856,1753031048184), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479)⟩,⟨powerIntervalFromScaled (793250982368055743/1000000000000000000:ℚ) (7129450613732,7132942129326), powerIntervalFromScaled (410435865424364671/500000000000000000:ℚ) (7494986061510,7498114062460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2047710066131,2062660653176), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2191955061472,2207269459189)⟩,⟨powerIntervalFromScaled (760303957797055743/1000000000000000000:ℚ) (6701047039081,6704929985614), powerIntervalFromScaled (395001400310614671/500000000000000000:ℚ) (7086844193605,7090376342996)⟩⟩])))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1506902845992,1520041706756), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1636739204606,1650384301001)⟩,⟨powerIntervalFromScaled (25888290057410009/31250000000000000:ℚ) (7595949595863,7598972594392), powerIntervalFromScaled (427930345950779009/500000000000000000:ℚ) (7966222391196,7968843893486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1863382076969,1877799213479), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1992405576831,2007204454926)⟩,⟨powerIntervalFromScaled (1548326692274649/1953125000000000:ℚ) (7122785590016,7126283486395), powerIntervalFromScaled (410106384401929009/500000000000000000:ℚ) (7486198363792,7489335411350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2191955061472,2207269459189), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2341529232124,2357174790273)⟩,⟨powerIntervalFromScaled (23679569778435009/31250000000000000:ℚ) (6668141288464,6672052694572), powerIntervalFromScaled (393677735176779009/500000000000000000:ℚ) (7052178791346,7055743728060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1636739204606,1650384301001), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1772402832512,1786526229055)⟩,⟨powerIntervalFromScaled (51665766564000779/62500000000000000:ℚ) (7572212542328,7575260402862), powerIntervalFromScaled (213516292254792929/250000000000000000:ℚ) (7941820147802,7944468888736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1992405576831,2007204454926), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438)⟩,⟨powerIntervalFromScaled (49448611442857029/62500000000000000:ℚ) (7102247144631,7105764646830), powerIntervalFromScaled (204624632949167929/250000000000000000:ℚ) (7463353113027,7466513609103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2341529232124,2357174790273), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2496461707172,2512403984577)⟩,⟨powerIntervalFromScaled (47129030591988279/62500000000000000:ℚ) (6620864589106,6624816472696), powerIntervalFromScaled (195896541566842929/250000000000000000:ℚ) (7002914364275,7006525472296)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1772402832512,1786526229055), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2061364570642,2076351549354)⟩,⟨powerIntervalFromScaled (404461771457070643/500000000000000000:ℚ) (7336155425740,7339444621376), powerIntervalFromScaled (861126824588079289/1000000000000000000:ℚ) (8037928354970,8040469192552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2126117110473,2141271048438), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798)⟩,⟨powerIntervalFromScaled (387105228084870643/500000000000000000:ℚ) (6880848513670,6884571857196), powerIntervalFromScaled (825755396791979289/1000000000000000000:ℚ) (7560214248240,7563274634789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2496461707172,2512403984577), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2822514602919,2838940006572)⟩,⟨powerIntervalFromScaled (366332348596170643/500000000000000000:ℚ) (6348185783053,6352361492830), powerIntervalFromScaled (788720937122079289/1000000000000000000:ℚ) (7070052166948,7073600229306)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2061364570642,2076351549354), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2374082667768,2389794379646)⟩,⟨powerIntervalFromScaled (798342644099878597/1000000000000000000:ℚ) (7196399847935,7199826771159), powerIntervalFromScaled (850561210164064339/1000000000000000000:ℚ) (7894267301278,7896968810692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2407704533508,2423482416798), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913)⟩,⟨powerIntervalFromScaled (764860477873178597/1000000000000000000:ℚ) (6759794200052,6763625757140), powerIntervalFromScaled (815927213877464339/1000000000000000000:ℚ) (7429127066653,7432322503304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2822514602919,2838940006572), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3170333339863,3187083466486)⟩,⟨powerIntervalFromScaled (718613735415878597/1000000000000000000:ℚ) (6171126008595,6175438031303), powerIntervalFromScaled (774446206936364339/1000000000000000000:ℚ) (6883909533018,6887630100077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2374082667768,2389794379646), powerIntervalFromScaled (882523/1606092:ℚ) (2710835959803,2727116442621)⟩,⟨powerIntervalFromScaled (783079741193524383/1000000000000000000:ℚ) (6996303745717,6999921011251), powerIntervalFromScaled (417682863335535033/500000000000000000:ℚ) (7689092946595,7692017354763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2708339037599,2724616041913), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815)⟩,⟨powerIntervalFromScaled (751306744074124383/1000000000000000000:ℚ) (6585522391385,6589504215718), powerIntervalFromScaled (400970044843985033/500000000000000000:ℚ) (7243820775189,7247201401627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3170333339863,3187083466486), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3540127852834,3557031141543)⟩,⟨powerIntervalFromScaled (700088271301324383/1000000000000000000:ℚ) (5940112170648,5944590965133), powerIntervalFromScaled (377870329730785033/500000000000000000:ℚ) (6642374870673,6646308397844)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2710835959803,2727116442621), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (110178777192223149/250000000000000000:ℚ) (3021171805137,3026409115681), powerIntervalFromScaled (428303202009962769/500000000000000000:ℚ) (7976364009047,7978974159105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3028206645051,3044846413815), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (110178777192223149/250000000000000000:ℚ) (3021171805137,3026409115681), powerIntervalFromScaled (412434667747562769/500000000000000000:ℚ) (7548366424958,7551439153423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3540127852834,3557031141543), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (84933450400098149/250000000000000000:ℚ) (2065730542747,2070450228915), powerIntervalFromScaled (386838607358412769/500000000000000000:ℚ) (6873926420199,6877656035079)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (374159615570329971/500000000000000000:ℚ) (6547302989489,6551316883364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (374159615570329971/500000000000000000:ℚ) (6547302989489,6551316883364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4082821391871/5000000000000:ℚ) (7437602217029,7440789022788)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22655953002131,22741500694218)⟩,⟨powerIntervalFromScaled (316303180143318643/1000000000000000000:ℚ) (1860957841229,1865491454943), powerIntervalFromScaled (35904249358009299/40000000000000000:ℚ) (8540168525786,8542118905844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569)⟩,⟨powerIntervalFromScaled (147518178328718643/1000000000000000000:ℚ) (610695967895,613171593906), powerIntervalFromScaled (26449617807413299/40000000000000000:ℚ) (5464818309408,5469598767852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23386298452949,23478036374961)⟩,⟨powerIntervalFromScaled (403966756756918643/1000000000000000000:ℚ) (2660345747824,2665448080395), powerIntervalFromScaled (38850392080981299/40000000000000000:ℚ) (9582949518708,9583540267744)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22655953002131,22741500694218), powerIntervalFromScaled (978180511/642436800:ℚ) (24901026614896,25005937331192)⟩,⟨powerIntervalFromScaled (63778844261819933/100000000000000000:ℚ) (5184010619218,5188941516802), powerIntervalFromScaled (968133872650955381/1000000000000000000:ℚ) (9537928003399,9538580976486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20311408975409,20377842806569), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667)⟩,⟨powerIntervalFromScaled (40333403994599933/100000000000000000:ℚ) (2654260972423,2659360446670), powerIntervalFromScaled (694854625398455381/1000000000000000000:ℚ) (5875353790479,5879877024800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23386298452949,23478036374961), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25540349242228,25650949928122)⟩,⟨powerIntervalFromScaled (71082298769999933/100000000000000000:ℚ) (6073636200996,6078020155546), powerIntervalFromScaled (1032635132343955381/1000000000000000000:ℚ) (10479596363609,10480307800430)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24901026614896,25005937331192), powerIntervalFromScaled (79676453/50190375:ℚ) (27260870952634,27387148864132)⟩,⟨powerIntervalFromScaled (47397685279809953/62500000000000000:ℚ) (6676071013708,6679975582971), powerIntervalFromScaled (278194606901128077/250000000000000000:ℚ) (11686839810803,11689480060419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22191477248874,22273144858667), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974)⟩,⟨powerIntervalFromScaled (30463001742172453/62500000000000000:ℚ) (3499970783048,3505291838206), powerIntervalFromScaled (200015882722178077/250000000000000000:ℚ) (7219072031711,7222476876385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25540349242228,25650949928122), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27797062890512,27928331295648)⟩,⟨powerIntervalFromScaled (51393451700634953/62500000000000000:ℚ) (7513980430099,7517088826190), powerIntervalFromScaled (291724167689028077/250000000000000000:ℚ) (12525100187895,12529187485828)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27260870952634,27387148864132), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29736303205442,29886015844036)⟩,⟨powerIntervalFromScaled (175953055659315993/200000000000000000:ℚ) (8293338778903,8295584840044), powerIntervalFromScaled (1258597132886458421/1000000000000000000:ℚ) (13986412822123,13993214549401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24161574984754,24259999896974), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627)⟩,⟨powerIntervalFromScaled (113967136301715993/200000000000000000:ℚ) (4397358470084,4402589470204), powerIntervalFromScaled (903901175845558421/1000000000000000000:ℚ) (8627802431269,8629645337486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27797062890512,27928331295648), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30157122789071,30310916932004)⟩,⟨powerIntervalFromScaled (186676894416875993/200000000000000000:ℚ) (9041981206356,9043298972092), powerIntervalFromScaled (1301087241683258421/1000000000000000000:ℚ) (14680490118729,14688660295527)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29736303205442,29886015844036), powerIntervalFromScaled (2164751459/1284873600:ℚ) (31017612658848,31179837299459)⟩,⟨powerIntervalFromScaled (1065977960826888219/1000000000000000000:ℚ) (10976825737374,10978308394670), powerIntervalFromScaled (254630505486521847/200000000000000000:ℚ) (14222984230407,14230246887412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26222304209249,26339056273627), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383)⟩,⟨powerIntervalFromScaled (714578061207588219/1000000000000000000:ℚ) (6120564313848,6124913923208), powerIntervalFromScaled (179300900125001847/200000000000000000:ℚ) (8524859987446,8526829008856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30157122789071,30310916932004), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31376115255601,31541885225064)⟩,⟨powerIntervalFromScaled (1108059919189788219/1000000000000000000:ℚ) (11614622576301,11617142158209), powerIntervalFromScaled (261871463998621847/200000000000000000:ℚ) (14816805964540,14825250573711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (31017612658848,31179837299459), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32328113285534,32503389777370)⟩,⟨powerIntervalFromScaled (1130062019813033433/1000000000000000000:ℚ) (11952565231901,11955655028366), powerIntervalFromScaled (1344010641486580667/1000000000000000000:ℚ) (15392282723083,15401905765412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27286838554468,27413357031383), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297)⟩,⟨powerIntervalFromScaled (756984609375033433/1000000000000000000:ℚ) (6658352695231,6662272522057), powerIntervalFromScaled (944765884579280667/1000000000000000000:ℚ) (9203496835345,9204602312081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31376115255601,31541885225064), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32621190947752,32799420523388)⟩,⟨powerIntervalFromScaled (1165912279488333433/1000000000000000000:ℚ) (12509690170252,12513750114520), powerIntervalFromScaled (1373613716088380667/1000000000000000000:ℚ) (15889318466179,15899984507926)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32328113285534,32503389777370), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33667899879024,33856775513265)⟩,⟨powerIntervalFromScaled (149291500451877359/125000000000000000:ℚ) (12956972659479,12961837628671), powerIntervalFromScaled (44222017825910359/31250000000000000:ℚ) (16594248360862,16606432216664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28374248030173,28510942208297), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487)⟩,⟨powerIntervalFromScaled (99868184759864859/125000000000000000:ℚ) (7204339450341,7207758653580), powerIntervalFromScaled (31019242489104109/31250000000000000:ℚ) (9892312619492,9892467607916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32621190947752,32799420523388), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33892429509122,34083608727237)⟩,⟨powerIntervalFromScaled (152954971229602359/125000000000000000:ℚ) (13423372731434,13429101000856), powerIntervalFromScaled (44930871619572859/31250000000000000:ℚ) (16983683823875,16996724961453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33667899879024,33856775513265), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35037065757960,35240095170991)⟩,⟨powerIntervalFromScaled (251756207026410717/200000000000000000:ℚ) (13989394026961,13996201526801), powerIntervalFromScaled (46450822896331089/31250000000000000:ℚ) (17828230828933,17843175281862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29484602776063,29631887405487), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560)⟩,⟨powerIntervalFromScaled (168090264967190717/200000000000000000:ℚ) (7757570484486,7760421369118), powerIntervalFromScaled (16250680127179607/15625000000000000:ℚ) (10589447757894,10590326686888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33892429509122,34083608727237), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35189909416840,35394534493816)⟩,⟨powerIntervalFromScaled (256246799628370717/200000000000000000:ℚ) (14354871360514,14362393469691), powerIntervalFromScaled (23466722890079607/15625000000000000:ℚ) (18099078526005,18114645817115)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35037065757960,35240095170991), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36435702815767,36653447895380)⟩,⟨powerIntervalFromScaled (1323402551565329311/1000000000000000000:ℚ) (15049219309999,15058136006286), powerIntervalFromScaled (1557968316004164937/1000000000000000000:ℚ) (19093619519613,19111523691293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30617971900348,30776267125560), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423)⟩,⟨powerIntervalFromScaled (881493165804129311/1000000000000000000:ℚ) (8317144097854,8319362099915), powerIntervalFromScaled (1087039007208464937/1000000000000000000:ℚ) (11294612467222,11296605244443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35189909416840,35394534493816), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36513708018577,36732281276506)⟩,⟨powerIntervalFromScaled (1338686917453329311/1000000000000000000:ℚ) (15303425760041,15312864775876), powerIntervalFromScaled (1565851654116764937/1000000000000000000:ℚ) (19234715192058,19252957085636)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36435702815767,36653447895380), powerIntervalFromScaled (23523028523/12848736000:ℚ) (37146101375383,37371417237326)⟩,⟨powerIntervalFromScaled (89129802034222761/62500000000000000:ℚ) (16782269390124,16794865506818), powerIntervalFromScaled (1557171837708057823/1000000000000000000:ℚ) (19079382362279,19097252540312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31774423512610,31944154807423), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016)⟩,⟨powerIntervalFromScaled (59996806389491511/62500000000000000:ℚ) (9420360542648,9421174553500), powerIntervalFromScaled (1073723794077057823/1000000000000000000:ℚ) (11093369642190,11095037848429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36513708018577,36732281276506), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37185500700722,37411238308132)⟩,⟨powerIntervalFromScaled (89617334551785261/62500000000000000:ℚ) (16916343812550,16929235775727), powerIntervalFromScaled (1561153944788657823/1000000000000000000:ℚ) (19150596441947,19168636810001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (37146101375383,37371417237326), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (729615068769037231/500000000000000000:ℚ) (17354413178796,17368282474735), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32361326270642,32536936801016), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (490376313531987231/500000000000000000:ℚ) (9720080005831,9720479350069), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37185500700722,37411238308132), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (731585035035987231/500000000000000000:ℚ) (17422806593045,17436829934581), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T11Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T11Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (461763727/1070728000:ℚ) (1598580929520,1612082342739)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (4253796047/12848736000:ℚ) (898291812451,908276920286)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1598580929520,1612082342739), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2530296856659,2546297956463)⟩,⟨powerIntervalFromScaled (16813156708816203/62500000000000000:ℚ) (1468892769625,1472975427959), powerIntervalFromScaled (563062046579755381/1000000000000000000:ℚ) (4321208480742,4326458259194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (815781144804,825213728831), powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571)⟩,⟨powerIntervalFromScaled (23318269264391203/62500000000000000:ℚ) (2368626676355,2373568404604), powerIntervalFromScaled (641342025051355381/1000000000000000000:ℚ) (5226259168097,5231168809077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (898291812451,908276920286), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1664642250652,1678389816376)⟩,⟨powerIntervalFromScaled (22237582584359953/62500000000000000:ℚ) (2209992309571,2214825236140), powerIntervalFromScaled (633090958286655381/1000000000000000000:ℚ) (5128328536263,5133286687936)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2530296856659,2546297956463), powerIntervalFromScaled (499341369/856582400:ℚ) (3083684328925,3100370741250)⟩,⟨powerIntervalFromScaled (410976154607518643/1000000000000000000:ℚ) (2728047544631,2733180331259), powerIntervalFromScaled (34559752201683373/62500000000000000:ℚ) (4208378985740,4213653007821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1492400751312,1505479947571), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1914355269363,1928927979372)⟩,⟨powerIntervalFromScaled (528120430795318643/1000000000000000000:ℚ) (3935139598175,3940453957642), powerIntervalFromScaled (41046602860102123/62500000000000000:ℚ) (5410637613231,5415448757195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1664642250652,1678389816376), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2144574150602,2159774005328)⟩,⟨powerIntervalFromScaled (505035828199718643/1000000000000000000:ℚ) (3686415670808,3691742913007), powerIntervalFromScaled (39970093489227123/62500000000000000:ℚ) (5204601378333,5209521978003)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3083684328925,3100370741250), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (108190982939505219/250000000000000000:ℚ) (2941879074568,2947092348413), powerIntervalFromScaled (22818709265437299/40000000000000000:ℚ) (4404485428731,4409714573222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1914355269363,1928927979372), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (140796762748005219/250000000000000000:ℚ) (4322609990256,4327859440534), powerIntervalFromScaled (27496025503685299/40000000000000000:ℚ) (5783509662296,5788094151004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2144574150602,2159774005328), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458)⟩,⟨powerIntervalFromScaled (133353657258230219/250000000000000000:ℚ) (3992899585561,3998207644243), powerIntervalFromScaled (26575149978729299/40000000000000000:ℚ) (5502748512049,5507507025758)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4025929636009,4042767079984)⟩,⟨powerIntervalFromScaled (236414270610120029/500000000000000000:ℚ) (3348093266016,3353398689076), powerIntervalFromScaled (541822828445537229/1000000000000000000:ℚ) (4085177141066,4090472632185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2655180948401,2671381372481)⟩,⟨powerIntervalFromScaled (304983555985270029/500000000000000000:ℚ) (4857013220489,4862091478307), powerIntervalFromScaled (672129643115737229/1000000000000000000:ℚ) (5596781161129,5601483646588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2989349168715,3005953493738)⟩,⟨powerIntervalFromScaled (288254949922420029/500000000000000000:ℚ) (4472799948091,4478010463201), powerIntervalFromScaled (642407408734337229/1000000000000000000:ℚ) (5238946577737,5243849738648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4025929636009,4042767079984), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4370368572964,4386994240502)⟩,⟨powerIntervalFromScaled (471153244354951899/1000000000000000000:ℚ) (3330777957163,3336080973157), powerIntervalFromScaled (16846662600283611/31250000000000000:ℚ) (4055147422018,4060447337344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2655180948401,2671381372481), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382)⟩,⟨powerIntervalFromScaled (615055552666951899/1000000000000000000:ℚ) (4916316655153,4921370491310), powerIntervalFromScaled (21130252249058611/31250000000000000:ℚ) (5645973494894,5650645756947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2989349168715,3005953493738), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3304863739213,3321691351051)⟩,⟨powerIntervalFromScaled (577683533300051899/1000000000000000000:ℚ) (4486107810609,4491314520277), powerIntervalFromScaled (20085976560577361/31250000000000000:ℚ) (5243043374580,5247944433563)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4370368572964,4386994240502), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4548339541639,4564806369359)⟩,⟨powerIntervalFromScaled (483661502762036277/1000000000000000000:ℚ) (3460739818752,3466057766705), powerIntervalFromScaled (259413272297491929/500000000000000000:ℚ) (3834387559091,3839709962128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2931423983441,2947971157382), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3075109167069,3091788671205)⟩,⟨powerIntervalFromScaled (630963272577436277/1000000000000000000:ℚ) (5103170305712,5108140485070), powerIntervalFromScaled (331360501773641929/500000000000000000:ℚ) (5482702335216,5487472494033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3304863739213,3321691351051), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3469063416877,3485951634890)⟩,⟨powerIntervalFromScaled (591546976208936277/1000000000000000000:ℚ) (4644245352800,4649402517237), powerIntervalFromScaled (312688513985041929/500000000000000000:ℚ) (5037303411831,5042304229011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4548339541639,4564806369359), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4730161804941,4746433400322)⟩,⟨powerIntervalFromScaled (239865350606335021/500000000000000000:ℚ) (3419729527776,3425043539421), powerIntervalFromScaled (514600373780725311/1000000000000000000:ℚ) (3788846480436,3794171268125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3075109167069,3091788671205), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162)⟩,⟨powerIntervalFromScaled (315221700864335021/500000000000000000:ℚ) (5097029172665,5102002260779), powerIntervalFromScaled (661923411237725311/1000000000000000000:ℚ) (5473065732748,5477841451900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3469063416877,3485951634890), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3637581136310,3654494475864)⟩,⟨powerIntervalFromScaled (294462296829235021/500000000000000000:ℚ) (4614200000548,4619367185952), powerIntervalFromScaled (622527986256925311/1000000000000000000:ℚ) (5003814731972,5008830649650)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4730161804941,4746433400322), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4915847848191,4931887012614)⟩,⟨powerIntervalFromScaled (118703410249331503/250000000000000000:ℚ) (3368647217786,3373955329955), powerIntervalFromScaled (509386870128529533/1000000000000000000:ℚ) (3732903026688,3738229658578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3222523157816,3239306395162), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880)⟩,⟨powerIntervalFromScaled (157237138917681503/250000000000000000:ℚ) (5079383851104,5084365237356), powerIntervalFromScaled (660150734841029533/1000000000000000000:ℚ) (5451667213960,5456455192290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3637581136310,3654494475864), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3810433843784,3827335745546)⟩,⟨powerIntervalFromScaled (146317191926031503/250000000000000000:ℚ) (4572417017806,4577597668156), powerIntervalFromScaled (618644936991629533/1000000000000000000:ℚ) (4958285592653,4963321519648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4915847848191,4931887012614), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5105409975572,5121178713964)⟩,⟨powerIntervalFromScaled (468913032319555743/1000000000000000000:ℚ) (3307668183877,3312967784212), powerIntervalFromScaled (251594511207614671/500000000000000000:ℚ) (3666739682870,3672066928493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3373680400894,3390537865880), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271)⟩,⟨powerIntervalFromScaled (626481265388855743/1000000000000000000:ℚ) (5050301957782,5055296826870), powerIntervalFromScaled (328702883572464671/500000000000000000:ℚ) (5418584099313,5423390791658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3810433843784,3827335745546), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3987638189028,4004491034414)⟩,⟨powerIntervalFromScaled (580581800274555743/1000000000000000000:ℚ) (4519024711412,4524221763373), powerIntervalFromScaled (306865211427964671/500000000000000000:ℚ) (4900851021286,4905911326567)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5105409975572,5121178713964), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5298860315855,5314319846057)⟩,⟨powerIntervalFromScaled (14438491479110009/31250000000000000:ℚ) (3236999813896,3242287512437), powerIntervalFromScaled (248004989471779009/500000000000000000:ℚ) (3590570146848,3595895957682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3528595091927,3545496383271), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467)⟩,⟨powerIntervalFromScaled (19470131562203759/31250000000000000:ℚ) (5009877386158,5014890594072), powerIntervalFromScaled (326845733654029009/500000000000000000:ℚ) (5373919599488,5378751093298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3987638189028,4004491034414), powerIntervalFromScaled (137623675727/205579776000:ℚ) (4169210536504,4185975662601)⟩,⟨powerIntervalFromScaled (17964567052410009/31250000000000000:ℚ) (4454182354536,4459398097271), powerIntervalFromScaled (303893578798979009/500000000000000000:ℚ) (4831676418969,4836764792109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5298860315855,5314319846057), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5496210827858,5511321589730)⟩,⟨powerIntervalFromScaled (28385795559782029/62500000000000000:ℚ) (3156882407689,3162153909457), powerIntervalFromScaled (121963264473567929/250000000000000000:ℚ) (3504640084569,3509961467031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3687281186329,3704195019467), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256)⟩,⟨powerIntervalFromScaled (38665014075244529/62500000000000000:ℚ) (4958230426264,4963266377138), powerIntervalFromScaled (162252742711717929/250000000000000000:ℚ) (5317802943367,5322664836266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137623675727/205579776000:ℚ) (4169210536504,4185975662601), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4355166976038,4371804690019)⟩,⟨powerIntervalFromScaled (35507776182975779/62500000000000000:ℚ) (4378080662797,4383316598425), powerIntervalFromScaled (150204508957342929/250000000000000000:ℚ) (4750958011092,4756077323433)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5496210827858,5511321589730), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5902659383470,5916950860356)⟩,⟨powerIntervalFromScaled (212431805906970643/500000000000000000:ℚ) (2863755651425,2868942217552), powerIntervalFromScaled (488746025053479289/1000000000000000000:ℚ) (3514015110409,3519337122860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3849752408138,3866646627256), powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300)⟩,⟨powerIntervalFromScaled (298136392959770643/500000000000000000:ℚ) (4698545277857,4703683619710), powerIntervalFromScaled (653391867025479289/1000000000000000000:ℚ) (5370321988292,5375155456493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4355166976038,4371804690019), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4740295176989,4756554937868)⟩,⟨powerIntervalFromScaled (270451602031370643/500000000000000000:ℚ) (4075052172773,4080349191386), powerIntervalFromScaled (602850410235479289/1000000000000000000:ℚ) (4774453237624,4779563747482)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5902659383470,5916950860356), powerIntervalFromScaled (536919011/642436800:ℚ) (6762867046265,6775011954171)⟩,⟨powerIntervalFromScaled (359820886647378597/1000000000000000000:ℚ) (2246559244796,2251418672175), powerIntervalFromScaled (241254027550435033/500000000000000000:ℚ) (3448689846750,3454006711445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4186104022899,4202859119300), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (545235810866078597/1000000000000000000:ℚ) (4122822924609,4128112418585), powerIntervalFromScaled (327081795578985033/500000000000000000:ℚ) (5379590422259,5384418796817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4740295176989,4756554937868), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5563840386800,5578824105433)⟩,⟨powerIntervalFromScaled (479439671521178597/1000000000000000000:ℚ) (3416699334323,3422013026986), powerIntervalFromScaled (299372237874485033/500000000000000000:ℚ) (4727024375535,4732152481795)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6762867046265,6775011954171), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225701647686862769/500000000000000000:ℚ) (3128801150644,3134066282683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (318604559051662769/500000000000000000:ℚ) (5177133290974,5182067601739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5563840386800,5578824105433), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (285652980660112769/500000000000000000:ℚ) (4413942869543,4419169525869)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2356527034761/5000000000000:ℚ) (3332349489245,3337652729069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14781041840804,14807682615035)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (706156523007/2000000000000:ℚ) (2185327808481,2190142366250)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522), powerIntervalFromScaled (574496653/428291200:ℚ) (18913849248473,18969479158867)⟩,⟨powerIntervalFromScaled (5213125426706567/15625000000000000:ℚ) (2011827122028,2016500803900), powerIntervalFromScaled (357170954667285033/500000000000000000:ℚ) (6117609707431,6121961494562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15584268147494,15616164242109)⟩,⟨powerIntervalFromScaled (973312420697509/31250000000000000:ℚ) (62967661341,63431116491), powerIntervalFromScaled (189505208829385033/500000000000000000:ℚ) (2423712871122,2428688727843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14781041840804,14807682615035), powerIntervalFromScaled (15788353/12092928:ℚ) (17836006947754,17883630429220)⟩,⟨powerIntervalFromScaled (3377935875275317/15625000000000000:ℚ) (1067338203687,1070799481917), powerIntervalFromScaled (302878518184935033/500000000000000000:ℚ) (4808118699367,4813216305163)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18913849248473,18969479158867), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20495112049944,20562999904368)⟩,⟨powerIntervalFromScaled (576147064545236277/1000000000000000000:ℚ) (4468688273137,4473899952424), powerIntervalFromScaled (397846898835564671/500000000000000000:ℚ) (7161546064978,7165006727894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15584268147494,15616164242109), powerIntervalFromScaled (5471091013/4282912000:ℚ) (17011652025320,17053355220680)⟩,⟨powerIntervalFromScaled (243188954447336277/1000000000000000000:ℚ) (1267560389159,1271354634386), powerIntervalFromScaled (222364664651164671/500000000000000000:ℚ) (3061455311157,3066703674202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17836006947754,17883630429220), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19480012047746,19539962849566)⟩,⟨powerIntervalFromScaled (468362834473336277/1000000000000000000:ℚ) (3302000174081,3307298901054), powerIntervalFromScaled (346695046095464671/500000000000000000:ℚ) (5857272568424,5861808026973)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20495112049944,20562999904368), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875)⟩,⟨powerIntervalFromScaled (335618227106520029/500000000000000000:ℚ) (5585919528951,5590628603636), powerIntervalFromScaled (28404303606171111/31250000000000000:ℚ) (8698120620987,8699876358371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (17011652025320,17053355220680), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (161445225875320029/500000000000000000:ℚ) (1917844363516,1922432797532), powerIntervalFromScaled (8472394192077743/15625000000000000:ℚ) (4089698157563,4094992954893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19480012047746,19539962849566), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782)⟩,⟨powerIntervalFromScaled (284863226996620029/500000000000000000:ℚ) (4396127196304,4401358515316), powerIntervalFromScaled (12717255812315243/15625000000000000:ℚ) (7402236524048,7405459252789)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875), powerIntervalFromScaled (443741869/302323200:ℚ) (22995872041634,23084287403510)⟩,⟨powerIntervalFromScaled (100124511106945121/125000000000000000:ℚ) (7231367607333,7234760435301), powerIntervalFromScaled (37275396195177299/40000000000000000:ℚ) (9020767935050,9022113274392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19279737694550,19338151174688)⟩,⟨powerIntervalFromScaled (54645337728082621/125000000000000000:ℚ) (2985663397584,2990890321385), powerIntervalFromScaled (22290851279889299/40000000000000000:ℚ) (4256441727262,4261705950469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22093198178500,22174050555166)⟩,⟨powerIntervalFromScaled (88341905592220121/125000000000000000:ℚ) (6022680359497,6027101013125), powerIntervalFromScaled (33634448801801299/40000000000000000:ℚ) (7763098055511,7765942967040)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22995872041634,23084287403510), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23864031053144,23959875681936)⟩,⟨powerIntervalFromScaled (212084154710530219/250000000000000000:ℚ) (7864123772062,7866858516911), powerIntervalFromScaled (246070617916835657/250000000000000000:ℚ) (9771227604495,9771554839695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19279737694550,19338151174688), powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267)⟩,⟨powerIntervalFromScaled (119180796033430219/250000000000000000:ℚ) (3388456252338,3393766784391), powerIntervalFromScaled (150433535750110657/250000000000000000:ℚ) (4761544124777,4766659491786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22093198178500,22174050555166), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23003767913183,23092250166096)⟩,⟨powerIntervalFromScaled (189517308132180219/250000000000000000:ℚ) (6672293937189,6676201764669), powerIntervalFromScaled (224379980020835657/250000000000000000:ℚ) (8538968885449,8540920727754)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23864031053144,23959875681936), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24304621456459,24404292934833)⟩,⟨powerIntervalFromScaled (915331578818201043/1000000000000000000:ℚ) (8787648160693,8789291728636), powerIntervalFromScaled (61939688398508373/62500000000000000:ℚ) (9869307809330,9869495688329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20069858696239,20134392395267), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20471342111737,20539041393125)⟩,⟨powerIntervalFromScaled (535914343127701043/1000000000000000000:ℚ) (4020263714612,4025568365143), powerIntervalFromScaled (37781866262833373/62500000000000000:ℚ) (4793664371831,4798767559920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23003767913183,23092250166096), powerIntervalFromScaled (304574729267/205579776000:ℚ) (23466496111488,23558920289108)⟩,⟨powerIntervalFromScaled (829305264822101043/1000000000000000000:ℚ) (7607739459871,7610750069912), powerIntervalFromScaled (56656109362727123/62500000000000000:ℚ) (8664032293321,8665830390778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24304621456459,24404292934833), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24749560777315,24853134557639)⟩,⟨powerIntervalFromScaled (938932859955392849/1000000000000000000:ℚ) (9120606661261,9121821601431), powerIntervalFromScaled (1016118394552484221/1000000000000000000:ℚ) (10235988238902,10236334230771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20471342111737,20539041393125), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20877116357872,20948052214732)⟩,⟨powerIntervalFromScaled (555604925483192849/1000000000000000000:ℚ) (4237861629570,4243129734412), powerIntervalFromScaled (625610160261784221/1000000000000000000:ℚ) (5040046851711,5045046417536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304574729267/205579776000:ℚ) (23466496111488,23558920289108), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23934196886723,24030648443639)⟩,⟨powerIntervalFromScaled (855120325458292849/1000000000000000000:ℚ) (7956157501625,7958790251810), powerIntervalFromScaled (933869783152484221/1000000000000000000:ℚ) (9048849909938,9050158732118)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24749560777315,24853134557639), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25198855200856,25306407213230)⟩,⟨powerIntervalFromScaled (24058233022698621/25000000000000000:ℚ) (9454505002454,9455272461317), powerIntervalFromScaled (520501591770147303/500000000000000000:ℚ) (10603703821330,10604604608385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20877116357872,20948052214732), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21287188037601,21361431967450)⟩,⟨powerIntervalFromScaled (14377121974091121/25000000000000000:ℚ) (4456658372193,4461873426168), powerIntervalFromScaled (323252829481147303/500000000000000000:ℚ) (5287842046719,5292719819679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23934196886723,24030648443639), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24406877932656,24507442916401)⟩,⟨powerIntervalFromScaled (22019823296218621/25000000000000000:ℚ) (8307494294542,8309723682609), powerIntervalFromScaled (480553376928697303/500000000000000000:ℚ) (9436963769486,9437755166072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25198855200856,25306407213230), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25652510869634,25764117519152)⟩,⟨powerIntervalFromScaled (985518748818118643/1000000000000000000:ℚ) (9789161324705,9789463184831), powerIntervalFromScaled (532843477535980901/500000000000000000:ℚ) (10972454810375,10973930543565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21287188037601,21361431967450), powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353)⟩,⟨powerIntervalFromScaled (594352032492618643/1000000000000000000:ℚ) (4676451655771,4681597766312), powerIntervalFromScaled (333596986896030901/500000000000000000:ℚ) (5536844239688,5541582704335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24406877932656,24507442916401), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24884546885453,24989311932814)⟩,⟨powerIntervalFromScaled (906321021998118643/1000000000000000000:ℚ) (8661564900850,8663366056915), powerIntervalFromScaled (494103198219080901/500000000000000000:ℚ) (9828184726936,9828431207502)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25652510869634,25764117519152), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26110533884249,26226272048297)⟩,⟨powerIntervalFromScaled (1008498986210921219/1000000000000000000:ℚ) (10124217335585,10124398460093), powerIntervalFromScaled (1090167344361455381/1000000000000000000:ℚ) (11342058160936,11344128221763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21701563704716,21779187706353), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22120249864645,22201326435079)⟩,⟨powerIntervalFromScaled (613404269719121219/1000000000000000000:ℚ) (4897046835226,4902108720952), powerIntervalFromScaled (687672783039655381/1000000000000000000:ℚ) (5786854859690,5791437154166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24884546885453,24989311932814), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25367211324629,25476263658005)⟩,⟨powerIntervalFromScaled (931702587792821219/1000000000000000000:ℚ) (9018189901555,9019538586988), powerIntervalFromScaled (1015166505332255381/1000000000000000000:ℚ) (10222003667473,10222328934096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26110533884249,26226272048297), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26572930303975,26692877329568)⟩,⟨powerIntervalFromScaled (1031267928355708547/1000000000000000000:ℚ) (10459362926269,10460043694592), powerIntervalFromScaled (278610511280949857/250000000000000000:ℚ) (11712335182965,11715018187693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22120249864645,22201326435079), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647)⟩,⟨powerIntervalFromScaled (632239526395308547/1000000000000000000:ℚ) (5118256331705,5123219320189), powerIntervalFromScaled (176984955707924857/250000000000000000:ℚ) (6037681974873,6042091888652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25367211324629,25476263658005), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25854878773959,25968306197778)⟩,⟨powerIntervalFromScaled (956935672393708547/1000000000000000000:ℚ) (9377195040532,9378067646472), powerIntervalFromScaled (260496232986199857/250000000000000000:ℚ) (10618294324673,10619217511371)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26572930303975,26692877329568), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26805770423130,26927851030664)⟩,⟨powerIntervalFromScaled (532873523028781099/500000000000000000:ℚ) (10973357336374,10974834499073), powerIntervalFromScaled (278724981254724547/250000000000000000:ℚ) (11719355377150,11722050168724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22543252975228,22627855106647), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22756375392267,22842767830175)⟩,⟨powerIntervalFromScaled (331389656591431099/500000000000000000:ℚ) (5483407048719,5488176799953), powerIntervalFromScaled (176597901242499547/250000000000000000:ℚ) (6018402885814,6022826591847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25854878773959,25968306197778), powerIntervalFromScaled (639757151683/411159552000:ℚ) (26100590963593,26216239040209)⟩,⟨powerIntervalFromScaled (496970946527981099/500000000000000000:ℚ) (9911625055047,9911752372284), powerIntervalFromScaled (260934681493349547/250000000000000000:ℚ) (10644374475886,10645337773839)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26805770423130,26927851030664), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27039706147377,27163939848527)⟩,⟨powerIntervalFromScaled (53855376636386631/50000000000000000:ℚ) (11144402743537,11146152759892), powerIntervalFromScaled (281685761981986393/250000000000000000:ℚ) (11901392307056,11904394857933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22756375392267,22842767830175), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22970579447483,23058780624270)⟩,⟨powerIntervalFromScaled (33608401482071631/50000000000000000:ℚ) (5597248109996,5601950311496), powerIntervalFromScaled (179056781375561393/250000000000000000:ℚ) (6141209066234,6145543401332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (639757151683/411159552000:ℚ) (26100590963593,26216239040209), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26347556702381,26465447599563)⟩,⟨powerIntervalFromScaled (50329479338701631/50000000000000000:ℚ) (10096268435931,10096408613611), powerIntervalFromScaled (264223455757886393/250000000000000000:ℚ) (10840639918579,10841908032077)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27039706147377,27163939848527), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27274738222771,27401144587182)⟩,⟨powerIntervalFromScaled (136051781813070561/125000000000000000:ℚ) (11315462349303,11317489053037), powerIntervalFromScaled (142316660740113953/125000000000000000:ℚ) (12083490310711,12086804768112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22970579447483,23058780624270), powerIntervalFromScaled (151445394359/102789888000:ℚ) (23185865935059,23275894344180)⟩,⟨powerIntervalFromScaled (85187698064395561/125000000000000000:ℚ) (5711149016369,5715780281319), powerIntervalFromScaled (90751032702588953/125000000000000000:ℚ) (6264109396740,6268350737102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26347556702381,26465447599563), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26595776915513,26715932872798)⟩,⟨powerIntervalFromScaled (127399913750620561/125000000000000000:ℚ) (10281292350674,10281705673823), powerIntervalFromScaled (133751514310313953/125000000000000000:ℚ) (11037475366815,11039054361141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27274738222771,27401144587182), powerIntervalFromScaled (819326371/513949440:ℚ) (27510867392901,27639466048027)⟩,⟨powerIntervalFromScaled (109966696468219933/100000000000000000:ℚ) (11486516073247,11488823208347), powerIntervalFromScaled (1150270372495050171/1000000000000000000:ℚ) (12265628641935,12269259060035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (23185865935059,23275894344180), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134)⟩,⟨powerIntervalFromScaled (69077973591099933/100000000000000000:ℚ) (5825088571302,5829645588727), powerIntervalFromScaled (735734751905750171/1000000000000000000:ℚ) (6387082128527,6391226929525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26595776915513,26715932872798), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26845252524863,26967695853342)⟩,⟨powerIntervalFromScaled (103177083395639933/100000000000000000:ℚ) (10466804064762,10467496105269), powerIntervalFromScaled (1083093353026550171/1000000000000000000:ℚ) (11234860265835,11236756125292)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27510867392901,27639466048027), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27748094398899,27878905029846)⟩,⟨powerIntervalFromScaled (1110865419359143969/1000000000000000000:ℚ) (11657544066625,11660135287695), powerIntervalFromScaled (290488511043978077/250000000000000000:ℚ) (12447786784302,12451737124551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23402235646342,23494109842134), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23619689369868,23713427967374)⟩,⟨powerIntervalFromScaled (700002244703243969/1000000000000000000:ℚ) (5939045913821,5943525448312), powerIntervalFromScaled (186351584482178077/250000000000000000:ℚ) (6510105840473,6514150636396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26845252524863,26967695853342), powerIntervalFromScaled (650887221919/411159552000:ℚ) (27095984449009,27220737531113)⟩,⟨powerIntervalFromScaled (1044303932555343969/1000000000000000000:ℚ) (10652783781115,10653760032358), powerIntervalFromScaled (274034323575653077/250000000000000000:ℚ) (11432774311541,11434992939580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27748094398899,27878905029846), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27986419979466,28119462328833)⟩,⟨powerIntervalFromScaled (224401875475158869/200000000000000000:ℚ) (11828526707389,11831405579999), powerIntervalFromScaled (234716808090259123/200000000000000000:ℚ) (12629944446309,12634218577753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23619689369868,23713427967374), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167)⟩,⟨powerIntervalFromScaled (141833774894538869/200000000000000000:ℚ) (6053000508300,6057399399726), powerIntervalFromScaled (151004552836939123/200000000000000000:ℚ) (6633159429424,6637100833208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (27095984449009,27220737531113), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27347973603262,27475058892552)⟩,⟨powerIntervalFromScaled (211359676477358869/200000000000000000:ℚ) (10839211950316,10840477827329), powerIntervalFromScaled (221828739364639123/200000000000000000:ℚ) (11631197443754,11633744663108)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27986419979466,28119462328833), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28225844870883,28361138738605)⟩,⟨powerIntervalFromScaled (566549300128239281/500000000000000000:ℚ) (11999444595430,12002614596478), powerIntervalFromScaled (74072506481632701/62500000000000000:ℚ) (12812081556704,12816683256317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23838227891381,23933849566167), powerIntervalFromScaled (154044002107/102789888000:ℚ) (24057851993857,24155375481838)⟩,⟨powerIntervalFromScaled (359139695723989281/500000000000000000:ℚ) (6166932134804,6171247298011), powerIntervalFromScaled (47786486126838951/62500000000000000:ℚ) (6756222101017,6760056803963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27347973603262,27475058892552), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27601220899691,27730660920647)⟩,⟨powerIntervalFromScaled (534626981318039281/500000000000000000:ℚ) (11026069263950,11027630103593), powerIntervalFromScaled (70132020119395201/62500000000000000:ℚ) (11830109839755,11832991392581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28225844870883,28361138738605), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28466369807033,28603935050226)⟩,⟨powerIntervalFromScaled (572066426075394659/500000000000000000:ℚ) (12170278547969,12173743066045), powerIntervalFromScaled (47867279166440661/40000000000000000:ℚ) (12994178260033,12999111213047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (24057851993857,24155375481838), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785)⟩,⟨powerIntervalFromScaled (363666782224094659/500000000000000000:ℚ) (6280820879908,6285049304412), powerIntervalFromScaled (30963565184676661/40000000000000000:ℚ) (6879273360946,6882998132431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27601220899691,27730660920647), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27855727247149,27987544594962)⟩,⟨powerIntervalFromScaled (540835227515794659/500000000000000000:ℚ) (11213336648209,11215197709346), powerIntervalFromScaled (45401717345384661/40000000000000000:ℚ) (12029491908118,12032713456147)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28466369807033,28603935050226), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28707995519415,28847852052222)⟩,⟨powerIntervalFromScaled (28877797494470889/25000000000000000:ℚ) (12341009595165,12344771930914), powerIntervalFromScaled (9665195318486059/8000000000000000:ℚ) (13176214912309,13181482712558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24278562457524,24378006554785), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24500360059883,24601743622508)⟩,⟨powerIntervalFromScaled (18408279120698389/25000000000000000:ℚ) (6394647128008,6398785877670), powerIntervalFromScaled (6268308574714859/8000000000000000:ℚ) (7002293006671,7005904693845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27855727247149,27987544594962), powerIntervalFromScaled (132403458431/82231910400:ℚ) (28111493551296,28245710891661)⟩,⟨powerIntervalFromScaled (27351191094760889/25000000000000000:ℚ) (11400995257797,11403161721475), powerIntervalFromScaled (9183482390037259/8000000000000000:ℚ) (12229324282790,12232891407477)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28707995519415,28847852052222), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28950722737163,29092890530598)⟩,⟨powerIntervalFromScaled (583017756188241761/500000000000000000:ℚ) (12511618975853,12515682342353), powerIntervalFromScaled (304890540341667881/250000000000000000:ℚ) (13358172076889,13363778227151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24500360059883,24601743622508), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625)⟩,⟨powerIntervalFromScaled (372635983211641761/500000000000000000:ℚ) (6508391553047,6512437765744), powerIntervalFromScaled (198232965067342881/250000000000000000:ℚ) (7125261119543,7128756647016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (28111493551296,28245710891661), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28368520714626,28505160783537)⟩,⟨powerIntervalFromScaled (553192657782291761/500000000000000000:ℚ) (11589026470069,11591503439709), powerIntervalFromScaled (290197296665142881/250000000000000000:ℚ) (12429587817449,12433506020136)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28950722737163,29092890530598), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29194552187062,29339051268859)⟩,⟨powerIntervalFromScaled (23538069232873829/20000000000000000:ℚ) (12682088133475,12686455656609), powerIntervalFromScaled (1230919972199412161/1000000000000000000:ℚ) (13540030520482,13545978432826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24723245575732,24826587519625), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24947219777180,25052539077898)⟩,⟨powerIntervalFromScaled (15083114910011829/20000000000000000:ℚ) (6622035110673,6625985997961), powerIntervalFromScaled (802268753103312161/1000000000000000000:ℚ) (7248158057295,7251534426823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28368520714626,28505160783537), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28626809636488,28765895240033)⟩,⟨powerIntervalFromScaled (22373665187799829/20000000000000000:ℚ) (11777411879452,11780204381038), powerIntervalFromScaled (1173604369316812161/1000000000000000000:ℚ) (12630263580062,12634538282140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29194552187062,29339051268859), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025)⟩,⟨powerIntervalFromScaled (74232220105847453/62500000000000000:ℚ) (12852398712144,12857073430981), powerIntervalFromScaled (49688904131367527/40000000000000000:ℚ) (13721771209303,13728064205447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24947219777180,25052539077898), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253)⟩,⟨powerIntervalFromScaled (47686392544084953/62500000000000000:ℚ) (6735559030756,6739411877523), powerIntervalFromScaled (32461960444279527/40000000000000000:ℚ) (7370964446912,7374218737065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28626809636488,28765895240033), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28886361213115,29027915227274)⟩,⟨powerIntervalFromScaled (70683829164759953/62500000000000000:ℚ) (11966133292069,11969246274346), powerIntervalFromScaled (47455224848363527/40000000000000000:ℚ) (12831332847705,12835969390783)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29685520678810,29834742646651)⟩,⟨powerIntervalFromScaled (1198471469003395197/1000000000000000000:ℚ) (13022532552861,13027517420040), powerIntervalFromScaled (1253469813147958421/1000000000000000000:ℚ) (13903375305394,13910016617058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25172283433677,25279599126253), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25398437312024,25507768490803)⟩,⟨powerIntervalFromScaled (771751353014595197/1000000000000000000:ℚ) (6848944810299,6852696974405), powerIntervalFromScaled (820772397563158421/1000000000000000000:ℚ) (7493661177834,7496790543656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28886361213115,29027915227274), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29147176337642,29291221708085)⟩,⟨powerIntervalFromScaled (1143159130958395197/1000000000000000000:ℚ) (12155172720609,12158611055285), powerIntervalFromScaled (1199117719291358421/1000000000000000000:ℚ) (13032777101566,13037780747646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29685520678810,29834742646651), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29932661162633,30084274840841)⟩,⟨powerIntervalFromScaled (241834216473359519/200000000000000000:ℚ) (13192471689870,13197769571988), powerIntervalFromScaled (632330681408464069/500000000000000000:ℚ) (14084824163035,14091816932306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25398437312024,25507768490803), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865)⟩,⟨powerIntervalFromScaled (156092549137639519/200000000000000000:ℚ) (6962174206642,6965823118563), powerIntervalFromScaled (414969339109664069/500000000000000000:ℚ) (7616229395455,7619231068129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29147176337642,29291221708085), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29409255900135,29555815642022)⟩,⟨powerIntervalFromScaled (231067329649999519/200000000000000000:ℚ) (12344512379382,12348280861333), powerIntervalFromScaled (605907721467514069/500000000000000000:ℚ) (13234578022162,13239953953819)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29932661162633,30084274840841), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30180906762589,30334932404267)⟩,⟨powerIntervalFromScaled (38119191963983719/31250000000000000:ℚ) (13362198347139,13367812025140), powerIntervalFromScaled (318949253941728379/250000000000000000:ℚ) (14266099325322,14273446605018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25625682176401,25737047994865), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988)⟩,⟨powerIntervalFromScaled (24659882632008719/31250000000000000:ℚ) (7075229231030,7078772393484), powerIntervalFromScaled (209761905309753379/250000000000000000:ℚ) (7738650494957,7741521781447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29409255900135,29555815642022), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29672600787608,29821697985394)⟩,⟨powerIntervalFromScaled (36483550518677469/31250000000000000:ℚ) (12534134679604,12538238027079), powerIntervalFromScaled (306118393469903379/250000000000000000:ℚ) (13436717484746,13442470805308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30180906762589,30334932404267), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30430258193963,30586716108186)⟩,⟨powerIntervalFromScaled (1230400433734792673/1000000000000000000:ℚ) (13531694934984,13537627104554), powerIntervalFromScaled (1286876537874859491/1000000000000000000:ℚ) (14447182520851,14454887274890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25854018788382,25967438458988), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965)⟩,⟨powerIntervalFromScaled (797711636314092673/1000000000000000000:ℚ) (7188092142449,7191527130020), powerIntervalFromScaled (848098997152759491/1000000000000000000:ℚ) (7860906115392,7863644398089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29672600787608,29821697985394), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29937211884053,30088869691285)⟩,⟨powerIntervalFromScaled (1179569836236692673/1000000000000000000:ℚ) (12724022224835,12728465079675), powerIntervalFromScaled (1237091896184759491/1000000000000000000:ℚ) (13639177554883,13645313288621)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30430258193963,30586716108186), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30680716169792,30839626721456)⟩,⟨powerIntervalFromScaled (1240929740499386591/1000000000000000000:ℚ) (13700944046783,13707197318748), powerIntervalFromScaled (1297899697371272461/1000000000000000000:ℚ) (14628055660514,14636120764291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26083447906956,26198940700965), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860)⟩,⟨powerIntervalFromScaled (806248711798686591/1000000000000000000:ℚ) (7300745441747,7304069900507), powerIntervalFromScaled (857092578811672461/1000000000000000000:ℚ) (7982978134049,7985580870403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29937211884053,30088869691285), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30203090070457,30357331709583)⟩,⟨powerIntervalFromScaled (1191625109508386591/1000000000000000000:ℚ) (12914157806625,12918944734474), powerIntervalFromScaled (1249670196183972461/1000000000000000000:ℚ) (13841940484218,13848463576536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30680716169792,30839626721456), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30932281400872,31093665010553)⟩,⟨powerIntervalFromScaled (250280370150329831/200000000000000000:ℚ) (13869928455842,13876505356568), powerIntervalFromScaled (52354650591786803/40000000000000000:ℚ) (14808700834419,14817129075178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26313970288548,26431555535860), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025)⟩,⟨powerIntervalFromScaled (162945452525449831/200000000000000000:ℚ) (7413171866036,7416383513149), powerIntervalFromScaled (34641125653674803/40000000000000000:ℚ) (8104848661061,8107313383216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30203090070457,30357331709583), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30470236224826,30627084986999)⟩,⟨powerIntervalFromScaled (240727848163629831/200000000000000000:ℚ) (13104524400309,13109659890838), powerIntervalFromScaled (50488330497570803/40000000000000000:ℚ) (14044988706388,14051904024017)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30932281400872,31093665010553), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31184954595783,31348831739585)⟩,⟨powerIntervalFromScaled (630908277100004003/500000000000000000:ℚ) (14038631112337,14045534084133), powerIntervalFromScaled (1319776012946745943/1000000000000000000:ℚ) (14989100308901,14997894386119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26545586687033,26665283776025), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26778297853763,26900126231123)⟩,⟨powerIntervalFromScaled (411573541408054003/500000000000000000:ℚ) (7525354383320,7528451006655), powerIntervalFromScaled (874905462100545943/1000000000000000000:ℚ) (8226500034257,8228824348670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30470236224826,30627084986999), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30738651222211,30898130467095)⟩,⟨powerIntervalFromScaled (607806018297704003/500000000000000000:ℚ) (13295105160980,13300593628105), powerIntervalFromScaled (1274705885697745943/1000000000000000000:ℚ) (14248304833099,14255617164297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31184954595783,31348831739585), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31438736460894,31605127670313)⟩,⟨powerIntervalFromScaled (254434728522295993/200000000000000000:ℚ) (14207035140386,14214266541910), powerIntervalFromScaled (266125743369894961/200000000000000000:ℚ) (15169236523650,15178399049418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26778297853763,26900126231123), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143)⟩,⟨powerIntervalFromScaled (166301593681895993/200000000000000000:ℚ) (7637276187387,7640255645114), powerIntervalFromScaled (176744864126494961/200000000000000000:ℚ) (8347914814220,8350096401283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30738651222211,30898130467095), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31008335934722,31170469090301)⟩,⟨powerIntervalFromScaled (245508661050855993/200000000000000000:ℚ) (13485883419602,13491729201714), powerIntervalFromScaled (257432571769654961/200000000000000000:ℚ) (14451871650338,14459585705091)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31438736460894,31605127670313), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31693627700389,31862553562163)⟩,⟨powerIntervalFromScaled (1282472909772250807/1000000000000000000:ℚ) (14375123835198,14382685941866), powerIntervalFromScaled (268284830740601847/200000000000000000:ℚ) (15349092088928,15358625588338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27012104537576,27136083708143), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423)⟩,⟨powerIntervalFromScaled (839809717440450807/1000000000000000000:ℚ) (7748920692891,7751780913078), powerIntervalFromScaled (178496899725801847/200000000000000000:ℚ) (8469075779578,8471112393229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31008335934722,31170469090301), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31279291231558,31444101793945)⟩,⟨powerIntervalFromScaled (1239432857155050807/1000000000000000000:ℚ) (13676842679271,13683050039463), powerIntervalFromScaled (259915795376241847/200000000000000000:ℚ) (14655672114749,14663792524978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31693627700389,31862553562163), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31949629016273,32121110172243)⟩,⟨powerIntervalFromScaled (1292714151450580573/1000000000000000000:ℚ) (14542880660346,14550775664745), powerIntervalFromScaled (1352162102844301883/1000000000000000000:ℚ) (15528649782869,15538556694408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27247007484822,27373157011423), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668)⟩,⟨powerIntervalFromScaled (848052129893880573/1000000000000000000:ℚ) (7860271530671,7863010510875), powerIntervalFromScaled (901185779886801883/1000000000000000000:ℚ) (8589965922470,8591855389799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31279291231558,31444101793945), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31551517979021,31719029512271)⟩,⟨powerIntervalFromScaled (1251280504567480573/1000000000000000000:ℚ) (13867966611622,13874539737921), powerIntervalFromScaled (1311954036847101883/1000000000000000000:ℚ) (14859689350111,14868220669878)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31949629016273,32121110172243), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32206741108391,32380798255358)⟩,⟨powerIntervalFromScaled (260579433071925191/200000000000000000:ℚ) (14710289245104,14718519257403), powerIntervalFromScaled (1362842345708234173/1000000000000000000:ℚ) (15707892548898,15718175224836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27483007439377,27611346942668), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970)⟩,⟨powerIntervalFromScaled (171247001534005191/200000000000000000:ℚ) (7971312543257,7973928350110), powerIntervalFromScaled (909827950269434173/1000000000000000000:ℚ) (8710568444228,8712308665083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31551517979021,31719029512271), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31825017040544,31995253176462)⟩,⟨powerIntervalFromScaled (252617212326885191/200000000000000000:ℚ) (14059239053357,14066182058958), powerIntervalFromScaled (1324287837818634173/1000000000000000000:ℚ) (15063906643972,15072853349692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32206741108391,32380798255358), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32464964674442,32641618564026)⟩,⟨powerIntervalFromScaled (1313021751121788219/1000000000000000000:ℚ) (14877333381887,14885900430256), powerIntervalFromScaled (1373464665788168387/1000000000000000000:ℚ) (15886803493200,15897464199988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27720105142663,27850654300970), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826)⟩,⟨powerIntervalFromScaled (864358154548988219/1000000000000000000:ℚ) (8082027780569,8084518549357), powerIntervalFromScaled (918410797668168387/1000000000000000000:ℚ) (8830866751211,8832455697794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31825017040544,31995253176462), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32099789276707,32272773714664)⟩,⟨powerIntervalFromScaled (1274849344337088219/1000000000000000000:ℚ) (14250644002911,14257960926412), powerIntervalFromScaled (1336580180851968387/1000000000000000000:ℚ) (15268307444383,15277673935041)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32464964674442,32641618564026), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32724300409993,32903571848495)⟩,⟨powerIntervalFromScaled (1323087710234252663/1000000000000000000:ℚ) (15043997023778,15052903054807), powerIntervalFromScaled (1384028848599080667/1000000000000000000:ℚ) (16065365882299,16076406800970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27958301333666,28091079882826), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157)⟩,⟨powerIntervalFromScaled (872421376156652663/1000000000000000000:ℚ) (8192401495788,8194765430032), powerIntervalFromScaled (926934111965280667/1000000000000000000:ℚ) (8950844450824,8952280167288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32099789276707,32272773714664), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32375835545259,32551592052007)⟩,⟨powerIntervalFromScaled (1286570170460752663/1000000000000000000:ℚ) (14442165617226,14449860422871), powerIntervalFromScaled (1348830868950280667/1000000000000000000:ℚ) (15472875356763,15482665954126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32724300409993,32903571848495), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32984749008493,33166658856756)⟩,⟨powerIntervalFromScaled (53323793841381123/40000000000000000:ℚ) (15210264282115,15219511161237), powerIntervalFromScaled (1394534681640294017/1000000000000000000:ℚ) (16243563140695,16254986367261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28197596748950,28332624482157), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325)⟩,⟨powerIntervalFromScaled (35216979197209123/40000000000000000:ℚ) (8302418141397,8304653512424), powerIntervalFromScaled (935397684997194017/1000000000000000000:ℚ) (9070485347695,9071765949729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32375835545259,32551592052007), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32653156701139,32831709110624)⟩,⟨powerIntervalFromScaled (51929934382445123/40000000000000000:ℚ) (14633788208638,14641864786556), powerIntervalFromScaled (1361039707027094017/1000000000000000000:ℚ) (15677594140851,15687813089694)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32984749008493,33166658856756), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33246311161288,33430880334556)⟩,⟨powerIntervalFromScaled (67152148183417717/50000000000000000:ℚ) (15376119424192,15385708936101), powerIntervalFromScaled (702490977180064189/500000000000000000:ℚ) (16421378848588,16433186394448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28437992122681,28575288890325), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154)⟩,⟨powerIntervalFromScaled (44418363754357717/50000000000000000:ℚ) (8412062365402,8414167511913), powerIntervalFromScaled (471900655259964189/500000000000000000:ℚ) (9189773440005,9190897114421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32653156701139,32831709110624), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32931753596498,33113125809678)⟩,⟨powerIntervalFromScaled (65494186646647717/50000000000000000:ℚ) (14825496241897,14833958408345), powerIntervalFromScaled (686603250936164189/500000000000000000:ℚ) (15882447707801,15893099176124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33246311161288,33430880334556), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33508987557637,33696237025419)⟩,⟨powerIntervalFromScaled (1352931870057033433/1000000000000000000:ℚ) (15541546870995,15551480720077), powerIntervalFromScaled (1415370458121576241/1000000000000000000:ℚ) (16598796739678,16610990532023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28679488186637,28819073896154), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945)⟩,⟨powerIntervalFromScaled (896249572591933433/1000000000000000000:ℚ) (8521319007667,8523292335306), powerIntervalFromScaled (952144784174176241/1000000000000000000:ℚ) (9308692915956,9309657920273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32931753596498,33113125809678), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33211627080713,33395843065378)⟩,⟨powerIntervalFromScaled (1321476113578033433/1000000000000000000:ℚ) (15017274331260,15026125828870), powerIntervalFromScaled (1385331062117476241/1000000000000000000:ℚ) (16087420117338,16098508196595)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33508987557637,33696237025419), powerIntervalFromScaled (1440852581/822319104:ℚ) (33772778884720,33962729670656)⟩,⟨powerIntervalFromScaled (340690343466666179/250000000000000000:ℚ) (15706531195038,15716811005797), powerIntervalFromScaled (22276562283878617/15625000000000000:ℚ) (16775800699021,16788382581244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28922085670230,29063980285945), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498)⟩,⟨powerIntervalFromScaled (226017796281491179/250000000000000000:ℚ) (8630173096432,8632013077346), powerIntervalFromScaled (7503342995722121/7812500000000000:ℚ) (9427228150397,9428032812414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33211627080713,33395843065378), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33492778000413,33679861791004)⟩,⟨powerIntervalFromScaled (333256331543566179/250000000000000000:ℚ) (15209107237693,15218351735719), powerIntervalFromScaled (21834581221922367/15625000000000000:ℚ) (16292495575039,16304024280363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33772778884720,33962729670656), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34037685827657,34230359009379)⟩,⟨powerIntervalFromScaled (686265642738459271/500000000000000000:ℚ) (15871057118242,15881684435732), powerIntervalFromScaled (71798516679547827/50000000000000000:ℚ) (16952374760955,16965346493063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29165785300520,29310008843498), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123)⟩,⟨powerIntervalFromScaled (455915963528459271/500000000000000000:ℚ) (8738609844943,8740315017340), powerIntervalFromScaled (48432523383267827/50000000000000000:ℚ) (9545363701544,9546006418916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33492778000413,33679861791004), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33775207199497,33965182896923)⟩,⟨powerIntervalFromScaled (672265598523109271/500000000000000000:ℚ) (15400979866178,15410620960747), powerIntervalFromScaled (70472636117267827/50000000000000000:ℚ) (16497658429678,16509631700111)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34037685827657,34230359009379), powerIntervalFromScaled (181405876499/102789888000:ℚ) (34303709069521,34499125778519)⟩,⟨powerIntervalFromScaled (691120708476300697/500000000000000000:ℚ) (16035109509917,16046085800170), powerIntervalFromScaled (723090648648433289/500000000000000000:ℚ) (17128503107105,17141866366134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29410587802235,29557160350123), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665)⟩,⟨powerIntervalFromScaled (459765807205200697/500000000000000000:ℚ) (8846614648235,8848183615940), powerIntervalFromScaled (488406138955733289/500000000000000000:ℚ) (9663084307874,9663563547682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33775207199497,33965182896923), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34058915519152,34251807290614)⟩,⟨powerIntervalFromScaled (677996777068300697/500000000000000000:ℚ) (15592877263112,15602918477476), powerIntervalFromScaled (710724724253183289/500000000000000000:ℚ) (16702893170695,16715314869420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (34303709069521,34499125778519), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34570849291348,34769030712838)⟩,⟨powerIntervalFromScaled (173986447751714859/125000000000000000:ℚ) (16198673384762,16210000035226), powerIntervalFromScaled (1456332675977375457/1000000000000000000:ℚ) (17304170064433,17317926444862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29656493897782,29805435584665), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516)⟩,⟨powerIntervalFromScaled (115896258104977359/125000000000000000:ℚ) (8954173080009,8955604512017), powerIntervalFromScaled (984913137045175457/1000000000000000000:ℚ) (9780374885094,9780689183411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34058915519152,34251807290614), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34343903797872,34539735876687)⟩,⟨powerIntervalFromScaled (170926528372102359/125000000000000000:ℚ) (15784784613769,15795229398555), powerIntervalFromScaled (1433403192362275457/1000000000000000000:ℚ) (16908184425717,16921058340294)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34570849291348,34769030712838), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35108483388948,35312258005301)⟩,⟨powerIntervalFromScaled (1384185487801839121/1000000000000000000:ℚ) (16068018214034,16079064802104), powerIntervalFromScaled (46676331753549839/31250000000000000:ℚ) (17954626428731,17969860801220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29903504307271,30054835323516), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556)⟩,⟨powerIntervalFromScaled (917450989394139121/1000000000000000000:ℚ) (8817388121020,8818994135299), powerIntervalFromScaled (15908093067798357/15625000000000000:ℚ) (10265384142906,10265773790097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34343903797872,34539735876687), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34917723573139,35119509230187)⟩,⟨powerIntervalFromScaled (1361490938454239121/1000000000000000000:ℚ) (15685176626696,15695411515924), powerIntervalFromScaled (46073991831318589/31250000000000000:ℚ) (17617648393028,17632112718289)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35108483388948,35312258005301), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35650593528564,35860046722022)⟩,⟨powerIntervalFromScaled (280567877224890717/200000000000000000:ℚ) (16384862092301,16396590484061), powerIntervalFromScaled (47308556402832387/31250000000000000:ℚ) (18310475251043,18326532762848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30400840937087,30557011407556), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995)⟩,⟨powerIntervalFromScaled (186415028187670717/200000000000000000:ℚ) (9023458193653,9024800040109), powerIntervalFromScaled (8079989134280753/7812500000000000:ℚ) (10503342096585,10504089597918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34917723573139,35119509230187), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35496673180122,35704510137666)⟩,⟨powerIntervalFromScaled (276752680908710717/200000000000000000:ℚ) (16060871500082,16071902813395), powerIntervalFromScaled (46822504576719887/31250000000000000:ℚ) (18036704769136,18052128101291)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35650593528564,35860046722022), powerIntervalFromScaled (92976720029/51394944000:ℚ) (36197185086589,36412402664443)⟩,⟨powerIntervalFromScaled (710624760482743219/500000000000000000:ℚ) (16699466364652,16711880545776), powerIntervalFromScaled (1533863792910464937/1000000000000000000:ℚ) (18664230826934,18681116593655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30902603407122,31063694764995), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437)⟩,⟨powerIntervalFromScaled (473225254410643219/500000000000000000:ℚ) (9227480170559,9228553773621), powerIntervalFromScaled (1050112678509864937/1000000000000000000:ℚ) (10739328855688,10740438975264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35496673180122,35704510137666), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36080759231764,36294745734715)⟩,⟨powerIntervalFromScaled (702928743060643219/500000000000000000:ℚ) (16436308286850,16448148227893), powerIntervalFromScaled (1522098099937664937/1000000000000000000:ℚ) (18455759830956,18472156309880)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (36197185086589,36412402664443), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36748263408105,36969331600632)⟩,⟨powerIntervalFromScaled (1439414484428229311/1000000000000000000:ℚ) (17011718732493,17024822088585), powerIntervalFromScaled (1553611042286650761/1000000000000000000:ℚ) (19015773520159,19033492009868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31408797397003,31574891520437), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856)⟩,⟨powerIntervalFromScaled (960575715469629311/1000000000000000000:ℚ) (9429347701640,9430149476863), powerIntervalFromScaled (1065738658309050761/1000000000000000000:ℚ) (10973231356658,10974708319811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36080759231764,36294745734715), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36669988299695,36890223112888)⟩,⟨powerIntervalFromScaled (1427771898945729311/1000000000000000000:ℚ) (16811375452819,16824035662714), powerIntervalFromScaled (1545700193512250761/1000000000000000000:ℚ) (18874696121605,18892079287773)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36748263408105,36969331600632), powerIntervalFromScaled (31425341301/17131648000:ℚ) (37303833807285,37530839265699)⟩,⟨powerIntervalFromScaled (91083305736335261/62500000000000000:ℚ) (17321509019349,17335304343136), powerIntervalFromScaled (1573114040545357823/1000000000000000000:ℚ) (19364985811263,19383540851388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31919428551038,32090607760856), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106)⟩,⟨powerIntervalFromScaled (60903087879666511/62500000000000000:ℚ) (9628956992960,9629483839500), powerIntervalFromScaled (1081115067586057823/1000000000000000000:ℚ) (11204939043537,11206786544098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36669988299695,36890223112888), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37264366914803,37490949320301)⟩,⟨powerIntervalFromScaled (90594086308772761/62500000000000000:ℚ) (17185963426805,17199454988410), powerIntervalFromScaled (1569125046005557823/1000000000000000000:ℚ) (19293398133655,19311780932089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (37303833807285,37530839265699), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (737501690364137231/500000000000000000:ℚ) (17628729122594,17643218621158), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32434502478696,32610849536106), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (494035123934687231/500000000000000000:ℚ) (9826206735206,9826456028208), powerIntervalFromScaled (219248089907448001/200000000000000000:ℚ) (11434343799353,11436565006984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37264366914803,37490949320301), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (735528345740037231/500000000000000000:ℚ) (17559964539827,17574297982033), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T11Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T11Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T11Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T11Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T11Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T11Pack4Fast.wy smallRowParametersB7T11Pack4Fast.wz smallRowParametersB7T11Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5985687273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5580119273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-45707/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5861768273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4563888273129/8000000000000:ℚ)):ℝ)*|v|^p+(((100433/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6282655273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3979383273129/8000000000000:ℚ)):ℝ)*|v|^p+(((3753/31250:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T9Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T10Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB7T11Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
