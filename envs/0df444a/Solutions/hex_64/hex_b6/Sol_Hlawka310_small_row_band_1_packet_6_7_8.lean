-- Prove2me | solution 1 for Hlawka310.small_row_band_1_packet_6_7_8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:47:22.366454+00:00
-- url     : https://prove2.me/submissions/7753bd4e-a9de-4502-a488-26815e3f2887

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

def smallRowParametersB1T6Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(6766217273129/8000000000000:ℚ),(3754377273129/8000000000000:ℚ),(90173/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (912866259338042591/1000000000000000000:ℚ) (8742643590295,8744425563256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (878599358758542591/1000000000000000000:ℚ) (8263261363499,8265652577604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (912866259338042591/1000000000000000000:ℚ) (8742643590295,8744425563256)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112), powerIntervalFromScaled (7463809213/25697472000:ℚ) (727291767329,736339282961)⟩,⟨powerIntervalFromScaled (792830048825490937/1000000000000000000:ℚ) (7102286045976,7105972887625), powerIntervalFromScaled (886757021999429217/1000000000000000000:ℚ) (8376594590072,8378845484585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1471317666378,1484678305755)⟩,⟨powerIntervalFromScaled (717996146546090937/1000000000000000000:ℚ) (6136680906821,6141227496862), powerIntervalFromScaled (826025978428129217/1000000000000000000:ℚ) (7544912894559,7548137342816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1112039451527,1123620432175)⟩,⟨powerIntervalFromScaled (754101933904090937/1000000000000000000:ℚ) (6596902007822,6601065506303), powerIntervalFromScaled (859744764626929217/1000000000000000000:ℚ) (8003225548158,8005929763299)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (727291767329,736339282961), powerIntervalFromScaled (16410832111/51394944000:ℚ) (889048872002,899256391411)⟩,⟨powerIntervalFromScaled (21016985625685781/25000000000000000:ℚ) (7743017445137,7746022054130), powerIntervalFromScaled (443958257559797671/500000000000000000:ℚ) (8392743510141,8394974220625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1471317666378,1484678305755), powerIntervalFromScaled (437175413/1007744000:ℚ) (1702502180242,1716779906808)⟩,⟨powerIntervalFromScaled (18973176837193281/25000000000000000:ℚ) (6659211620644,6663319434509), powerIntervalFromScaled (406756962607347671/500000000000000000:ℚ) (7377070681226,7380475226997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1112039451527,1123620432175), powerIntervalFromScaled (497627963/1284873600:ℚ) (1338610002160,1351367972929)⟩,⟨powerIntervalFromScaled (19886706671890781/25000000000000000:ℚ) (7137147765030,7140799671478), powerIntervalFromScaled (424720873349897671/500000000000000000:ℚ) (7862264134714,7865132698969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (889048872002,899256391411), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444)⟩,⟨powerIntervalFromScaled (851196523635627301/1000000000000000000:ℚ) (7886215283563,7889056190933), powerIntervalFromScaled (448906044239110959/500000000000000000:ℚ) (8530970838933,8533026866936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1702502180242,1716779906808), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1951575455486,1966674951235)⟩,⟨powerIntervalFromScaled (762466686556527301/1000000000000000000:ℚ) (6705040139632,6709106433306), powerIntervalFromScaled (408233378827110959/500000000000000000:ℚ) (7416571749404,7419934425640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1338610002160,1351367972929), powerIntervalFromScaled (674132563/1606092000:ℚ) (1587474507532,1601315881962)⟩,⟨powerIntervalFromScaled (799002593483827301/1000000000000000000:ℚ) (7183936693497,7187541307095), powerIntervalFromScaled (426427987731210959/500000000000000000:ℚ) (7908886868953,7911701495444)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1264470059472,1276864553482)⟩,⟨powerIntervalFromScaled (171528202491632283/200000000000000000:ℚ) (7974377527403,7977115685194), powerIntervalFromScaled (18073181766357429/20000000000000000:ℚ) (8612985778417,8614936554159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1951575455486,1966674951235), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2218676367128,2234490022861)⟩,⟨powerIntervalFromScaled (152375693104052283/200000000000000000:ℚ) (6697417250882,6701490483816), powerIntervalFromScaled (16306127353039429/20000000000000000:ℚ) (7401040718555,7404419895176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1587474507532,1601315881962), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1858849389983,1873661636142)⟩,⟨powerIntervalFromScaled (159592260838432283/200000000000000000:ℚ) (7170141446786,7173760052342), powerIntervalFromScaled (17034329248947429/20000000000000000:ℚ) (7893316484635,7896149170907)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1264470059472,1276864553482), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1369267148449,1382169666492)⟩,⟨powerIntervalFromScaled (43549422568217179/50000000000000000:ℚ) (8157972797850,8160492262047), powerIntervalFromScaled (55939139023906437/62500000000000000:ℚ) (8491982813354,8494088457734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2218676367128,2234490022861), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2359028529736,2375155232088)⟩,⟨powerIntervalFromScaled (38584494740237179/50000000000000000:ℚ) (6824929584959,6828885023096), powerIntervalFromScaled (49975349601056437/62500000000000000:ℚ) (7191929279164,7195525767839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1858849389983,1873661636142), powerIntervalFromScaled (1203646363/2569747200:ℚ) (2003041897464,2018291766016)⟩,⟨powerIntervalFromScaled (40368812070597179/50000000000000000:ℚ) (7295182123001,7298672444572), powerIntervalFromScaled (52224268208212687/62500000000000000:ℚ) (7674001744365,7677083822767)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1369267148449,1382169666492), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486)⟩,⟨powerIntervalFromScaled (871095647137376161/1000000000000000000:ℚ) (8159452717430,8161970393165), powerIntervalFromScaled (55936497465914339/62500000000000000:ℚ) (8491391760182,8493498154657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2359028529736,2375155232088), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2503936357215,2520344855460)⟩,⟨powerIntervalFromScaled (768248487339976161/1000000000000000000:ℚ) (6780115984325,6784113235796), powerIntervalFromScaled (49750488832870589/62500000000000000:ℚ) (7144284257839,7147928980896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (2003041897464,2018291766016), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2152936797095,2168589544021)⟩,⟨powerIntervalFromScaled (803424018483876161/1000000000000000000:ℚ) (7242607636671,7246152295290), powerIntervalFromScaled (51975405284570589/62500000000000000:ℚ) (7620162796458,7623304656032)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1592133083892,1605992878636)⟩,⟨powerIntervalFromScaled (870190824152023191/1000000000000000000:ℚ) (8146963655645,8149496411459), powerIntervalFromScaled (893931410183684173/1000000000000000000:ℚ) (8476676670227,8478801719239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2503936357215,2520344855460), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2653415249889,2670072911146)⟩,⟨powerIntervalFromScaled (763782820901023191/1000000000000000000:ℚ) (6722106315583,6726157026002), powerIntervalFromScaled (791385948984184173/1000000000000000000:ℚ) (7083226802424,7086932633947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2152936797095,2168589544021), powerIntervalFromScaled (6435012689/12848736000:ℚ) (2308557433975,2324576235864)⟩,⟨powerIntervalFromScaled (798332488429223191/1000000000000000000:ℚ) (7175058005338,7178671628836), powerIntervalFromScaled (826485904996184173/1000000000000000000:ℚ) (7551105654538,7554323348868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1592133083892,1605992878636), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075)⟩,⟨powerIntervalFromScaled (434137668072958627/500000000000000000:ℚ) (8120544923744,8123109483574), powerIntervalFromScaled (891870143190589277/1000000000000000000:ℚ) (8447883058762,8450044497864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2653415249889,2670072911146), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2807480236694,2824353075466)⟩,⟨powerIntervalFromScaled (379147291053408627/500000000000000000:ℚ) (6651033198443,6655148371719), powerIntervalFromScaled (785741926590889277/1000000000000000000:ℚ) (7008895118387,7012674266618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435012689/12848736000:ℚ) (2308557433975,2324576235864), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2469926475268,2486272482787)⟩,⟨powerIntervalFromScaled (396051320687358627/500000000000000000:ℚ) (7092683657100,7096380075887), powerIntervalFromScaled (820227708182289277/1000000000000000000:ℚ) (7466981397635,7470290178957)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785)⟩,⟨powerIntervalFromScaled (852603954653658883/1000000000000000000:ℚ) (7905442389586,7908261015264), powerIntervalFromScaled (35879475223777879/40000000000000000:ℚ) (8519416111788,8521486872599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2807480236694,2824353075466), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3129426861859,3146622828134)⟩,⟨powerIntervalFromScaled (735443216418758883/1000000000000000000:ℚ) (6357733163611,6362102044461), powerIntervalFromScaled (31490513499985879/40000000000000000:ℚ) (7028900665463,7032660198269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2469926475268,2486272482787), powerIntervalFromScaled (882523/1606092:ℚ) (2809997290784,2826873307367)⟩,⟨powerIntervalFromScaled (767418168495458883/1000000000000000000:ℚ) (6769317893549,6773325153188), powerIntervalFromScaled (32840728545689879/40000000000000000:ℚ) (7477590840955,7480888213514)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969)⟩,⟨powerIntervalFromScaled (32567723881576441/40000000000000000:ℚ) (7386150191938,7389545142098), powerIntervalFromScaled (449635234354334951/500000000000000000:ℚ) (8551403682065,8553433599248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3129426861859,3146622828134), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3828977376574,3846355229069)⟩,⟨powerIntervalFromScaled (27301689941176441/40000000000000000:ℚ) (5695317577787,5700182431535), powerIntervalFromScaled (391158452400634951/500000000000000000:ℚ) (6963910738840,6967733677829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2809997290784,2826873307367), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3560050705058,3577436686078)⟩,⟨powerIntervalFromScaled (28377364113140441/40000000000000000:ℚ) (6029124757140,6033753476068), powerIntervalFromScaled (407129930954384951/500000000000000000:ℚ) (7387042932144,7390436937905)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930)⟩,⟨powerIntervalFromScaled (389491053054565363/500000000000000000:ℚ) (6920200941221,6924066008462), powerIntervalFromScaled (86261887750663667/100000000000000000:ℚ) (8042691353682,8045348878205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3828977376574,3846355229069), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4603439634031,4620316071330)⟩,⟨powerIntervalFromScaled (316340268584565363/500000000000000000:ℚ) (5092829151930,5098043848267), powerIntervalFromScaled (73106326070473667/100000000000000000:ℚ) (6302003448396,6306418246022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3560050705058,3577436686078), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4404353097021,4421421618246)⟩,⟨powerIntervalFromScaled (326284991238765363/500000000000000000:ℚ) (5330557525365,5335646420346), powerIntervalFromScaled (75795592785633667/100000000000000000:ℚ) (6646655562314,6650774668575)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (406840176119912769/500000000000000000:ℚ) (7379295229270,7382697425610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4603439634031,4620316071330), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (333673018298562769/500000000000000000:ℚ) (5509410780406,5514394393829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4404353097021,4421421618246), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (343627345149062769/500000000000000000:ℚ) (5753370146330,5758196016407)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8483380337312,8489964557592)⟩,⟨powerIntervalFromScaled (348366930301/1250000000000:ℚ) (1521086386949,1525437148517), powerIntervalFromScaled (29062007141855559/40000000000000000:ℚ) (6244745157750,6249206353623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869)⟩,⟨powerIntervalFromScaled (413024425131/10000000000000:ℚ) (91209497897,91861620240), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (429021187/401523000:ℚ) (11500087362742,11507707715343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8483380337312,8489964557592), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (540577989147209063/1000000000000000000:ℚ) (4038786959959,4044344576072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18979507433697879/40000000000000000:ℚ) (3332552906947,3338111690527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11500087362742,11507707715343), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25489511608265879/40000000000000000:ℚ) (5146991245025,5152178731915)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16604380683344,16644332811796)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (277321678246442591/1000000000000000000:ℚ) (1510063146739,1514399084663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19917329557568,19982474447842)⟩,⟨powerIntervalFromScaled (111881529884692207/1000000000000000000:ℚ) (396216896383,398161740970), powerIntervalFromScaled (611135841851042591/1000000000000000000:ℚ) (4839285456026,4844615757899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22149382616956,22233017525797)⟩,⟨powerIntervalFromScaled (273440155652692207/1000000000000000000:ℚ) (1479014336891,1483307861678), powerIntervalFromScaled (836190149646542591/1000000000000000000:ℚ) (7682150210358,7685223190986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16604380683344,16644332811796), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (114262601435697319/250000000000000000:ℚ) (3153622048318,3159146789345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19917329557568,19982474447842), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23579354724056,23675407896103)⟩,⟨powerIntervalFromScaled (249476297502837463/1000000000000000000:ℚ) (1291996035536,1296012361250), powerIntervalFromScaled (205875965054522319/250000000000000000:ℚ) (7510982462771,7514243779271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22149382616956,22233017525797), powerIntervalFromScaled (79676453/50190375:ℚ) (26515337159464,26638161606451)⟩,⟨powerIntervalFromScaled (472681603441637463/1000000000000000000:ℚ) (3313872968762,3319428893547), powerIntervalFromScaled (279944807813222319/250000000000000000:ℚ) (11811582088818,11814569729864)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21737198990498,21817335108140)⟩,⟨powerIntervalFromScaled (27843886413917607/200000000000000000:ℚ) (546852757620,549268503748), powerIntervalFromScaled (441242309989643423/1000000000000000000:ℚ) (2994178546897,2999659996602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23579354724056,23675407896103), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25532579852727,25646260991613)⟩,⟨powerIntervalFromScaled (100520935634837607/200000000000000000:ℚ) (3627669587123,3633253017885), powerIntervalFromScaled (824134898336943423/1000000000000000000:ℚ) (7519467299306,7522719418058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26515337159464,26638161606451), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28853646088083,28998914834472)⟩,⟨powerIntervalFromScaled (159240584342997607/200000000000000000:ℚ) (7146865345070,7150507467417), powerIntervalFromScaled (1159400282622843423/1000000000000000000:ℚ) (12431747378311,12435858518370)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21737198990498,21817335108140), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801)⟩,⟨powerIntervalFromScaled (97615694047139277/500000000000000000:ℚ) (900154889866,903448179084), powerIntervalFromScaled (516825268577964279/1000000000000000000:ℚ) (3779964238887,3785545944794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25532579852727,25646260991613), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27567736342451,27700545115324)⟩,⟨powerIntervalFromScaled (287384737158589277/500000000000000000:ℚ) (4420889543171,4426366033953), powerIntervalFromScaled (916233018530264279/1000000000000000000:ℚ) (8790210479807,8791929792376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28853646088083,28998914834472), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31296125869179,31465807133964)⟩,⟨powerIntervalFromScaled (453438048926389277/500000000000000000:ℚ) (8658217735417,8660109956770), powerIntervalFromScaled (1292759220394264279/1000000000000000000:ℚ) (14592184302334,14600563181383)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24577191785135,24682157668588)⟩,⟨powerIntervalFromScaled (15856975462685769/50000000000000000:ℚ) (1840246956024,1844977528391), powerIntervalFromScaled (49086258082738253/100000000000000000:ℚ) (3503446070175,3509023743680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27567736342451,27700545115324), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28616141847654,28759088248513)⟩,⟨powerIntervalFromScaled (35644945060650769/50000000000000000:ℚ) (6072575780463,6077171667785), powerIntervalFromScaled (89855563881988253/100000000000000000:ℚ) (8541386492589,8543429219838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31296125869179,31465807133964), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32556568638843,32739209747213)⟩,⟨powerIntervalFromScaled (54286892694290769/50000000000000000:ℚ) (11286944384669,11289020185497), powerIntervalFromScaled (129656778868988253/100000000000000000:ℚ) (14655496099669,14664007768311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24577191785135,24682157668588), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088)⟩,⟨powerIntervalFromScaled (345906766279016383/1000000000000000000:ℚ) (2091492159696,2096461612232), powerIntervalFromScaled (131223190907259343/250000000000000000:ℚ) (3867253280082,3872829776900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28616141847654,28759088248513), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29685152483252,29838625022618)⟩,⟨powerIntervalFromScaled (749801772530916383/1000000000000000000:ℚ) (6541530693670,6545742928018), powerIntervalFromScaled (235222304595509343/250000000000000000:ℚ) (9141079645679,9142324845458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32556568638843,32739209747213), powerIntervalFromScaled (5724464303/3212184000:ℚ) (33843218824540,34039330248382)⟩,⟨powerIntervalFromScaled (1143844451649816383/1000000000000000000:ℚ) (12187049062516,12190711146691), powerIntervalFromScaled (340239935239609343/250000000000000000:ℚ) (15739098148907,15749945654634)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26572659517611,26696022718023)⟩,⟨powerIntervalFromScaled (187078632332570211/500000000000000000:ℚ) (2348065417868,2353231456421), powerIntervalFromScaled (558424792708964861/1000000000000000000:ℚ) (4236846643361,4242368741355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29685152483252,29838625022618), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30774807686151,30939199274691)⟩,⟨powerIntervalFromScaled (393102082775370211/500000000000000000:ℚ) (7014973313634,7018746511338), powerIntervalFromScaled (982742448375764861/1000000000000000000:ℚ) (9746678525140,9747057840666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (33843218824540,34039330248382), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35156129438149,35366227600441)⟩,⟨powerIntervalFromScaled (601005399839770211/500000000000000000:ℚ) (13109948839287,13115342454521), powerIntervalFromScaled (1425445280950764861/1000000000000000000:ℚ) (16848790675790,16862147999347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26572659517611,26696022718023), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (200942975880437231/500000000000000000:ℚ) (2608998519335,2614320780774), powerIntervalFromScaled (591452725173007459/1000000000000000000:ℚ) (4611320076326,4616737149970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30774807686151,30939199274691), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (411050384307437231/500000000000000000:ℚ) (7492127762383,7495409465775), powerIntervalFromScaled (1024109110740207459/1000000000000000000:ℚ) (10356822348210,10357373939735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35156129438149,35366227600441), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (630116471907337231/500000000000000000:ℚ) (14055079114329,14062348479320), powerIntervalFromScaled (1490019675472607459/1000000000000000000:ℚ) (17984002091247,18000042120477)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T6Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T6Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (1017471559/3212184000:ℚ) (874038074061,884144262012)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (504779312692743423/1000000000000000000:ℚ) (3650828070895,3656411854677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (461763727/1070728000:ℚ) (1681319261643,1695519472395)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2198724084239,2214489889592)⟩,⟨powerIntervalFromScaled (291674352786837463/1000000000000000000:ℚ) (1626655231850,1631141936907), powerIntervalFromScaled (141498570719097319/250000000000000000:ℚ) (4321767054984,4327269584248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (874038074061,884144262012), powerIntervalFromScaled (536919011/1284873600:ℚ) (1572615516734,1586397704236)⟩,⟨powerIntervalFromScaled (354483571322437463/1000000000000000000:ℚ) (2168375813139,2173408936810), powerIntervalFromScaled (155984815800422319/250000000000000000:ℚ) (4989457938623,4994722134021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1681319261643,1695519472395), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2627834131289,2644452037640)⟩,⟨powerIntervalFromScaled (248678137982037463/1000000000000000000:ℚ) (1285908101216,1289914742389), powerIntervalFromScaled (135802786110872319/250000000000000000:ℚ) (4067816995606,4073370310116)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2198724084239,2214489889592), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2632696632015,2649322185255)⟩,⟨powerIntervalFromScaled (444449400567592207/1000000000000000000:ℚ) (3026310425639,3031801614507), powerIntervalFromScaled (574813564111231363/1000000000000000000:ℚ) (4421389393367,4426865744240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1572615516734,1586397704236), powerIntervalFromScaled (6018842047/12848736000:ℚ) (2003472500037,2018723600092)⟩,⟨powerIntervalFromScaled (507509259083892207/1000000000000000000:ℚ) (3679967267867,3685551179453), powerIntervalFromScaled (637424420861731363/1000000000000000000:ℚ) (5149213239419,5154399591531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2627834131289,2644452037640), powerIntervalFromScaled (499341369/856582400:ℚ) (3185167015569,3202402570340)⟩,⟨powerIntervalFromScaled (389141362059092207/1000000000000000000:ℚ) (2487972045672,2493227027251), powerIntervalFromScaled (531902559406231363/1000000000000000000:ℚ) (3943616520190,3949186006994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2632696632015,2649322185255), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490)⟩,⟨powerIntervalFromScaled (480231984476711731/1000000000000000000:ℚ) (3392188912130,3397755763808), powerIntervalFromScaled (604998733865342591/1000000000000000000:ℚ) (4767827818859,4773187109038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (2003472500037,2018723600092), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (542151735590511731/1000000000000000000:ℚ) (4056129177541,4061684261834), powerIntervalFromScaled (667921147063142591/1000000000000000000:ℚ) (5516410359748,5521389672036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3185167015569,3202402570340), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820)⟩,⟨powerIntervalFromScaled (411087083143711731/1000000000000000000:ℚ) (2697516330634,2702882381749), powerIntervalFromScaled (549751695509942591/1000000000000000000:ℚ) (4140213863936,4145755086931)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3361546461099,3378877323741)⟩,⟨powerIntervalFromScaled (528576244747490937/1000000000000000000:ℚ) (3907320492804,3912893593846), powerIntervalFromScaled (590627224005112659/1000000000000000000:ℚ) (4601836827201,4607257146031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2753878298685,2770680918609)⟩,⟨powerIntervalFromScaled (589395885260690937/1000000000000000000:ℚ) (4587703040024,4593128140457), powerIntervalFromScaled (652467282065512659/1000000000000000000:ℚ) (5329321067093,5334410658599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4128016484481,4145280881172)⟩,⟨powerIntervalFromScaled (451935889004390937/1000000000000000000:ℚ) (3101745311632,3107257340408), powerIntervalFromScaled (521502683295312659/1000000000000000000:ℚ) (3830495099116,3836074157684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3361546461099,3378877323741), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651)⟩,⟨powerIntervalFromScaled (133858889320232683/250000000000000000:ℚ) (3982285805639,3987850884597), powerIntervalFromScaled (596072961146029217/1000000000000000000:ℚ) (4664512454617,4669910779362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2753878298685,2770680918609), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3032118688214,3049234259221)⟩,⟨powerIntervalFromScaled (148699388605982683/250000000000000000:ℚ) (4649809211785,4655212811455), powerIntervalFromScaled (656839777387429217/1000000000000000000:ℚ) (5382045115645,5387104621779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4128016484481,4145280881172), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4471076109402,4488084886509)⟩,⟨powerIntervalFromScaled (112728122923782683/250000000000000000:ℚ) (3091398219688,3096907556181), powerIntervalFromScaled (519425958807829217/1000000000000000000:ℚ) (3808033282361,3813613643330)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (27/64:ℚ) (1604684416796,1618593519617)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3761376146192,3778764679649)⟩,⟨powerIntervalFromScaled (13818214905090781/25000000000000000:ℚ) (4173300671787,4178835727504), powerIntervalFromScaled (146046293920107969/250000000000000000:ℚ) (4528047498076,4533492050746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3032118688214,3049234259221), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3176553099725,3193782839446)⟩,⟨powerIntervalFromScaled (15280669505598281/25000000000000000:ℚ) (4840346867827,4845676727000), powerIntervalFromScaled (160879868545232969/250000000000000000:ℚ) (5221949157763,5227097564566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4471076109402,4488084886509), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4648039084992,4664866865360)⟩,⟨powerIntervalFromScaled (11602959440813281/25000000000000000:ℚ) (3225766442881,3231306715057), powerIntervalFromScaled (124905933015532969/250000000000000000:ℚ) (3596001501460,3601584086230)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1604684416796,1618593519617), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3761376146192,3778764679649), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3899935899159,3917296486797)⟩,⟨powerIntervalFromScaled (553433178706610527/1000000000000000000:ℚ) (4181144149507,4186677684779), powerIntervalFromScaled (292254038616647671/500000000000000000:ℚ) (4531736979975,4537180364005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3176553099725,3193782839446), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3324542855009,3341857421598)⟩,⟨powerIntervalFromScaled (610977085226510527/1000000000000000000:ℚ) (4837432664568,4842763738370), powerIntervalFromScaled (321495190939997671/500000000000000000:ℚ) (5215622189057,5220773957848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4648039084992,4664866865360), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4828634844112,4845245183391)⟩,⟨powerIntervalFromScaled (460638309047210527/1000000000000000000:ℚ) (3190179021835,3195711942164), powerIntervalFromScaled (247920891676647671/500000000000000000:ℚ) (3555952690854,3561533599533)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3899935899159,3917296486797), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4041146354520,4058454577262)⟩,⟨powerIntervalFromScaled (553288723953827301/1000000000000000000:ℚ) (4179535679919,4185069528811), powerIntervalFromScaled (291989863824904033/500000000000000000:ℚ) (4525700546325,4531145840018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3324542855009,3341857421598), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3476097130339,3493466346951)⟩,⟨powerIntervalFromScaled (609787546984927301/1000000000000000000:ℚ) (4823557253081,4828894073567), powerIntervalFromScaled (320759516032404033/500000000000000000:ℚ) (5198040529510,5203201579609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4828634844112,4845245183391), powerIntervalFromScaled (37106653447/51394944000:ℚ) (5012871233848,5029226960964)⟩,⟨powerIntervalFromScaled (456211485583627301/1000000000000000000:ℚ) (3145093892862,3150616633580), powerIntervalFromScaled (245554916577254033/500000000000000000:ℚ) (3506047461350,3511625323095)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4041146354520,4058454577262), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591)⟩,⟨powerIntervalFromScaled (552297176696283953/1000000000000000000:ℚ) (4168500407947,4174036383163), powerIntervalFromScaled (291301170113210959/500000000000000000:ℚ) (4509975961486,4515426172389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3476097130339,3493466346951), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3631224931944,3648617800468)⟩,⟨powerIntervalFromScaled (607659776908583953/1000000000000000000:ℚ) (4798769791932,4804116727748), powerIntervalFromScaled (319553631322260959/500000000000000000:ℚ) (5169262801295,5174438848397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (5012871233848,5029226960964), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5200755979168,5216819206385)⟩,⟨powerIntervalFromScaled (450839636316883953/1000000000000000000:ℚ) (3090662036988,3096171179928), powerIntervalFromScaled (242714926146810959/500000000000000000:ℚ) (3446444251804,3452017061246)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4331540663783,4348668943012)⟩,⟨powerIntervalFromScaled (110092114701032283/200000000000000000:ℚ) (4148085015561,4153624807626), powerIntervalFromScaled (290189117542834819/500000000000000000:ℚ) (4484622227288,4490080191318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3631224931944,3648617800468), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3789935102605,3807319816895)⟩,⟨powerIntervalFromScaled (120919097223372283/200000000000000000:ℚ) (4763144568506,4768505702113), powerIntervalFromScaled (317878513672134819/500000000000000000:ℚ) (5129372456265,5134568889578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5200755979168,5216819206385), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5392296686918,5408028819589)⟩,⟨powerIntervalFromScaled (88904917169492283/200000000000000000:ℚ) (3027065030003,3032556441349), powerIntervalFromScaled (239401961310934819/500000000000000000:ℚ) (3377331348436,3382896339901)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4331540663783,4348668943012), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622)⟩,⟨powerIntervalFromScaled (136945262269909451/250000000000000000:ℚ) (4118357719662,4123902796855), powerIntervalFromScaled (11546196936445429/20000000000000000:ℚ) (4449719605058,4455187886461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3789935102605,3807319816895), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3952236327859,3969580286496)⟩,⟨powerIntervalFromScaled (150149122848059451/250000000000000000:ℚ) (4716781134253,4722160139732), powerIntervalFromScaled (12629408058801429/20000000000000000:ℚ) (5078477920850,5083699680864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5392296686918,5408028819589), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5587500849614,5602862595632)⟩,⟨powerIntervalFromScaled (109317065119659451/250000000000000000:ℚ) (2954515835495,2959984541371), powerIntervalFromScaled (9424684890175429/20000000000000000:ℚ) (3298927624284,3304481146841)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587)⟩,⟨powerIntervalFromScaled (26441237737742179/50000000000000000:ℚ) (3910028448707,3915601297693), powerIntervalFromScaled (36489823571283089/62500000000000000:ℚ) (4524072339290,4529518145986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3952236327859,3969580286496), powerIntervalFromScaled (574496653/856582400:ℚ) (4287645932911,4304807456022)⟩,⟨powerIntervalFromScaled (28936233620567179/50000000000000000:ℚ) (4465802215797,4471265794480), powerIntervalFromScaled (39792940094601839/62500000000000000:ℚ) (5140435918222,5145626744456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5587500849614,5602862595632), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5988928959727,6003429311897)⟩,⟨powerIntervalFromScaled (20443124341192179/50000000000000000:ℚ) (2676028053486,2681383885101), powerIntervalFromScaled (29572536833633089/62500000000000000:ℚ) (3318823731016,3324380428990)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723)⟩,⟨powerIntervalFromScaled (518740516543323191/1000000000000000000:ℚ) (3800628879500,3806209625818), powerIntervalFromScaled (572369103864389277/1000000000000000000:ℚ) (4393703759506,4399187730337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4287645932911,4304807456022), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4637520301122,4654359739656)⟩,⟨powerIntervalFromScaled (565354138050023191/1000000000000000000:ℚ) (4314564459090,4320068747000), powerIntervalFromScaled (622318858288689277/1000000000000000000:ℚ) (4970370614025,4975643596222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5988928959727,6003429311897), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6405098095958,6418571740711)⟩,⟨powerIntervalFromScaled (388932937944523191/1000000000000000000:ℚ) (2486008193146,2491262010483), powerIntervalFromScaled (452190555607089277/1000000000000000000:ℚ) (3104321853562,3109834544596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500)⟩,⟨powerIntervalFromScaled (505321691482158883/1000000000000000000:ℚ) (3656611441303,3662195278420), powerIntervalFromScaled (22303320592805879/40000000000000000:ℚ) (4227436455392,4232960563919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4637520301122,4654359739656), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778)⟩,⟨powerIntervalFromScaled (548275941954358883/1000000000000000000:ℚ) (4123843004071,4129387130464), powerIntervalFromScaled (24170353242273879/40000000000000000:ℚ) (4759235847898,4764598514717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6405098095958,6418571740711), powerIntervalFromScaled (536919011/642436800:ℚ) (6836064429541,6848340786945)⟩,⟨powerIntervalFromScaled (365271420537658883/1000000000000000000:ℚ) (2266337334124,2271445607229), powerIntervalFromScaled (17100042062929879/40000000000000000:ℚ) (2857760977854,2863195184553)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516)⟩,⟨powerIntervalFromScaled (15229466143388441/40000000000000000:ℚ) (2409176490850,2414382892850), powerIntervalFromScaled (57074310306213667/100000000000000000:ℚ) (4375318884781,4380807769657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6606048657703,6618980467606)⟩,⟨powerIntervalFromScaled (16211188987028441/40000000000000000:ℚ) (2641537102304,2646875982219), powerIntervalFromScaled (61376861702193667/100000000000000000:ℚ) (4870044864830,4875362194593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6836064429541,6848340786945), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8708973647613,8714654043662)⟩,⟨powerIntervalFromScaled (7828494682804441/40000000000000000:ℚ) (903425471455,906725738653), powerIntervalFromScaled (43035455540803667/100000000000000000:ℚ) (2885920851141,2891365604038)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (221235893535362769/500000000000000000:ℚ) (3006483655163,3011968896049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6606048657703,6618980467606), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (233542567114962769/500000000000000000:ℚ) (3256204758763,3261750846231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8708973647613,8714654043662), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (7848905442579207/250000000000000000:ℚ) (60881419541,61354309602), powerIntervalFromScaled (128396317619462769/500000000000000000:ℚ) (1348229650835,1352333397456)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15750765417904,15784714908879)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4507814908879/10000000000000:ℚ) (3090074534559,3095583522846)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969), powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9719505043013879/40000000000000000:ℚ) (1242773018903,1246709775365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15394255038679,15425762236233)⟩,⟨powerIntervalFromScaled (2770672606952283/200000000000000000:ℚ) (18229539434,18404766709), powerIntervalFromScaled (14208283391693879/40000000000000000:ℚ) (2174902201607,2179940537463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15750765417904,15784714908879), powerIntervalFromScaled (574496653/428291200:ℚ) (18583479037009,18638137253856)⟩,⟨powerIntervalFromScaled (61004801919352283/200000000000000000:ℚ) (1737571036066,1742189365830), powerIntervalFromScaled (27057783462185879/40000000000000000:ℚ) (5620482043974,5625395826907)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15406554213662,15438145016425)⟩,⟨powerIntervalFromScaled (2579224153955781/25000000000000000:ℚ) (351590226060,353380060001), powerIntervalFromScaled (137575738660460959/500000000000000000:ℚ) (1492677856208,1496990166318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15394255038679,15425762236233), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16763565793801,16804660818446)⟩,⟨powerIntervalFromScaled (5366264200910781/25000000000000000:ℚ) (1035183569226,1038750646879), powerIntervalFromScaled (205901528761510959/500000000000000000:ℚ) (2704443962729,2709813253053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18583479037009,18638137253856), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20092465815535,20159019947613)⟩,⟨powerIntervalFromScaled (13339324196735781/25000000000000000:ℚ) (3961884314300,3967451790106), powerIntervalFromScaled (373619485219860959/500000000000000000:ℚ) (6508602052069,6512842932641)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15406554213662,15438145016425), powerIntervalFromScaled (12838749773/10278988800:ℚ) (15987024517166,16022613784161)⟩,⟨powerIntervalFromScaled (46249100428057683/250000000000000000:ℚ) (831471371824,834613842937), powerIntervalFromScaled (279108985672029217/1000000000000000000:ℚ) (1524429630794,1528784864212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16763565793801,16804660818446), powerIntervalFromScaled (6695239603/5139494400:ℚ) (17471270310678,17517532839278)⟩,⟨powerIntervalFromScaled (80174389931532683/250000000000000000:ℚ) (1870758670659,1875520898542), powerIntervalFromScaled (428600891183729217/1000000000000000000:ℚ) (2868604255344,2874042572597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20092465815535,20159019947613), powerIntervalFromScaled (12139584997/8565824000:ℚ) (20870228457753,20943128145486)⟩,⟨powerIntervalFromScaled (163396890474882683/250000000000000000:ℚ) (5342813622516,5347895589876), powerIntervalFromScaled (771160421804529217/1000000000000000000:ℚ) (6818028672967,6821990579118)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (15987024517166,16022613784161), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734)⟩,⟨powerIntervalFromScaled (209786428838190937/1000000000000000000:ℚ) (1000794416081,1004294454619), powerIntervalFromScaled (307918566472012659/1000000000000000000:ℚ) (1761929082795,1766574853938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6695239603/5139494400:ℚ) (17471270310678,17517532839278), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (358211008189390937/1000000000000000000:ℚ) (2202066160600,2207125872121), powerIntervalFromScaled (470668670836212659/1000000000000000000:ℚ) (3293093448594,3298646005552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (20870228457753,20943128145486), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900)⟩,⟨powerIntervalFromScaled (698106822896890937/1000000000000000000:ℚ) (5887775076275,5892507297863), powerIntervalFromScaled (820367736888612659/1000000000000000000:ℚ) (7468860382197,7472167144635)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17181899427461,17226032172327)⟩,⟨powerIntervalFromScaled (58329262230162599/250000000000000000:ℚ) (1170563669445,1174378304122), powerIntervalFromScaled (335491614299542591/1000000000000000000:ℚ) (1999338145319,2004225612108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (11591833963/8565824000:ℚ) (18932943576585,18990306344746)⟩,⟨powerIntervalFromScaled (98718918672162599/250000000000000000:ℚ) (2542198023122,2547484228971), powerIntervalFromScaled (511919031541442591/1000000000000000000:ℚ) (3727193798766,3732777175478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900), powerIntervalFromScaled (443741869/302323200:ℚ) (22472446099739,22558848974592)⟩,⟨powerIntervalFromScaled (185447912658762599/250000000000000000:ℚ) (6438788912603,6443089690405), powerIntervalFromScaled (868773294526042591/1000000000000000000:ℚ) (8127410194958,8129966502581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17181899427461,17226032172327), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522)⟩,⟨powerIntervalFromScaled (255574406971811731/1000000000000000000:ℚ) (1338812944835,1342902304704), powerIntervalFromScaled (36181189718933941/100000000000000000:ℚ) (2234770892204,2239855665214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (18932943576585,18990306344746), powerIntervalFromScaled (1041916289/755808000:ℚ) (19686977013582,19750279574331)⟩,⟨powerIntervalFromScaled (430678821884211731/1000000000000000000:ℚ) (2889126496865,2894572423806), powerIntervalFromScaled (55233695717023941/100000000000000000:ℚ) (4168942957926,4174478848721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22472446099739,22558848974592), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23296961195319,23390528312826)⟩,⟨powerIntervalFromScaled (784629074199611731/1000000000000000000:ℚ) (6994268655512,6998062090239), powerIntervalFromScaled (91636183101973941/100000000000000000:ℚ) (8792032040772,8793748946014)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18107831758058,18158859426872)⟩,⟨powerIntervalFromScaled (297085824782860429/1000000000000000000:ℚ) (1671332813742,1675873876937), powerIntervalFromScaled (355191915222331363/1000000000000000000:ℚ) (2174765301142,2179803527971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19686977013582,19750279574331), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20069806818561,20136178211888)⟩,⟨powerIntervalFromScaled (486148866756360429/1000000000000000000:ℚ) (3453971092172,3459544625333), powerIntervalFromScaled (552923793723931363/1000000000000000000:ℚ) (4175473154411,4181007791233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23296961195319,23390528312826), powerIntervalFromScaled (77385073541/51394944000:ℚ) (23715083230742,23812337055887)⟩,⟨powerIntervalFromScaled (847147284930060429/1000000000000000000:ℚ) (7830982129498,7833886649213), powerIntervalFromScaled (920539678123831363/1000000000000000000:ℚ) (8851177487812,8852815918039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18107831758058,18158859426872), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408)⟩,⟨powerIntervalFromScaled (307693949664249227/1000000000000000000:ℚ) (1760035005734,1764678661467), powerIntervalFromScaled (366948522676864343/1000000000000000000:ℚ) (2281691215645,2286810677349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20069806818561,20136178211888), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20456517217618,20526023970962)⟩,⟨powerIntervalFromScaled (503891455714549227/1000000000000000000:ℚ) (3641367231475,3646950898039), powerIntervalFromScaled (571992747432264343/1000000000000000000:ℚ) (4389446166120,4394931285348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (23715083230742,23812337055887), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24137119771718,24238130563925)⟩,⟨powerIntervalFromScaled (868419096932649227/1000000000000000000:ℚ) (8122526738791,8125088917338), powerIntervalFromScaled (943203406728564343/1000000000000000000:ℚ) (9174237664788,9175436992294)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18739338108357,18795198695958)⟩,⟨powerIntervalFromScaled (317977647074418759/1000000000000000000:ℚ) (1847419791995,1852157874680), powerIntervalFromScaled (378382496177556387/1000000000000000000:ℚ) (2387252486973,2392444682087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20456517217618,20526023970962), powerIntervalFromScaled (72799263463/51394944000:ℚ) (20847112073724,20919821138145)⟩,⟨powerIntervalFromScaled (521413227654418759/1000000000000000000:ℚ) (3829526673263,3835105792112), powerIntervalFromScaled (590844740396256387/1000000000000000000:ℚ) (4604335017824,4609754484640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24137119771718,24238130563925), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24563074419727,24667912836507)⟩,⟨powerIntervalFromScaled (889473483064418759/1000000000000000000:ℚ) (8414444012538,8416647526138), powerIntervalFromScaled (965653910232456387/1000000000000000000:ℚ) (9497906788709,9498648903351)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18739338108357,18795198695958), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178)⟩,⟨powerIntervalFromScaled (327935429928792207/1000000000000000000:ℚ) (1933321769032,1938146555592), powerIntervalFromScaled (389492154706475501/1000000000000000000:ℚ) (2491278475152,2496535411588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (20847112073724,20919821138145), powerIntervalFromScaled (122414859/85658240:ℚ) (21241595219017,21317573966194)⟩,⟨powerIntervalFromScaled (538712826465492207/1000000000000000000:ℚ) (4018264387659,4023824853969), powerIntervalFromScaled (609478235708075501/1000000000000000000:ℚ) (4819951380599,4825289684606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24563074419727,24667912836507), powerIntervalFromScaled (9916753669/6424368000:ℚ) (24992950749659,25101687844008)⟩,⟨powerIntervalFromScaled (910309061065792207/1000000000000000000:ℚ) (8706569995105,8708399226950), powerIntervalFromScaled (987889623489475501/1000000000000000000:ℚ) (9822014427026,9822281967146)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (81/128:ℚ) (3790557634518,3807942254227)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19220446898379,19280057817367)⟩,⟨powerIntervalFromScaled (348828598184675437/1000000000000000000:ℚ) (2117583566214,2122575099509), powerIntervalFromScaled (95992213086122319/250000000000000000:ℚ) (2439382365471,2444607845642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21241595219017,21317573966194), powerIntervalFromScaled (147547482737/102789888000:ℚ) (21440296089348,21517935072918)⟩,⟨powerIntervalFromScaled (567051681834775437/1000000000000000000:ℚ) (4333672846711,4339172429063), powerIntervalFromScaled (151939144474897319/250000000000000000:ℚ) (4799896583419,4805243063615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (24992950749659,25101687844008), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25209360655331,25320073856223)⟩,⟨powerIntervalFromScaled (942187234898975437/1000000000000000000:ℚ) (9159673056773,9160892555996), powerIntervalFromScaled (246992614057522319/250000000000000000:ℚ) (9823199010861,9823464786416)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3790557634518,3807942254227), powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522)⟩ ![
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19220446898379,19280057817367), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19382242751018,19443127895859)⟩,⟨powerIntervalFromScaled (176837050108683291/500000000000000000:ℚ) (2161081530899,2166108793831), powerIntervalFromScaled (194582697849469829/500000000000000000:ℚ) (2488198531973,2493453647671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147547482737/102789888000:ℚ) (21440296089348,21517935072918), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21639970455319,21719286674599)⟩,⟨powerIntervalFromScaled (287829509657133291/500000000000000000:ℚ) (4430977913739,4436451564180), powerIntervalFromScaled (308390636786469829/500000000000000000:ℚ) (4905319315586,4910621406665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25209360655331,25320073856223), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25426752310229,25539459528057)⟩,⟨powerIntervalFromScaled (476282737956283291/500000000000000000:ℚ) (9308771938707,9309783290064), powerIntervalFromScaled (499399279459369829/500000000000000000:ℚ) (9982296598312,9982323425570)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522), powerIntervalFromScaled (83/128:ℚ) (3991723218542,4009052457765)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19382242751018,19443127895859), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19544752252238,19606923737573)⟩,⟨powerIntervalFromScaled (71687487698419743/200000000000000000:ℚ) (2204118120914,2209179426407), powerIntervalFromScaled (78855964087918439/200000000000000000:ℚ) (2536545900070,2541828933922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21639970455319,21719286674599), powerIntervalFromScaled (49615595537/34263296000:ℚ) (21840618787501,21921629293565)⟩,⟨powerIntervalFromScaled (116842041784439743/200000000000000000:ℚ) (4528333494024,4533777956267), powerIntervalFromScaled (125150075207758439/200000000000000000:ℚ) (5010819498637,5016073729049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25426752310229,25539459528057), powerIntervalFromScaled (32123402903/20557977600:ℚ) (25645126153921,25759845347795)⟩,⟨powerIntervalFromScaled (192577678882639743/200000000000000000:ℚ) (9457841756084,9458641384052), powerIntervalFromScaled (201914396292358439/200000000000000000:ℚ) (10141188158020,10141404134628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3991723218542,4009052457765), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19544752252238,19606923737573), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222)⟩,⟨powerIntervalFromScaled (181559219691299629/500000000000000000:ℚ) (2246675710565,2251769425267), powerIntervalFromScaled (199655966545218601/500000000000000000:ℚ) (2584406157217,2589715450373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49615595537/34263296000:ℚ) (21840618787501,21921629293565), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22042241554637,22124963450134)⟩,⟨powerIntervalFromScaled (296352546454449629/500000000000000000:ℚ) (4625719092284,4631131182042), powerIntervalFromScaled (317331854690818601/500000000000000000:ℚ) (5116376135778,5121579109550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (25645126153921,25759845347795), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25864482624386,25981231801981)⟩,⟨powerIntervalFromScaled (486577914775449629/500000000000000000:ℚ) (9606863606693,9607448022448), powerIntervalFromScaled (510145272283168601/500000000000000000:ℚ) (10300039521059,10300502066921)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (85/128:ℚ) (4198392010100,4215614574370)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19871913442160,19936694088323)⟩,⟨powerIntervalFromScaled (36771693133756947/100000000000000000:ℚ) (2288737128785,2293861672391), powerIntervalFromScaled (80852308497861449/200000000000000000:ℚ) (2631761432449,2637095383883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22042241554637,22124963450134), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22244839223651,22329289662629)⟩,⟨powerIntervalFromScaled (60114351552656947/100000000000000000:ℚ) (4723114594717,4728491199411), powerIntervalFromScaled (128704219983981449/200000000000000000:ℚ) (5221968602405,5227116998858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25864482624386,25981231801981), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26084822158030,26203619375427)⟩,⟨powerIntervalFromScaled (98336762250146947/100000000000000000:ℚ) (9755818843281,9756184644246), powerIntervalFromScaled (206190814239941449/200000000000000000:ℚ) (10458858305244,10459571096011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4198392010100,4215614574370), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19871913442160,19936694088323), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207)⟩,⟨powerIntervalFromScaled (93058186208007483/250000000000000000:ℚ) (2330285645895,2335439490454), powerIntervalFromScaled (4091284597337331/10000000000000000:ℚ) (2678594284025,2683951349827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22244839223651,22329289662629), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22448412259664,22534608447393)⟩,⟨powerIntervalFromScaled (152381330745282483/250000000000000000:ℚ) (4820500256143,4825838334596), powerIntervalFromScaled (6523223761523331/10000000000000000:ℚ) (5327576633945,5332667207387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26084822158030,26203619375427), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26306145189698,26427008551234)⟩,⟨powerIntervalFromScaled (248380904104757483/250000000000000000:ℚ) (9904689067560,9904832936948), powerIntervalFromScaled (10415623865364331/10000000000000000:ℚ) (10617625548543,10618592170563)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (87/128:ℚ) (4410579757183,4427642903456)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20201932940762,20269371613026)⟩,⟨powerIntervalFromScaled (5885401755019849/15625000000000000:ℚ) (2371304961215,2376486630410), powerIntervalFromScaled (51739062266150771/125000000000000000:ℚ) (2724887687842,2730266380480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22448412259664,22534608447393), powerIntervalFromScaled (151445394359/102789888000:ℚ) (22652961126009,22740920318810)⟩,⟨powerIntervalFromScaled (19307823855830323/31250000000000000:ℚ) (4917856687873,4923153269989), powerIntervalFromScaled (82633421088450771/125000000000000000:ℚ) (5433180314369,5438209893780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26306145189698,26427008551234), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26528452152685,26651399810796)⟩,⟨powerIntervalFromScaled (31363239262186573/31250000000000000:ℚ) (10053374830797,10053456124453), powerIntervalFromScaled (131514414738275771/125000000000000000:ℚ) (10776322530696,10777546481453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4410579757183,4427642903456), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20201932940762,20269371613026), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763)⟩,⟨powerIntervalFromScaled (9525391704901951/25000000000000000:ℚ) (2411779191439,2416987259844), powerIntervalFromScaled (418613473138530273/1000000000000000000:ℚ) (2770625026529,2776023914095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (22652961126009,22740920318810), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22858486284247,22948225789315)⟩,⟨powerIntervalFromScaled (15652962168019451/25000000000000000:ℚ) (5015164846245,5020417032672), powerIntervalFromScaled (669755910293730273/1000000000000000000:ℚ) (5538760065308,5543725554004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26528452152685,26651399810796), powerIntervalFromScaled (819326371/513949440:ℚ) (26751743478747,26876793633819)⟩,⟨powerIntervalFromScaled (25341689734709451/25000000000000000:ℚ) (10201792493268,10202102096561), powerIntervalFromScaled (1062612694744130273/1000000000000000000:ℚ) (10934930767817,10936415456372)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (89/128:ℚ) (4628301884959,4645151448016)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20534813203479,20604959036238)⟩,⟨powerIntervalFromScaled (24080153046205231/62500000000000000:ℚ) (2451692859718,2456925952036), powerIntervalFromScaled (423231202333367147/1000000000000000000:ℚ) (2815790079200,2821207784636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22858486284247,22948225789315), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23064988194180,23156525369414)⟩,⟨powerIntervalFromScaled (39645596548961481/62500000000000000:ℚ) (5112406021788,5117610983565), powerIntervalFromScaled (678387835650967147/1000000000000000000:ℚ) (5644296635752,5649195011044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26751743478747,26876793633819), powerIntervalFromScaled (164514926137/102789888000:ℚ) (26976019598113,27103190498331)⟩,⟨powerIntervalFromScaled (63978454014586481/62500000000000000:ℚ) (10350068323750,10350609298883), powerIntervalFromScaled (1073054348542667147/1000000000000000000:ℚ) (11093432007202,11095180754645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4628301884959,4645151448016), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20534813203479,20604959036238), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120)⟩,⟨powerIntervalFromScaled (389465892083319647/1000000000000000000:ℚ) (2491030885404,2496287675689), powerIntervalFromScaled (427765505347058529/1000000000000000000:ℚ) (2860367011797,2865802212102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23064988194180,23156525369414), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23272467313865,23365819567695)⟩,⟨powerIntervalFromScaled (642483391153419647/1000000000000000000:ℚ) (5209561828929,5214716807129), powerIntervalFromScaled (686962981504558529/1000000000000000000:ℚ) (5749771092268,5754599405103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (26976019598113,27103190498331), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27201280939496,27330590880698)⟩,⟨powerIntervalFromScaled (1033586531546719647/1000000000000000000:ℚ) (10498184948454,10498960273708), powerIntervalFromScaled (1083440112804858529/1000000000000000000:ℚ) (11251808222341,11253824262238)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120), powerIntervalFromScaled (291352211413/205579776000:ℚ) (20870556668809,20943459063932)⟩,⟨powerIntervalFromScaled (393565838170674163/1000000000000000000:ℚ) (2529778574420,2535057785275), powerIntervalFromScaled (432216203829341951/1000000000000000000:ℚ) (2904340368000,2909791793424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23272467313865,23365819567695), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23480924099629,23576108890848)⟩,⟨powerIntervalFromScaled (650579881150574163/1000000000000000000:ℚ) (5306614196283,5311716501635), powerIntervalFromScaled (695481186520941951/1000000000000000000:ℚ) (5855164809741,5859920184337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27201280939496,27330590880698), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27427527930108,27558995255628)⟩,⟨powerIntervalFromScaled (1043461243713674163/1000000000000000000:ℚ) (10646125215531,10647137785737), powerIntervalFromScaled (1093769822998941951/1000000000000000000:ℚ) (11410041608116,11412328086964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (20870556668809,20943459063932), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062)⟩,⟨powerIntervalFromScaled (15903285148545741/40000000000000000:ℚ) (2567921610182,2573222011950), powerIntervalFromScaled (87316624280536289/200000000000000000:ℚ) (2947695060657,2953161493876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23480924099629,23576108890848), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23690359006081,23787393843678)⟩,⟨powerIntervalFromScaled (26344754871825741/40000000000000000:ℚ) (5403545357403,5408592369909), powerIntervalFromScaled (140788458252856289/200000000000000000:ℚ) (5960459462567,5965139096035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27427527930108,27558995255628), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27654760995665,27788404096194)⟩,⟨powerIntervalFromScaled (42131170193741741/40000000000000000:ℚ) (10793872190360,10795124817377), powerIntervalFromScaled (220808663303176289/200000000000000000:ℚ) (11568114576209,11570674553897)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21209165758563,21284874383771)⟩,⟨powerIntervalFromScaled (50189325894641109/125000000000000000:ℚ) (2605446045074,2610766455004), powerIntervalFromScaled (440866083619087633/1000000000000000000:ℚ) (2990416363694,2995896638976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23690359006081,23787393843678), powerIntervalFromScaled (155343305981/102789888000:ℚ) (23900772486128,23999674929120)⟩,⟨powerIntervalFromScaled (83325027721716109/125000000000000000:ℚ) (5500337842021,5505327010565), powerIntervalFromScaled (712346138153987633/1000000000000000000:ℚ) (6065637016271,6070238178229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27654760995665,27788404096194), powerIntervalFromScaled (11140902259/6852659200:ℚ) (27882980560401,28018817873838)⟩,⟨powerIntervalFromScaled (132880052591516109/125000000000000000:ℚ) (10941409151024,10942904564218), powerIntervalFromScaled (1114260432625787633/1000000000000000000:ℚ) (11726009750641,11728846200906)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21209165758563,21284874383771), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197)⟩,⟨powerIntervalFromScaled (40536311864110751/100000000000000000:ℚ) (2642338292399,2647677573804), powerIntervalFromScaled (27816557369945719/62500000000000000:ℚ) (3032489904485,3037982906837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (23900772486128,23999674929120), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24112164990986,24212952648254)⟩,⟨powerIntervalFromScaled (67452379139760751/100000000000000000:ℚ) (5596974467720,5601903309663), powerIntervalFromScaled (45043285714051969/62500000000000000:ℚ) (6170679719559,6175199751736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (27882980560401,28018817873838), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28112187047082,28250237058386)⟩,⟨powerIntervalFromScaled (107274459882490751/100000000000000000:ℚ) (11088719583954,11090460430678), powerIntervalFromScaled (70276313277376969/62500000000000000:ℚ) (11883709963518,11886825774410)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21550642878103,21629207665369)⟩,⟨powerIntervalFromScaled (409127509965810677/1000000000000000000:ℚ) (2678585118815,2683942180216), powerIntervalFromScaled (89835890718526961/200000000000000000:ℚ) (3073901656658,3079406320963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24112164990986,24212952648254), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24324536970197,24427227500318)⟩,⟨powerIntervalFromScaled (682389442573310677/1000000000000000000:ℚ) (5693438332015,5698304432784), powerIntervalFromScaled (145796287417506961/200000000000000000:ℚ) (6275570096736,6280006412569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28112187047082,28250237058386), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28342380877010,28482662118059)⟩,⟨powerIntervalFromScaled (1082391648182910677/1000000000000000000:ℚ) (11235787179750,11237776025830), powerIntervalFromScaled (226904979772326961/200000000000000000:ℚ) (12041198250910,12044596225259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21550642878103,21629207665369), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211)⟩,⟨powerIntervalFromScaled (412807629556337463/1000000000000000000:ℚ) (2714173637186,2719547431441), powerIntervalFromScaled (226604760869518523/500000000000000000:ℚ) (3114637933277,3120153243421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24324536970197,24427227500318), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24537888871636,24642499982724)⟩,⟨powerIntervalFromScaled (690197038765737463/1000000000000000000:ℚ) (5789712804819,5794513817488), powerIntervalFromScaled (368606291445168523/500000000000000000:ℚ) (6380290940479,6384641024704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28342380877010,28482662118059), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28573562470041,28716093519487)⟩,⟨powerIntervalFromScaled (1091981429447037463/1000000000000000000:ℚ) (11382595829130,11384835159347), powerIntervalFromScaled (572285968283318523/500000000000000000:ℚ) (12198457848887,12202140704770)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21894990416580,21976461560549)⟩,⟨powerIntervalFromScaled (26025207964384353/62500000000000000:ℚ) (2749091299863,2754480823285), powerIntervalFromScaled (457154955230543423/1000000000000000000:ℚ) (3154685380425,3160210368405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24537888871636,24642499982724), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24752221141533,24858770591074)⟩,⟨powerIntervalFromScaled (43621652810359353/62500000000000000:ℚ) (5885781521263,5890515166129), powerIntervalFromScaled (745385858283043423/1000000000000000000:ℚ) (6484825304971,6489086713202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28573562470041,28716093519487), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28805732244589,28950531727716)⟩,⟨powerIntervalFromScaled (68844612800390603/62500000000000000:ℚ) (11529129619055,11531621837637), powerIntervalFromScaled (1154561971947243423/1000000000000000000:ℚ) (12355472189701,12359442560913)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21894990416580,21976461560549), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22068241335153,22151184562123)⟩,⟨powerIntervalFromScaled (20995722758173327/50000000000000000:ℚ) (2783325892319,2788730183785), powerIntervalFromScaled (46101558867588551/100000000000000000:ℚ) (3194030971122,3199564716154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24752221141533,24858770591074), powerIntervalFromScaled (26431927611/17131648000:ℚ) (24967534224476,25076039819169)⟩,⟨powerIntervalFromScaled (35281876382938327/50000000000000000:ℚ) (5981628374867,5986292439017), powerIntervalFromScaled (75350111438048551/100000000000000000:ℚ) (6589156499322,6593326857629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28805732244589,28950531727716), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29038890617642,29185977206225)⟩,⟨powerIntervalFromScaled (55549431898218327/50000000000000000:ℚ) (11675372828970,11678120260077), powerIntervalFromScaled (116449485308608551/100000000000000000:ℚ) (12512224898104,12516485334630)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22068241335153,22151184562123), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22242210747163,22326638703592)⟩,⟨powerIntervalFromScaled (105835216465212837/250000000000000000:ℚ) (2816865527173,2822283667222), powerIntervalFromScaled (232395629192536743/500000000000000000:ℚ) (3232661999589,3238203627198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (24967534224476,25076039819169), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25183828563431,25294308159027)⟩,⟨powerIntervalFromScaled (178317538698287837/250000000000000000:ℚ) (6077237511013,6081829847882), powerIntervalFromScaled (380779101964286743/500000000000000000:ℚ) (6693268081316,6697345085793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29038890617642,29185977206225), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29273038004768,29422430416932)⟩,⟨powerIntervalFromScaled (280101448527437837/250000000000000000:ℚ) (11821309927199,11824314815416), powerIntervalFromScaled (587185214859536743/500000000000000000:ℚ) (12668699787790,12673252756281)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22242210747163,22326638703592), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539)⟩,⟨powerIntervalFromScaled (426682414124174169/1000000000000000000:ℚ) (2849698638534,2855129748449), powerIntervalFromScaled (234240901167299719/500000000000000000:ℚ) (3270566075805,3276114756909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25183828563431,25294308159027), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25401104599752,25513576100897)⟩,⟨powerIntervalFromScaled (720844195750974169/1000000000000000000:ℚ) (6172593320729,6177111849660), powerIntervalFromScaled (384778490635199719/500000000000000000:ℚ) (6797143851419,6801125267747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29273038004768,29422430416932), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29508174820127,29659891820208)⟩,⟨powerIntervalFromScaled (1129765139884674169/1000000000000000000:ℚ) (11966925567455,11970190078282), powerIntervalFromScaled (592094276600749719/500000000000000000:ℚ) (12824880857966,12829728742214)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22592306227262,22679741711485)⟩,⟨powerIntervalFromScaled (429938956022877127/1000000000000000000:ℚ) (2881813976670,2887257217560), powerIntervalFromScaled (59010882516918121/125000000000000000:ℚ) (3307731120386,3313286070367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25401104599752,25513576100897), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25619362773191,25733844133268)⟩,⟨powerIntervalFromScaled (728359521318677127/1000000000000000000:ℚ) (6267680434750,6272123140539), powerIntervalFromScaled (97187162789205621/125000000000000000:ℚ) (6900767847061,6904651510067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29508174820127,29659891820208), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29744301476483,29898361874889)⟩,⟨powerIntervalFromScaled (1139066543356177127/1000000000000000000:ℚ) (12112204585477,12115730805826), powerIntervalFromScaled (149243634559468121/125000000000000000:ℚ) (12980752290046,12985897391462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22592306227262,22679741711485), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22768432880818,22857391227889)⟩,⟨powerIntervalFromScaled (433110349065403357/1000000000000000000:ℚ) (2913200602976,2918655174842), powerIntervalFromScaled (475606872999427107/1000000000000000000:ℚ) (3344145359718,3349705837490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25619362773191,25733844133268), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25838603521916,25955112742889)⟩,⟨powerIntervalFromScaled (735816003658303357/1000000000000000000:ℚ) (6362483717835,6366848650278), powerIntervalFromScaled (785379024499427107/1000000000000000000:ℚ) (7004124337170,7007908150381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29744301476483,29898361874889), powerIntervalFromScaled (1695690209/1007744000:ℚ) (29981418385210,30137841038284)⟩,⟨powerIntervalFromScaled (1148309873987503357/1000000000000000000:ℚ) (12257131995784,12260921934469), powerIntervalFromScaled (1203651854038927107/1000000000000000000:ℚ) (13136298444449,13141742982546)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22768432880818,22857391227889), powerIntervalFromScaled (304736940169/205579776000:ℚ) (22945279198754,23035773184161)⟩,⟨powerIntervalFromScaled (109049113042854381/250000000000000000:ℚ) (2943847885234,2949313026030), powerIntervalFromScaled (479041083709697457/1000000000000000000:ℚ) (3379797321375,3385362628438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25838603521916,25955112742889), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26058827282517,26177382414777)⟩,⟨powerIntervalFromScaled (185803379070304381/250000000000000000:ℚ) (6456988263354,6461273536790), powerIntervalFromScaled (793202006771297457/1000000000000000000:ℚ) (7107197816941,7110879752128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (29981418385210,30137841038284), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30219525956305,30378329766187)⟩,⟨powerIntervalFromScaled (289373750652654381/250000000000000000:ℚ) (12401692988537,12405748576776), powerIntervalFromScaled (1213296741912297457/1000000000000000000:ℚ) (13291503857511,13297249970382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (22945279198754,23035773184161), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668)⟩,⟨powerIntervalFromScaled (87839425128797607/200000000000000000:ℚ) (2973745493131,2979220477814), powerIntervalFromScaled (120597384147332679/250000000000000000:ℚ) (3414675829776,3420245309266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26058827282517,26177382414777), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26280034490022,26400653632230)⟩,⟨powerIntervalFromScaled (150110386804057607/200000000000000000:ℚ) (6551179388089,6555383180929), powerIntervalFromScaled (200241527386382679/250000000000000000:ℚ) (7209973002818,7213551099545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30219525956305,30378329766187), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30458624598396,30619828512888)⟩,⟨powerIntervalFromScaled (233324360279817607/200000000000000000:ℚ) (12545872926511,12550196018416), powerIntervalFromScaled (305720899402832679/250000000000000000:ℚ) (13446353238505,13452402983308)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23301131988194,23394735704738)⟩,⟨powerIntervalFromScaled (110528057786021581/250000000000000000:ℚ) (3002883394046,3008367533620), powerIntervalFromScaled (485652077471664279/1000000000000000000:ℚ) (3448770002076,3454343037803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26280034490022,26400653632230), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26502225577908,26624926876845)⟩,⟨powerIntervalFromScaled (189457783251246581/250000000000000000:ℚ) (6645042627275,6649163181540), powerIntervalFromScaled (808671194682364279/1000000000000000000:ℚ) (7312434827705,7315907192866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30458624598396,30619828512888), powerIntervalFromScaled (58303119043/34263296000:ℚ) (30698714718753,30862337731185)⟩,⟨powerIntervalFromScaled (293922535960596581/250000000000000000:ℚ) (12689657342168,12694249715248), powerIntervalFromScaled (1232412280116364279/1000000000000000000:ℚ) (13600831466749,13607186820193)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23301131988194,23394735704738), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23480139037556,23575316910670)⟩,⟨powerIntervalFromScaled (55617703958059171/125000000000000000:ℚ) (3031251849070,3036744489623), powerIntervalFromScaled (244414276836164687/500000000000000000:ℚ) (3482069244296,3487645259779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26502225577908,26624926876845), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26725400978111,26850202628526)⟩,⟨powerIntervalFromScaled (95631373829484171/125000000000000000:ℚ) (6738563729842,6742599350686), powerIntervalFromScaled (408158562728964687/500000000000000000:ℚ) (7414568436364,7417933243718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (30698714718753,30862337731185), powerIntervalFromScaled (87779504533/51394944000:ℚ) (30939796723297,31105857872392)⟩,⟨powerIntervalFromScaled (148087488090046671/125000000000000000:ℚ) (12833031934826,12837895290486), powerIntervalFromScaled (620941324922264687/500000000000000000:ℚ) (13754923588822,13761586447649)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23480139037556,23575316910670), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23659866907029,23756631839742)⟩,⟨powerIntervalFromScaled (223842595752363331/500000000000000000:ℚ) (3058841409258,3064341930992), powerIntervalFromScaled (491918813961294967/1000000000000000000:ℚ) (3514563247658,3520141705152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26725400978111,26850202628526), powerIntervalFromScaled (54812811033/34263296000:ℚ) (26949561121040,27076481365498)⟩,⟨powerIntervalFromScaled (386105692780113331/500000000000000000:ℚ) (6831728653860,6835677709096), powerIntervalFromScaled (823903766536894967/1000000000000000000:ℚ) (7516359181005,7519614670709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (30939796723297,31105857872392), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31181871016608,31350389386349)⟩,⟨powerIntervalFromScaled (596825480039413331/500000000000000000:ℚ) (12975982567926,12981118531965), powerIntervalFromScaled (1251294568621994967/1000000000000000000:ℚ) (13908614815857,13915586997334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23659866907029,23756631839742), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215)⟩,⟨powerIntervalFromScaled (450342776247305501/1000000000000000000:ℚ) (3085642912110,3091150728359), powerIntervalFromScaled (9898454170706021/20000000000000000:ℚ) (3546241985125,3551822384637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (26949561121040,27076481365498), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27174706435587,27303763564320)⟩,⟨powerIntervalFromScaled (779312197648405501/1000000000000000000:ℚ) (6924523562171,6928384481792), powerIntervalFromScaled (16628619678916021/20000000000000000:ℚ) (7617792617054,7620937095191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31181871016608,31350389386349), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31424938001938,31595932721435)⟩,⟨powerIntervalFromScaled (1202543187205205501/1000000000000000000:ℚ) (13118495266380,13123905389491), powerIntervalFromScaled (25212957993146021/20000000000000000:ℚ) (14061890520936,14069173763338)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24021486251802,24121464139341)⟩,⟨powerIntervalFromScaled (226457126366809207/500000000000000000:ℚ) (3111647478245,3117162034496), powerIntervalFromScaled (99568017798454139/200000000000000000:ℚ) (3577095708142,3582677586446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27174706435587,27303763564320), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27400837349138,27532049699898)⟩,⟨powerIntervalFromScaled (393176653985359207/500000000000000000:ℚ) (7016934818201,7020706093897), powerIntervalFromScaled (167779729009594139/200000000000000000:ℚ) (7718854499102,7721886337205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31424938001938,31595932721435), powerIntervalFromScaled (177507964877/102789888000:ℚ) (31668998081215,31842488324577)⟩,⟨powerIntervalFromScaled (605688232302909207/500000000000000000:ℚ) (13260556214015,13266241972288), powerIntervalFromScaled (253988501503174139/200000000000000000:ℚ) (14214736236561,14222332199664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24021486251802,24121464139341), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24203378297561,24304982143372)⟩,⟨powerIntervalFromScaled (455399489041354443/1000000000000000000:ℚ) (3136846508292,3142367281191), powerIntervalFromScaled (500670808305258263/1000000000000000000:ℚ) (3607114943556,3612697873199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27400837349138,27532049699898), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27627954287584,27761340245493)⟩,⟨powerIntervalFromScaled (793334598774954443/1000000000000000000:ℚ) (7108948981941,7112629166612), powerIntervalFromScaled (846306618517358263/1000000000000000000:ℚ) (7819530776990,7822448411566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (31668998081215,31842488324577), powerIntervalFromScaled (89078808407/51394944000:ℚ) (31914051655059,32090056641258)⟩,⟨powerIntervalFromScaled (1220150671982654443/1000000000000000000:ℚ) (13402151751087,13408114546511), powerIntervalFromScaled (1279178258093858263/1000000000000000000:ℚ) (14367137652200,14375047917772)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24203378297561,24304982143372), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179)⟩,⟨powerIntervalFromScaled (220924659400289277/500000000000000000:ℚ) (3000251710665,3005735041070), powerIntervalFromScaled (521913550658976379/1000000000000000000:ℚ) (3834944064274,3840522841140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27627954287584,27761340245493), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28085147935330,28222936451658)⟩,⟨powerIntervalFromScaled (392153458901439277/500000000000000000:ℚ) (6990036317487,6993833877537), powerIntervalFromScaled (876784852206876379/1000000000000000000:ℚ) (8238120255514,8240542279224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (31914051655059,32090056641258), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32407140882410,32588233190022)⟩,⟨powerIntervalFromScaled (606458327275189277/500000000000000000:ℚ) (13285376444389,13291110598763), powerIntervalFromScaled (1313314526043276379/1000000000000000000:ℚ) (14934925579684,14944028270770)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179), powerIntervalFromScaled (158503137431/102789888000:ℚ) (24938168916185,25046407198859)⟩,⟨powerIntervalFromScaled (3568556467113759/8000000000000000:ℚ) (3042584682082,3048080605859), powerIntervalFromScaled (52728753385448253/100000000000000000:ℚ) (3893287389051,3898861750657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28085147935330,28222936451658), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28546290756493,28688555936539)⟩,⟨powerIntervalFromScaled (6381211971248159/8000000000000000:ℚ) (7166038686026,7169661445090), powerIntervalFromScaled (89150240762248253/100000000000000000:ℚ) (8442749513435,8444917424839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32407140882410,32588233190022), powerIntervalFromScaled (30126037427/17131648000:ℚ) (32904208863038,33090465903125)⟩,⟨powerIntervalFromScaled (9838806328912159/8000000000000000:ℚ) (13559249248775,13565522075002), powerIntervalFromScaled (133169340428108253/100000000000000000:ℚ) (15243528186613,15253292847068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (24938168916185,25046407198859), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25309901626584,25421535926027)⟩,⟨powerIntervalFromScaled (22497107929320769/50000000000000000:ℚ) (3081597908482,3087104646516), powerIntervalFromScaled (532312698891930403/1000000000000000000:ℚ) (3948099341729,3953668346903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28546290756493,28688555936539), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29011386105530,29158202428357)⟩,⟨powerIntervalFromScaled (40537717130860769/50000000000000000:ℚ) (7340216154740,7343659475876), powerIntervalFromScaled (905979349124930403/1000000000000000000:ℚ) (8645601567609,8647510157119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (32904208863038,33090465903125), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33405258755572,33596758293510)⟩,⟨powerIntervalFromScaled (62327307663585769/50000000000000000:ℚ) (13831007506688,13837823168945), powerIntervalFromScaled (1349834935640230403/1000000000000000000:ℚ) (15550122246270,15560553986784)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25309901626584,25421535926027), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25684528918292,25799612096895)⟩,⟨powerIntervalFromScaled (113366531199396963/250000000000000000:ℚ) (3117237533492,3122753495454), powerIntervalFromScaled (134246981452434343/250000000000000000:ℚ) (3999315078326,4004878035212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29011386105530,29158202428357), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29480437314020,29631879630187)⟩,⟨powerIntervalFromScaled (205903643173046963/250000000000000000:ℚ) (7512470861991,7515730566083), powerIntervalFromScaled (230053669784734343/250000000000000000:ℚ) (8846571931069,8848216493558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33405258755572,33596758293510), powerIntervalFromScaled (18335483231/10278988800:ℚ) (33910293698495,34107113851969)⟩,⟨powerIntervalFromScaled (315750459424096963/250000000000000000:ℚ) (14100549895268,14107911996500), powerIntervalFromScaled (341934525329284343/250000000000000000:ℚ) (15854599577633,15865702901120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25684528918292,25799612096895), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480)⟩,⟨powerIntervalFromScaled (456640479594716383/1000000000000000000:ℚ) (3149453961341,3154977729105), powerIntervalFromScaled (135328028521657749/250000000000000000:ℚ) (4046873825144,4052430274665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29480437314020,29631879630187), powerIntervalFromScaled (4322097707/2569747200:ℚ) (29953447690992,30109591220324)⟩,⟨powerIntervalFromScaled (836231319167516383/1000000000000000000:ℚ) (7682707699691,7685780057402), powerIntervalFromScaled (233551854642757749/250000000000000000:ℚ) (9045558831140,9046935158000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (33910293698495,34107113851969), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34419316810419,34621536047437)⟩,⟨powerIntervalFromScaled (1279216957615016383/1000000000000000000:ℚ) (14367777337848,14375688927869), powerIntervalFromScaled (346350475320582749/250000000000000000:ℚ) (16156854251469,16168633061005)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26442476104352,26564616610795)⟩,⟨powerIntervalFromScaled (459464262143639583/1000000000000000000:ℚ) (3178201805699,3183732116586), powerIntervalFromScaled (545284181986164861/1000000000000000000:ℚ) (4090718823213,4096268522379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (29953447690992,30109591220324), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30430420523252,30591340852632)⟩,⟨powerIntervalFromScaled (848603730302639583/1000000000000000000:ℚ) (7850834221827,7853715945497), powerIntervalFromScaled (947956606169864861/1000000000000000000:ℚ) (9242463121985,9243567493124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34419316810419,34621536047437), powerIntervalFromScaled (92976720029/51394944000:ℚ) (34932331190350,35140028327285)⟩,⟨powerIntervalFromScaled (1295190642245339583/1000000000000000000:ℚ) (14632592943894,14641056527506), powerIntervalFromScaled (1402825353635164861/1000000000000000000:ℚ) (16456782531117,16469240137895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26442476104352,26564616610795), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26825800394097,26951549837045)⟩,⟨powerIntervalFromScaled (230968263830370211/500000000000000000:ℚ) (3203439847579,3208975577441), powerIntervalFromScaled (274451532967105947/500000000000000000:ℚ) (4130797280484,4136340185543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30430420523252,30591340852632), powerIntervalFromScaled (43870629007/25697472000:ℚ) (30911359075692,31077132156890)⟩,⟨powerIntervalFromScaled (430365484775370211/500000000000000000:ℚ) (8016760559622,8019448795107), powerIntervalFromScaled (480730648959355947/500000000000000000:ℚ) (9437188203257,9438017379043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (34932331190350,35140028327285), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35449339917945,35662594117604)⟩,⟨powerIntervalFromScaled (655461018130270211/500000000000000000:ℚ) (14894901952458,14903919497574), powerIntervalFromScaled (710003746995055947/500000000000000000:ℚ) (16754282816658,16767421947966)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26825800394097,26951549837045), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (213600019704737231/500000000000000000:ℚ) (2854795612457,2860228684163), powerIntervalFromScaled (591452725173007459/1000000000000000000:ℚ) (4611320076326,4616737149970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (30911359075692,31077132156890), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (417877953784487231/500000000000000000:ℚ) (7676270795130,7679350341450), powerIntervalFromScaled (1024109110740207459/1000000000000000000:ℚ) (10356822348210,10357373939735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35449339917945,35662594117604), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (644776995897137231/500000000000000000:ℚ) (14538970258565,14547237850306), powerIntervalFromScaled (1490019675472607459/1000000000000000000:ℚ) (17984002091247,18000042120477)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T6Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T6Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T6Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T6Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T6Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T6Pack4Fast.wy smallRowParametersB1T6Pack4Fast.wz smallRowParametersB1T6Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T7Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6735479273129/8000000000000:ℚ),(5257807273129/8000000000000:ℚ),(-43501/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (912866259338042591/1000000000000000000:ℚ) (8742643590295,8744425563256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (878599358758542591/1000000000000000000:ℚ) (8263261363499,8265652577604)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112), powerIntervalFromScaled (7463809213/25697472000:ℚ) (727291767329,736339282961)⟩,⟨powerIntervalFromScaled (792830048825490937/1000000000000000000:ℚ) (7102286045976,7105972887625), powerIntervalFromScaled (886757021999429217/1000000000000000000:ℚ) (8376594590072,8378845484585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984)⟩,⟨powerIntervalFromScaled (676569385823190937/1000000000000000000:ℚ) (5622010490674,5626923289314), powerIntervalFromScaled (785453355221829217/1000000000000000000:ℚ) (7005101418188,7008884276387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1471317666378,1484678305755)⟩,⟨powerIntervalFromScaled (717996146546090937/1000000000000000000:ℚ) (6136680906821,6141227496862), powerIntervalFromScaled (826025978428129217/1000000000000000000:ℚ) (7544912894559,7548137342816)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (727291767329,736339282961), powerIntervalFromScaled (16410832111/51394944000:ℚ) (889048872002,899256391411)⟩,⟨powerIntervalFromScaled (21016985625685781/25000000000000000:ℚ) (7743017445137,7746022054130), powerIntervalFromScaled (443958257559797671/500000000000000000:ℚ) (8392743510141,8394974220625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2112871799720,2128421843293)⟩,⟨powerIntervalFromScaled (17944071995980781/25000000000000000:ℚ) (6133742521933,6138291393886), powerIntervalFromScaled (386120172550447671/500000000000000000:ℚ) (6832106285061,6836054985480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1471317666378,1484678305755), powerIntervalFromScaled (437175413/1007744000:ℚ) (1702502180242,1716779906808)⟩,⟨powerIntervalFromScaled (18973176837193281/25000000000000000:ℚ) (6659211620644,6663319434509), powerIntervalFromScaled (406756962607347671/500000000000000000:ℚ) (7377070681226,7380475226997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (889048872002,899256391411), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444)⟩,⟨powerIntervalFromScaled (851196523635627301/1000000000000000000:ℚ) (7886215283563,7889056190933), powerIntervalFromScaled (448906044239110959/500000000000000000:ℚ) (8530970838933,8533026866936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2112871799720,2128421843293), powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374)⟩,⟨powerIntervalFromScaled (721963555542627301/1000000000000000000:ℚ) (6186726297033,6191233695859), powerIntervalFromScaled (387714897853210959/500000000000000000:ℚ) (6873737632887,6877647023499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1702502180242,1716779906808), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1951575455486,1966674951235)⟩,⟨powerIntervalFromScaled (762466686556527301/1000000000000000000:ℚ) (6705040139632,6709106433306), powerIntervalFromScaled (408233378827110959/500000000000000000:ℚ) (7416571749404,7419934425640)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444), powerIntervalFromScaled (37271305277/102789888000:ℚ) (1164070609552,1175939780459)⟩,⟨powerIntervalFromScaled (173546697952092283/200000000000000000:ℚ) (8113076695403,8115650222224), powerIntervalFromScaled (446037347827984819/500000000000000000:ℚ) (8450739021401,8452896857698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2482182435296,2498551215739)⟩,⟨powerIntervalFromScaled (147094469246492283/200000000000000000:ℚ) (6358104333611,6362472906159), powerIntervalFromScaled (381660422586384819/500000000000000000:ℚ) (6716114335998,6720170525227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1951575455486,1966674951235), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2082864077500,2098334849078)⟩,⟨powerIntervalFromScaled (155098796579712283/200000000000000000:ℚ) (6874576291665,6878484886452), powerIntervalFromScaled (401860987495034819/500000000000000000:ℚ) (7246566943111,7250107529769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (37271305277/102789888000:ℚ) (1164070609552,1175939780459), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1264470059472,1276864553482)⟩,⟨powerIntervalFromScaled (217467016173409451/250000000000000000:ℚ) (8142510170421,8145048296640), powerIntervalFromScaled (17881137044907429/20000000000000000:ℚ) (8478429973237,8480552801590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2482182435296,2498551215739), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176)⟩,⟨powerIntervalFromScaled (183666696781059451/250000000000000000:ℚ) (6347842525445,6352219609602), powerIntervalFromScaled (15244913393419429/20000000000000000:ℚ) (6702175605093,6706244507948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2082864077500,2098334849078), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2218676367128,2234490022861)⟩,⟨powerIntervalFromScaled (193526379438934451/250000000000000000:ℚ) (6856442189310,6860367957424), powerIntervalFromScaled (16043550109011429/20000000000000000:ℚ) (7226051265208,7229612915729)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1264470059472,1276864553482), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1369267148449,1382169666492)⟩,⟨powerIntervalFromScaled (43549422568217179/50000000000000000:ℚ) (8157972797850,8160492262047), powerIntervalFromScaled (55939139023906437/62500000000000000:ℚ) (8491982813354,8494088457734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2745902090191,2762693842338)⟩,⟨powerIntervalFromScaled (36646801688987179/50000000000000000:ℚ) (6325812944491,6330208216016), powerIntervalFromScaled (47515300878050187/62500000000000000:ℚ) (6676261025271,6680353448194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2218676367128,2234490022861), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2359028529736,2375155232088)⟩,⟨powerIntervalFromScaled (38584494740237179/50000000000000000:ℚ) (6824929584959,6828885023096), powerIntervalFromScaled (49975349601056437/62500000000000000:ℚ) (7191929279164,7195525767839)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1369267148449,1382169666492), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486)⟩,⟨powerIntervalFromScaled (871095647137376161/1000000000000000000:ℚ) (8159452717430,8161970393165), powerIntervalFromScaled (55936497465914339/62500000000000000:ℚ) (8491391760182,8493498154657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2745902090191,2762693842338), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063)⟩,⟨powerIntervalFromScaled (730281992679676161/1000000000000000000:ℚ) (6292079336646,6296502232784), powerIntervalFromScaled (47332529080026839/62500000000000000:ℚ) (6638443715683,6642570187901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2359028529736,2375155232088), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2503936357215,2520344855460)⟩,⟨powerIntervalFromScaled (768248487339976161/1000000000000000000:ℚ) (6780115984325,6784113235796), powerIntervalFromScaled (49750488832870589/62500000000000000:ℚ) (7144284257839,7147928980896)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1592133083892,1605992878636)⟩,⟨powerIntervalFromScaled (870190824152023191/1000000000000000000:ℚ) (8146963655645,8149496411459), powerIntervalFromScaled (893931410183684173/1000000000000000000:ℚ) (8476676670227,8478801719239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3023726116647,3040834069810)⟩,⟨powerIntervalFromScaled (726706705034623191/1000000000000000000:ℚ) (6246728223216,6251187825405), powerIntervalFromScaled (753474968622184173/1000000000000000000:ℚ) (6588819505819,6592990162272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2503936357215,2520344855460), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2653415249889,2670072911146)⟩,⟨powerIntervalFromScaled (763782820901023191/1000000000000000000:ℚ) (6722106315583,6726157026002), powerIntervalFromScaled (791385948984184173/1000000000000000000:ℚ) (7083226802424,7086932633947)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1592133083892,1605992878636), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075)⟩,⟨powerIntervalFromScaled (434137668072958627/500000000000000000:ℚ) (8120544923744,8123109483574), powerIntervalFromScaled (891870143190589277/1000000000000000000:ℚ) (8447883058762,8450044497864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3023726116647,3040834069810), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548)⟩,⟨powerIntervalFromScaled (361106178349308627/500000000000000000:ℚ) (6189869058486,6194373975648), powerIntervalFromScaled (748710839915089277/1000000000000000000:ℚ) (6527507110919,6531731575844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2653415249889,2670072911146), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2807480236694,2824353075466)⟩,⟨powerIntervalFromScaled (379147291053408627/500000000000000000:ℚ) (6651033198443,6655148371719), powerIntervalFromScaled (785741926590889277/1000000000000000000:ℚ) (7008895118387,7012674266618)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1832819996962,1847547719886)⟩,⟨powerIntervalFromScaled (865350727243558883/1000000000000000000:ℚ) (8080261492703,8082874296703), powerIntervalFromScaled (111100243760570921/125000000000000000:ℚ) (8405082199040,8407297456057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3315731694603,3333042095134)⟩,⟨powerIntervalFromScaled (716801289718758883/1000000000000000000:ℚ) (6121634462454,6126192714857), powerIntervalFromScaled (92878847500195921/125000000000000000:ℚ) (6454648382171,6458935653355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2807480236694,2824353075466), powerIntervalFromScaled (19313605097/34263296000:ℚ) (2966145993802,2983198700121)⟩,⟨powerIntervalFromScaled (751785629220058883/1000000000000000000:ℚ) (6567057308871,6571247163477), powerIntervalFromScaled (97384738373720921/125000000000000000:ℚ) (6921455385325,6925319249329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1832819996962,1847547719886), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785)⟩,⟨powerIntervalFromScaled (107677342874275513/125000000000000000:ℚ) (8026204147672,8028881213396), powerIntervalFromScaled (35389154458913879/40000000000000000:ℚ) (8348371303722,8350657360345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3315731694603,3333042095134), powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242)⟩,⟨powerIntervalFromScaled (88809501981063013/125000000000000000:ℚ) (6042180533042,6046799436744), powerIntervalFromScaled (29457507668349879/40000000000000000:ℚ) (6370408636939,6374766970652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19313605097/34263296000:ℚ) (2966145993802,2983198700121), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3129426861859,3146622828134)⟩,⟨powerIntervalFromScaled (93032250594913013/125000000000000000:ℚ) (6470367845692,6474641671218), powerIntervalFromScaled (30855850471553879/40000000000000000:ℚ) (6821102227569,6825061254278)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2227574618098,2243409339975)⟩,⟨powerIntervalFromScaled (33713473497552441/40000000000000000:ℚ) (7772323329435,7775294760502), powerIntervalFromScaled (443367678865210369/500000000000000000:ℚ) (8376292954665,8378544225734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242), powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432)⟩,⟨powerIntervalFromScaled (27495598231724441/40000000000000000:ℚ) (5755039275001,5759864011045), powerIntervalFromScaled (368008446643260369/500000000000000000:ℚ) (6365044195537,6369406997619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3129426861859,3146622828134), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3469889710464,3487257310524)⟩,⟨powerIntervalFromScaled (28738081615356441/40000000000000000:ℚ) (6142424959536,6146967082659), powerIntervalFromScaled (384890896911510369/500000000000000000:ℚ) (6800070794191,6804049482081)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2227574618098,2243409339975), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969)⟩,⟨powerIntervalFromScaled (8290511884230507/10000000000000000:ℚ) (7585676302588,7588856152392), powerIntervalFromScaled (436251064588684951/500000000000000000:ℚ) (8178878270724,8181372433290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482)⟩,⟨powerIntervalFromScaled (6694813201717507/10000000000000000:ℚ) (5535413366391,5540380933781), powerIntervalFromScaled (358605192161734951/500000000000000000:ℚ) (6126784720935,6131338987722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3469889710464,3487257310524), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3828977376574,3846355229069)⟩,⟨powerIntervalFromScaled (6974003399130507/10000000000000000:ℚ) (5878994868589,5883733351042), powerIntervalFromScaled (374135309970384951/500000000000000000:ℚ) (6521850967799,6526080352778)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930)⟩,⟨powerIntervalFromScaled (389491053054565363/500000000000000000:ℚ) (6920200941221,6924066008462), powerIntervalFromScaled (86261887750663667/100000000000000000:ℚ) (8042691353682,8045348878205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554)⟩,⟨powerIntervalFromScaled (306165093473365363/500000000000000000:ℚ) (4853231539446,4858555996480), powerIntervalFromScaled (70313396792683667/100000000000000000:ℚ) (5950374192804,5955061203739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3828977376574,3846355229069), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4603439634031,4620316071330)⟩,⟨powerIntervalFromScaled (316340268584565363/500000000000000000:ℚ) (5092829151930,5098043848267), powerIntervalFromScaled (73106326070473667/100000000000000000:ℚ) (6302003448396,6306418246022)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (406840176119912769/500000000000000000:ℚ) (7379295229270,7382697425610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (323485914248062769/500000000000000000:ℚ) (5263293442344,5268419594425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4603439634031,4620316071330), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (333673018298562769/500000000000000000:ℚ) (5509410780406,5514394393829)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8483380337312,8489964557592)⟩,⟨powerIntervalFromScaled (348366930301/1250000000000:ℚ) (1521086386949,1525437148517), powerIntervalFromScaled (29062007141855559/40000000000000000:ℚ) (6244745157750,6249206353623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632)⟩,⟨powerIntervalFromScaled (64831688273/625000000000:ℚ) (354415474494,356215366735), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869)⟩,⟨powerIntervalFromScaled (413024425131/10000000000000:ℚ) (91209497897,91861620240), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8483380337312,8489964557592), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (540577989147209063/1000000000000000000:ℚ) (4038786959959,4044344576072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (365071076491709063/1000000000000000000:ℚ) (2264505412968,2269612340603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18979507433697879/40000000000000000:ℚ) (3332552906947,3338111690527)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16604380683344,16644332811796)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (277321678246442591/1000000000000000000:ℚ) (1510063146739,1514399084663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (398728622836042591/1000000000000000000:ℚ) (2578843585493,2584149896212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19917329557568,19982474447842)⟩,⟨powerIntervalFromScaled (111881529884692207/1000000000000000000:ℚ) (396216896383,398161740970), powerIntervalFromScaled (611135841851042591/1000000000000000000:ℚ) (4839285456026,4844615757899)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16604380683344,16644332811796), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18234688613661,18286678792218)⟩,⟨powerIntervalFromScaled (531511061356951/25000000000000000:ℚ) (34273032648,34569357442), powerIntervalFromScaled (71157737457397319/250000000000000000:ℚ) (1569090730140,1573504642847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373)⟩,⟨powerIntervalFromScaled (3544610505386951/25000000000000000:ℚ) (561767636953,564226242072), powerIntervalFromScaled (97639765411272319/250000000000000000:ℚ) (2501343380868,2506606227013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19917329557568,19982474447842), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21707721662813,21787608987229)⟩,⟨powerIntervalFromScaled (8813883246916951/25000000000000000:ℚ) (2151013120125,2156032231965), powerIntervalFromScaled (158680992332672319/250000000000000000:ℚ) (5117092172447,5122294787172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18234688613661,18286678792218), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350)⟩,⟨powerIntervalFromScaled (81212203112137463/1000000000000000000:ℚ) (247089409777,248480157086), powerIntervalFromScaled (363822633844567147/1000000000000000000:ℚ) (2253100547238,2258199047812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937)⟩,⟨powerIntervalFromScaled (186326822555637463/1000000000000000000:ℚ) (840299925193,843462251029), powerIntervalFromScaled (452388082803267147/1000000000000000000:ℚ) (3106320771829,3111833974418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21707721662813,21787608987229), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23579354724056,23675407896103)⟩,⟨powerIntervalFromScaled (428515508027337463/1000000000000000000:ℚ) (2867761993348,2873199993541), powerIntervalFromScaled (730276088319867147/1000000000000000000:ℚ) (6292004355251,6296427312487)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21737198990498,21817335108140)⟩,⟨powerIntervalFromScaled (27843886413917607/200000000000000000:ℚ) (546852757620,549268503748), powerIntervalFromScaled (441242309989643423/1000000000000000000:ℚ) (2994178546897,2999659996602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153)⟩,⟨powerIntervalFromScaled (45414024480157607/200000000000000000:ℚ) (1124663369939,1128396883598), powerIntervalFromScaled (510546967990943423/1000000000000000000:ℚ) (3712478915854,3718062557104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23579354724056,23675407896103), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25532579852727,25646260991613)⟩,⟨powerIntervalFromScaled (100520935634837607/200000000000000000:ℚ) (3627669587123,3633253017885), powerIntervalFromScaled (824134898336943423/1000000000000000000:ℚ) (7519467299306,7522719418058)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21737198990498,21817335108140), powerIntervalFromScaled (25246459837/17131648000:ℚ) (22663492649626,22751542853225)⟩,⟨powerIntervalFromScaled (258075984594205501/1000000000000000000:ℚ) (1358172656979,1362291486002), powerIntervalFromScaled (421332792320364279/1000000000000000000:ℚ) (2797193703280,2802603794734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779)⟩,⟨powerIntervalFromScaled (326795280375205501/1000000000000000000:ℚ) (1923422630863,1928237726282), powerIntervalFromScaled (480290968875764279/1000000000000000000:ℚ) (3392803036994,3398369963435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25532579852727,25646260991613), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26539895910380,26662951104237)⟩,⟨powerIntervalFromScaled (637614070817105501/1000000000000000000:ℚ) (5151471496988,5156656694313), powerIntervalFromScaled (812473617421564279/1000000000000000000:ℚ) (7363170288020,7366589491507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (22663492649626,22751542853225), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801)⟩,⟨powerIntervalFromScaled (143930377003539277/500000000000000000:ℚ) (1595404554934,1599852133399), powerIntervalFromScaled (91268087327654139/200000000000000000:ℚ) (3146404279087,3151927329440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779), powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639)⟩,⟨powerIntervalFromScaled (173155093851339277/500000000000000000:ℚ) (2095088444342,2100060969579), powerIntervalFromScaled (100894506144414139/200000000000000000:ℚ) (3647558166594,3653141914072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26539895910380,26662951104237), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27567736342451,27700545115324)⟩,⟨powerIntervalFromScaled (337750540041239277/500000000000000000:ℚ) (5608931018176,5613852219386), powerIntervalFromScaled (171149637318114139/200000000000000000:ℚ) (7948450509413,7951219038116)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24577191785135,24682157668588)⟩,⟨powerIntervalFromScaled (15856975462685769/50000000000000000:ℚ) (1840246956024,1844977528391), powerIntervalFromScaled (49086258082738253/100000000000000000:ℚ) (3503446070175,3509023743680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819)⟩,⟨powerIntervalFromScaled (18242382295865769/50000000000000000:ℚ) (2262462953362,2267568378244), powerIntervalFromScaled (52768737855048253/100000000000000000:ℚ) (3897639663309,3903213642153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27567736342451,27700545115324), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28616141847654,28759088248513)⟩,⟨powerIntervalFromScaled (35644945060650769/50000000000000000:ℚ) (6072575780463,6077171667785), powerIntervalFromScaled (89855563881988253/100000000000000000:ℚ) (8541386492589,8543429219838)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24577191785135,24682157668588), powerIntervalFromScaled (158894827447/102789888000:ℚ) (25068379695839,25177804541977)⟩,⟨powerIntervalFromScaled (95048785163171963/250000000000000000:ℚ) (2404127736249,2409330893563), powerIntervalFromScaled (118701792579484343/250000000000000000:ℚ) (3335860781879,3341420055120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795)⟩,⟨powerIntervalFromScaled (104172273115671963/250000000000000000:ℚ) (2751872502315,2757263249520), powerIntervalFromScaled (126449342499934343/250000000000000000:ℚ) (3661686010679,3667269883166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28616141847654,28759088248513), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29148069045048,29296229674919)⟩,⟨powerIntervalFromScaled (196022536726146963/250000000000000000:ℚ) (6987188947838,6990989281076), powerIntervalFromScaled (221662420903034343/250000000000000000:ℚ) (8375100133144,8377352893149)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (158894827447/102789888000:ℚ) (25068379695839,25177804541977), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088)⟩,⟨powerIntervalFromScaled (395025557349416383/1000000000000000000:ℚ) (2543620408837,2548907409929), powerIntervalFromScaled (122778586011857749/250000000000000000:ℚ) (3506094927123,3511672792276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329)⟩,⟨powerIntervalFromScaled (425734638308616383/1000000000000000000:ℚ) (2840373635107,2845801120071), powerIntervalFromScaled (129037263192882749/250000000000000000:ℚ) (3772676840704,3778258844193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29148069045048,29296229674919), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29685152483252,29838625022618)⟩,⟨powerIntervalFromScaled (802994492270316383/1000000000000000000:ℚ) (7236901229899,7240451751520), powerIntervalFromScaled (226777699700107749/250000000000000000:ℚ) (8661520669881,8663408601422)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088), powerIntervalFromScaled (161861254817/102789888000:ℚ) (26066108352162,26184731279084)⟩,⟨powerIntervalFromScaled (409727308643039583/1000000000000000000:ℚ) (2684375151521,2689734983875), powerIntervalFromScaled (507295648815064861/1000000000000000000:ℚ) (3677684526418,3683268440662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329), powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134)⟩,⟨powerIntervalFromScaled (434532765976439583/1000000000000000000:ℚ) (2927313440188,2932772939422), powerIntervalFromScaled (526253781420064861/1000000000000000000:ℚ) (3882042334692,3887617651067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29685152483252,29838625022618), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30227397072660,30386279750117)⟩,⟨powerIntervalFromScaled (821774209528639583/1000000000000000000:ℚ) (7487741658214,7491028093839), powerIntervalFromScaled (927450495918364861/1000000000000000000:ℚ) (8949292807181,8950799738300)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (161861254817/102789888000:ℚ) (26066108352162,26184731279084), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26572659517611,26696022718023)⟩,⟨powerIntervalFromScaled (212149876220870211/500000000000000000:ℚ) (2826274756303,2831696672288), powerIntervalFromScaled (261675177016005947/500000000000000000:ℚ) (3850515147301,3856092876645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424)⟩,⟨powerIntervalFromScaled (221541330146320211/500000000000000000:ℚ) (3012603554915,3018090652861), powerIntervalFromScaled (268055317536055947/500000000000000000:ℚ) (3989688446448,3995252616480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30227397072660,30386279750117), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30774807686151,30939199274691)⟩,⟨powerIntervalFromScaled (420214312245770211/500000000000000000:ℚ) (7739612928129,7742621380578), powerIntervalFromScaled (473834004849405947/500000000000000000:ℚ) (9238316094773,9239426259586)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26572659517611,26696022718023), powerIntervalFromScaled (3231915337/2015488000:ℚ) (27084342117070,27212540509669)⟩,⟨powerIntervalFromScaled (13710695601405979/31250000000000000:ℚ) (2969207127512,2974680647396), powerIntervalFromScaled (539277743512407459/1000000000000000000:ℚ) (4024476677248,4030036297527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325)⟩,⟨powerIntervalFromScaled (220402109599361/488281250000000:ℚ) (3096159190513,3101669772311), powerIntervalFromScaled (545718709178007459/1000000000000000000:ℚ) (4095524489539,4101073405352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30774807686151,30939199274691), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31327389159698,31497388973043)⟩,⟨powerIntervalFromScaled (26842408628093479/31250000000000000:ℚ) (7992420327079,7995137274151), powerIntervalFromScaled (967762589849807459/1000000000000000000:ℚ) (9528492565829,9529190602264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3231915337/2015488000:ℚ) (27084342117070,27212540509669), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (226527105853387231/500000000000000000:ℚ) (3113064853617,3118579767731), powerIntervalFromScaled (555077114969310241/1000000000000000000:ℚ) (4199463002975,4204992900332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (229717279791337231/500000000000000000:ℚ) (3177898978479,3183429222504), powerIntervalFromScaled (555077114969310241/1000000000000000000:ℚ) (4199463002975,4204992900332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31327389159698,31497388973043), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (438679457984787231/500000000000000000:ℚ) (8246071599177,8248483891326), powerIntervalFromScaled (987733500536510241/1000000000000000000:ℚ) (9819726613781,9819997561234)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T7Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T7Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (337649635377,343089543325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (1017471559/3212184000:ℚ) (874038074061,884144262012)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (504779312692743423/1000000000000000000:ℚ) (3650828070895,3656411854677)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2198724084239,2214489889592)⟩,⟨powerIntervalFromScaled (291674352786837463/1000000000000000000:ℚ) (1626655231850,1631141936907), powerIntervalFromScaled (141498570719097319/250000000000000000:ℚ) (4321767054984,4327269584248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (337649635377,343089543325), powerIntervalFromScaled (649651937/2141456000:ℚ) (797590099198,807160756035)⟩,⟨powerIntervalFromScaled (432407266142537463/1000000000000000000:ℚ) (2906232907354,2911685008295), powerIntervalFromScaled (169394526767522319/250000000000000000:ℚ) (5634369446545,5639274263109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (874038074061,884144262012), powerIntervalFromScaled (536919011/1284873600:ℚ) (1572615516734,1586397704236)⟩,⟨powerIntervalFromScaled (354483571322437463/1000000000000000000:ℚ) (2168375813139,2173408936810), powerIntervalFromScaled (155984815800422319/250000000000000000:ℚ) (4989457938623,4994722134021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2198724084239,2214489889592), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490)⟩,⟨powerIntervalFromScaled (396849139344092207/1000000000000000000:ℚ) (2560946666882,2566243258236), powerIntervalFromScaled (648395988642942591/1000000000000000000:ℚ) (5280379244354,5285496055535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (797590099198,807160756035), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (561272849971292207/1000000000000000000:ℚ) (4268734754402,4274249804095), powerIntervalFromScaled (788509387147042591/1000000000000000000:ℚ) (7045311023085,7049054401125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1572615516734,1586397704236), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (458768890457892207/1000000000000000000:ℚ) (3171114701022,3176643435633), powerIntervalFromScaled (711006845393442591/1000000000000000000:ℚ) (6048835626685,6053449510683)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651)⟩,⟨powerIntervalFromScaled (502178554056490937/1000000000000000000:ℚ) (3623137189832,3628720525312), powerIntervalFromScaled (621413089462429217/1000000000000000000:ℚ) (4959711496205,4964989336971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984)⟩,⟨powerIntervalFromScaled (676569385823190937/1000000000000000000:ℚ) (5622010490674,5626923289314), powerIntervalFromScaled (785453355221829217/1000000000000000000:ℚ) (7005101418188,7008884276387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3032118688214,3049234259221)⟩,⟨powerIntervalFromScaled (561540551199490937/1000000000000000000:ℚ) (4271736006734,4277250374413), powerIntervalFromScaled (683253147522829217/1000000000000000000:ℚ) (5704063012385,5708922050523)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3899935899159,3917296486797)⟩,⟨powerIntervalFromScaled (13471885387220781/25000000000000000:ℚ) (4020052033184,4025612257532), powerIntervalFromScaled (299049762265297671/500000000000000000:ℚ) (4687905916857,4693295704229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2112871799720,2128421843293)⟩,⟨powerIntervalFromScaled (17944071995980781/25000000000000000:ℚ) (6133742521933,6138291393886), powerIntervalFromScaled (386120172550447671/500000000000000000:ℚ) (6832106285061,6836054985480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3032118688214,3049234259221), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3324542855009,3341857421598)⟩,⟨powerIntervalFromScaled (14910483050218281/25000000000000000:ℚ) (4668507975190,4673904854354), powerIntervalFromScaled (328716911515547671/500000000000000000:ℚ) (5389221053814,5394276404514)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3899935899159,3917296486797), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4041146354520,4058454577262)⟩,⟨powerIntervalFromScaled (553288723953827301/1000000000000000000:ℚ) (4179535679919,4185069528811), powerIntervalFromScaled (291989863824904033/500000000000000000:ℚ) (4525700546325,4531145840018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2112871799720,2128421843293), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2232486743536,2248333022575)⟩,⟨powerIntervalFromScaled (734300879422527301/1000000000000000000:ℚ) (6343183082934,6347564023548), powerIntervalFromScaled (381343068796854033/500000000000000000:ℚ) (6707884769056,6711948469844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3324542855009,3341857421598), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3476097130339,3493466346951)⟩,⟨powerIntervalFromScaled (609787546984927301/1000000000000000000:ℚ) (4823557253081,4828894073567), powerIntervalFromScaled (320759516032404033/500000000000000000:ℚ) (5198040529510,5203201579609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4041146354520,4058454577262), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591)⟩,⟨powerIntervalFromScaled (552297176696283953/1000000000000000000:ℚ) (4168500407947,4174036383163), powerIntervalFromScaled (291301170113210959/500000000000000000:ℚ) (4509975961486,4515426172389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2232486743536,2248333022575), powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374)⟩,⟨powerIntervalFromScaled (735350930817983953/1000000000000000000:ℚ) (6356557313097,6360927170422), powerIntervalFromScaled (381734150662410959/500000000000000000:ℚ) (6718026704880,6722081146401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3476097130339,3493466346951), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3631224931944,3648617800468)⟩,⟨powerIntervalFromScaled (607659776908583953/1000000000000000000:ℚ) (4798769791932,4804116727748), powerIntervalFromScaled (319553631322260959/500000000000000000:ℚ) (5169262801295,5174438848397)⟩⟩])))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4331540663783,4348668943012)⟩,⟨powerIntervalFromScaled (110092114701032283/200000000000000000:ℚ) (4148085015561,4153624807626), powerIntervalFromScaled (290189117542834819/500000000000000000:ℚ) (4484622227288,4490080191318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2482182435296,2498551215739)⟩,⟨powerIntervalFromScaled (147094469246492283/200000000000000000:ℚ) (6358104333611,6362472906159), powerIntervalFromScaled (381660422586384819/500000000000000000:ℚ) (6716114335998,6720170525227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3631224931944,3648617800468), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3789935102605,3807319816895)⟩,⟨powerIntervalFromScaled (120919097223372283/200000000000000000:ℚ) (4763144568506,4768505702113), powerIntervalFromScaled (317878513672134819/500000000000000000:ℚ) (5129372456265,5134568889578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4331540663783,4348668943012), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622)⟩,⟨powerIntervalFromScaled (136945262269909451/250000000000000000:ℚ) (4118357719662,4123902796855), powerIntervalFromScaled (11546196936445429/20000000000000000:ℚ) (4449719605058,4455187886461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2482182435296,2498551215739), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176)⟩,⟨powerIntervalFromScaled (183666696781059451/250000000000000000:ℚ) (6347842525445,6352219609602), powerIntervalFromScaled (15244913393419429/20000000000000000:ℚ) (6702175605093,6706244507948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3789935102605,3807319816895), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3952236327859,3969580286496)⟩,⟨powerIntervalFromScaled (150149122848059451/250000000000000000:ℚ) (4716781134253,4722160139732), powerIntervalFromScaled (12629408058801429/20000000000000000:ℚ) (5078477920850,5083699680864)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4632600894238,4649445746477)⟩,⟨powerIntervalFromScaled (27213042168292179/50000000000000000:ℚ) (4079408349805,4084959858842), powerIntervalFromScaled (35837483323168937/62500000000000000:ℚ) (4405369712498,4410850504642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2745902090191,2762693842338)⟩,⟨powerIntervalFromScaled (36646801688987179/50000000000000000:ℚ) (6325812944491,6330208216016), powerIntervalFromScaled (47515300878050187/62500000000000000:ℚ) (6676261025271,6680353448194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3952236327859,3969580286496), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4118137141862,4135406960464)⟩,⟨powerIntervalFromScaled (29783236098357179/50000000000000000:ℚ) (4659804535934,4665204557347), powerIntervalFromScaled (39140599846487687/62500000000000000:ℚ) (5016712831117,5021964288017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4632600894238,4649445746477), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587)⟩,⟨powerIntervalFromScaled (539902309627276161/1000000000000000000:ℚ) (4031348507437,4036907174925), powerIntervalFromScaled (35540661554733089/62500000000000000:ℚ) (4351695697396,4357190724425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2745902090191,2762693842338), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063)⟩,⟨powerIntervalFromScaled (730281992679676161/1000000000000000000:ℚ) (6292079336646,6296502232784), powerIntervalFromScaled (47332529080026839/62500000000000000:ℚ) (6638443715683,6642570187901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4118137141862,4135406960464), powerIntervalFromScaled (574496653/856582400:ℚ) (4287645932911,4304807456022)⟩,⟨powerIntervalFromScaled (589802227283776161/1000000000000000000:ℚ) (4592365646982,4597789177295), powerIntervalFromScaled (38756060007083089/62500000000000000:ℚ) (4944236362050,4949521194758)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4944367696969,4960821883820)⟩,⟨powerIntervalFromScaled (534707923633623191/1000000000000000000:ℚ) (3974311809631,3979877844320), powerIntervalFromScaled (563065236990284173/1000000000000000000:ℚ) (4288842491472,4294352910836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3023726116647,3040834069810)⟩,⟨powerIntervalFromScaled (726706705034623191/1000000000000000000:ℚ) (6246728223216,6251187825405), powerIntervalFromScaled (753474968622184173/1000000000000000000:ℚ) (6588819505819,6592990162272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4287645932911,4304807456022), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4460770948672,4477789261253)⟩,⟨powerIntervalFromScaled (583011185890323191/1000000000000000000:ℚ) (4514641604836,4520090365413), powerIntervalFromScaled (613014991414584173/1000000000000000000:ℚ) (4861233656803,4866554732684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4944367696969,4960821883820), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723)⟩,⟨powerIntervalFromScaled (264340147090558627/500000000000000000:ℚ) (3908454221934,3914027217795), powerIntervalFromScaled (556646681882889277/1000000000000000000:ℚ) (4216977149075,4222503455007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3023726116647,3040834069810), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548)⟩,⟨powerIntervalFromScaled (361106178349308627/500000000000000000:ℚ) (6189869058486,6194373975648), powerIntervalFromScaled (748710839915089277/1000000000000000000:ℚ) (6527507110919,6531731575844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4460770948672,4477789261253), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4637520301122,4654359739656)⟩,⟨powerIntervalFromScaled (287646957843908627/500000000000000000:ℚ) (4426836362215,4432311182912), powerIntervalFromScaled (605006356712589277/1000000000000000000:ℚ) (4767916363554,4773275618813)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5266880621584,5282833240264)⟩,⟨powerIntervalFromScaled (521822175205758883/1000000000000000000:ℚ) (3833954486529,3839533326730), powerIntervalFromScaled (68674760538783421/125000000000000000:ℚ) (4136289277173,4141831205160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3315731694603,3333042095134)⟩,⟨powerIntervalFromScaled (716801289718758883/1000000000000000000:ℚ) (6121634462454,6126192714857), powerIntervalFromScaled (92878847500195921/125000000000000000:ℚ) (6454648382171,6458935653355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4637520301122,4654359739656), powerIntervalFromScaled (12139584997/17131648000:ℚ) (4817901971231,4834526134471)⟩,⟨powerIntervalFromScaled (566652885785058883/1000000000000000000:ℚ) (4329181362579,4334682062494), powerIntervalFromScaled (74509237568370921/125000000000000000:ℚ) (4664523289791,4669921610623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5266880621584,5282833240264), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500)⟩,⟨powerIntervalFromScaled (64267059977838013/125000000000000000:ℚ) (3751014653992,3756597415847), powerIntervalFromScaled (21652911960425879/40000000000000000:ℚ) (4046991564952,4052547997306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3315731694603,3333042095134), powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242)⟩,⟨powerIntervalFromScaled (88809501981063013/125000000000000000:ℚ) (6042180533042,6046799436744), powerIntervalFromScaled (29457507668349879/40000000000000000:ℚ) (6370408636939,6374766970652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/17131648000:ℚ) (4817901971231,4834526134471), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778)⟩,⟨powerIntervalFromScaled (69636341286863013/125000000000000000:ℚ) (4221936352861,4227461621807), powerIntervalFromScaled (23448826561837879/40000000000000000:ℚ) (4551321186531,4556758291117)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5770882957449,5785867475239)⟩,⟨powerIntervalFromScaled (19543640956496441/40000000000000000:ℚ) (3479575644314,3485151453448), powerIntervalFromScaled (269753292354460369/500000000000000000:ℚ) (4026994080143,4032553353443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242), powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432)⟩,⟨powerIntervalFromScaled (27495598231724441/40000000000000000:ℚ) (5755039275001,5759864011045), powerIntervalFromScaled (368008446643260369/500000000000000000:ℚ) (6365044195537,6369406997619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778), powerIntervalFromScaled (6394618467/8565824000:ℚ) (5380918823762,5396671530478)⟩,⟨powerIntervalFromScaled (21100424735540441/40000000000000000:ℚ) (3895715451713,3901289600692), powerIntervalFromScaled (291266049334360369/500000000000000000:ℚ) (4509174538745,4514624998035)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5770882957449,5785867475239), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6120427532282,6134617745208)⟩,⟨powerIntervalFromScaled (4685740882991507/10000000000000000:ℚ) (3271515726877,3277064576110), powerIntervalFromScaled (259085647621134951/500000000000000000:ℚ) (3794483461805,3800064511339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3780492066637,3797878156432), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482)⟩,⟨powerIntervalFromScaled (6694813201717507/10000000000000000:ℚ) (5535413366391,5540380933781), powerIntervalFromScaled (358605192161734951/500000000000000000:ℚ) (6126784720935,6131338987722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/8565824000:ℚ) (5380918823762,5396671530478), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5774565790972,5789542449014)⟩,⟨powerIntervalFromScaled (5030816179185507/10000000000000000:ℚ) (3632744636555,3638328163816), powerIntervalFromScaled (278583854305484951/500000000000000000:ℚ) (4222796249616,4228321337856)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6120427532282,6134617745208), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516)⟩,⟨powerIntervalFromScaled (204135513225265363/500000000000000000:ℚ) (2670324204153,2675677279215), powerIntervalFromScaled (50191824513393667/100000000000000000:ℚ) (3620369354486,3625952627550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554)⟩,⟨powerIntervalFromScaled (306165093473365363/500000000000000000:ℚ) (4853231539446,4858555996480), powerIntervalFromScaled (70313396792683667/100000000000000000:ℚ) (5950374192804,5955061203739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5774565790972,5789542449014), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6606048657703,6618980467606)⟩,⟨powerIntervalFromScaled (216407048770765363/500000000000000000:ℚ) (2910264035741,2915717569311), powerIntervalFromScaled (53650441926493667/100000000000000000:ℚ) (3994008571802,3999572201765)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (221235893535362769/500000000000000000:ℚ) (3006483655163,3011968896049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (323485914248062769/500000000000000000:ℚ) (5263293442344,5268419594425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6606048657703,6618980467606), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (233542567114962769/500000000000000000:ℚ) (3256204758763,3261750846231)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632)⟩,⟨powerIntervalFromScaled (64831688273/625000000000:ℚ) (354415474494,356215366735), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969), powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9719505043013879/40000000000000000:ℚ) (1242773018903,1246709775365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12519089858094,12532427093013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (49241517161387717/200000000000000000:ℚ) (1267122769244,1271099250236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15394255038679,15425762236233)⟩,⟨powerIntervalFromScaled (2770672606952283/200000000000000000:ℚ) (18229539434,18404766709), powerIntervalFromScaled (14208283391693879/40000000000000000:ℚ) (2174902201607,2179940537463)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734)⟩,⟨powerIntervalFromScaled (39027879111290937/1000000000000000000:ℚ) (83903512279,84514100455), powerIntervalFromScaled (196596900175910959/500000000000000000:ℚ) (2526254599345,2531531808563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12519089858094,12532427093013), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (119226931026510959/500000000000000000:ℚ) (1208746800187,1212626828441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15394255038679,15425762236233), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (150509480989490937/1000000000000000000:ℚ) (613456392161,616058964882), powerIntervalFromScaled (277971952358010959/500000000000000000:ℚ) (4209132252519,4214660180779)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522)⟩,⟨powerIntervalFromScaled (195264375017311731/1000000000000000000:ℚ) (900379073927,903672842031), powerIntervalFromScaled (397391294519042591/1000000000000000000:ℚ) (2566105092484,2571404504660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (649651937/513949440:ℚ) (16395109380893,16433570105280)⟩,⟨powerIntervalFromScaled (41588051796711731/1000000000000000000:ℚ) (92140658932,92798009188), powerIntervalFromScaled (256245407594842591/1000000000000000000:ℚ) (1343997045011,1348094337501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (1041916289/755808000:ℚ) (19686977013582,19750279574331)⟩,⟨powerIntervalFromScaled (356823000785311731/1000000000000000000:ℚ) (2189501177039,2194551064619), powerIntervalFromScaled (587916354499942591/1000000000000000000:ℚ) (4570738909610,4576169661984)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408)⟩,⟨powerIntervalFromScaled (276545433243149227/1000000000000000000:ℚ) (1503837281149,1508164792812), powerIntervalFromScaled (386864144875931363/1000000000000000000:ℚ) (2466542290449,2471784440072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16395109380893,16433570105280), powerIntervalFromScaled (649651937/503872000:ℚ) (17094668400880,17138163667429)⟩,⟨powerIntervalFromScaled (136421711947749227/1000000000000000000:ℚ) (530732487795,533101214749), powerIntervalFromScaled (253122339278031363/1000000000000000000:ℚ) (1319923345376,1323983541836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19686977013582,19750279574331), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20456517217618,20526023970962)⟩,⟨powerIntervalFromScaled (465608475216649227/1000000000000000000:ℚ) (3241043049689,3246586294693), powerIntervalFromScaled (591908369631331363/1000000000000000000:ℚ) (4616557148052,4621972416881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178)⟩,⟨powerIntervalFromScaled (296217760274892207/1000000000000000000:ℚ) (1664139815092,1668672250514), powerIntervalFromScaled (410633942199556387/1000000000000000000:ℚ) (2693134778208,2698498766673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17094668400880,17138163667429), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692)⟩,⟨powerIntervalFromScaled (163468459181092207/1000000000000000000:ℚ) (692873353596,695684386404), powerIntervalFromScaled (284702852350956387/1000000000000000000:ℚ) (1569675000673,1574089668126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20456517217618,20526023970962), powerIntervalFromScaled (122414859/85658240:ℚ) (21241595219017,21317573966194)⟩,⟨powerIntervalFromScaled (499653340854892207/1000000000000000000:ℚ) (3596315611298,3601898206530), powerIntervalFromScaled (630620023201156387/1000000000000000000:ℚ) (5068400885971,5073627569171)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222)⟩,⟨powerIntervalFromScaled (157289826205199629/500000000000000000:ℚ) (1818395181689,1823102611812), powerIntervalFromScaled (108276909832497319/250000000000000000:ℚ) (2913173738646,2918628301034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18539998477475,18594322376178)⟩,⟨powerIntervalFromScaled (94802630127199629/500000000000000000:ℚ) (862182846316,865393780344), powerIntervalFromScaled (78848827056397319/250000000000000000:ℚ) (1825348772800,1830063610186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21241595219017,21317573966194), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22042241554637,22124963450134)⟩,⟨powerIntervalFromScaled (266401368030249629/500000000000000000:ℚ) (3953457591018,3959026010382), powerIntervalFromScaled (167114853905297319/250000000000000000:ℚ) (5522964130324,5527939403215)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207)⟩,⟨powerIntervalFromScaled (88959742972682483/250000000000000000:ℚ) (2180607239259,2185650106990), powerIntervalFromScaled (84171812395541449/200000000000000000:ℚ) (2792559333683,2797967498519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18539998477475,18594322376178), powerIntervalFromScaled (69512757259/51394944000:ℚ) (18910982352446,18968174246677)⟩,⟨powerIntervalFromScaled (59760312090882483/250000000000000000:ℚ) (1213138028881,1217025459080), powerIntervalFromScaled (61481911664941449/200000000000000000:ℚ) (1757637820994,1762278794979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22042241554637,22124963450134), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22448412259664,22534608447393)⟩,⟨powerIntervalFromScaled (147316389019932483/250000000000000000:ℚ) (4586207889076,4591633491475), powerIntervalFromScaled (132810595679261449/200000000000000000:ℚ) (5469386563908,5474394512180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763)⟩,⟨powerIntervalFromScaled (9111973725524451/25000000000000000:ℚ) (2259093857924,2264196797855), powerIntervalFromScaled (53831934825363271/125000000000000000:ℚ) (2888895690756,2894341533346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (18910982352446,18968174246677), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373)⟩,⟨powerIntervalFromScaled (6298015234111951/25000000000000000:ℚ) (1310697338728,1314743142372), powerIntervalFromScaled (40196415982988271/125000000000000000:ℚ) (1878276222322,1883046133079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22448412259664,22534608447393), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22858486284247,22948225789315)⟩,⟨powerIntervalFromScaled (15141590002156951/25000000000000000:ℚ) (4775552692082,4780908926350), powerIntervalFromScaled (85224739469763271/125000000000000000:ℚ) (5686165468129,5691036386124)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120)⟩,⟨powerIntervalFromScaled (372786104116019647/1000000000000000000:ℚ) (2335393431306,2340550799974), powerIntervalFromScaled (440119779321567147/1000000000000000000:ℚ) (2982957982992,2988435908790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19664559805080,19727683761017)⟩,⟨powerIntervalFromScaled (264568052545019647/1000000000000000000:ℚ) (1408829521238,1413023491115), powerIntervalFromScaled (335503674811267147/1000000000000000000:ℚ) (1999444083364,2004331648048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22858486284247,22948225789315), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23272467313865,23365819567695)⟩,⟨powerIntervalFromScaled (621833200160119647/1000000000000000000:ℚ) (4964654457995,4969930050007), powerIntervalFromScaled (699317255479067147/1000000000000000000:ℚ) (5902828185604,5907549627175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062)⟩,⟨powerIntervalFromScaled (15230366009573741/40000000000000000:ℚ) (2409386310367,2414592846865), powerIntervalFromScaled (449250511942341951/1000000000000000000:ℚ) (3074618425993,3080123284663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19664559805080,19727683761017), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20047161271543,20113350156701)⟩,⟨powerIntervalFromScaled (11079297693629741/40000000000000000:ℚ) (1507341291017,1511673549911), powerIntervalFromScaled (349205313106241951/1000000000000000000:ℚ) (2120955121900,2125949472759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23272467313865,23365819567695), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23690359006081,23787393843678)⟩,⟨powerIntervalFromScaled (25510927728769741/40000000000000000:ℚ) (5153366493216,5158550720355), powerIntervalFromScaled (716609681803941951/1000000000000000000:ℚ) (6119222711374,6123782827895)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197)⟩,⟨powerIntervalFromScaled (38839682877630751/100000000000000000:ℚ) (2480959056956,2486209870171), powerIntervalFromScaled (458046256561687633/1000000000000000000:ℚ) (3163755137243,3169282209546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20047161271543,20113350156701), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20433643103689,20502963420474)⟩,⟨powerIntervalFromScaled (28916266993910751/100000000000000000:ℚ) (1606051231878,1610512243735), powerIntervalFromScaled (362674987289387633/1000000000000000000:ℚ) (2242632829144,2247723518006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23690359006081,23787393843678), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24112164990986,24212952648254)⟩,⟨powerIntervalFromScaled (65348244339290751/100000000000000000:ℚ) (5341547117806,5346629803020), powerIntervalFromScaled (733673910067387633/1000000000000000000:ℚ) (6335201857952,6339589392292)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21550642878103,21629207665369)⟩,⟨powerIntervalFromScaled (409127509965810677/1000000000000000000:ℚ) (2678585118815,2683942180216), powerIntervalFromScaled (89835890718526961/200000000000000000:ℚ) (3073901656658,3079406320963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20433643103689,20502963420474), powerIntervalFromScaled (144872381951/102789888000:ℚ) (20628340365856,20699251469412)⟩,⟨powerIntervalFromScaled (314537253843610677/1000000000000000000:ℚ) (1818033960778,1822741005012), powerIntervalFromScaled (71236766799386961/200000000000000000:ℚ) (2183722877740,2188768210851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24112164990986,24212952648254), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24324536970197,24427227500318)⟩,⟨powerIntervalFromScaled (682389442573310677/1000000000000000000:ℚ) (5693438332015,5698304432784), powerIntervalFromScaled (145796287417506961/200000000000000000:ℚ) (6275570096736,6280006412569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21550642878103,21629207665369), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211)⟩,⟨powerIntervalFromScaled (412807629556337463/1000000000000000000:ℚ) (2714173637186,2719547431441), powerIntervalFromScaled (226604760869518523/500000000000000000:ℚ) (3114637933277,3120153243421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (20628340365856,20699251469412), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937)⟩,⟨powerIntervalFromScaled (320577378331637463/1000000000000000000:ℚ) (1869725436601,1874486604947), powerIntervalFromScaled (181307684355818523/500000000000000000:ℚ) (2242089474733,2247179756085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24324536970197,24427227500318), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24537888871636,24642499982724)⟩,⟨powerIntervalFromScaled (690197038765737463/1000000000000000000:ℚ) (5789712804819,5794513817488), powerIntervalFromScaled (368606291445168523/500000000000000000:ℚ) (6380290940479,6384641024704)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21894990416580,21976461560549)⟩,⟨powerIntervalFromScaled (26025207964384353/62500000000000000:ℚ) (2749091299863,2754480823285), powerIntervalFromScaled (457154955230543423/1000000000000000000:ℚ) (3154685380425,3160210368405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21020649983368,21094793065839)⟩,⟨powerIntervalFromScaled (20409904652146853/62500000000000000:ℚ) (1921368657141,1926181732068), powerIntervalFromScaled (368988105759543423/1000000000000000000:ℚ) (2300408470145,2305541359381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24537888871636,24642499982724), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24752221141533,24858770591074)⟩,⟨powerIntervalFromScaled (43621652810359353/62500000000000000:ℚ) (5885781521263,5890515166129), powerIntervalFromScaled (745385858283043423/1000000000000000000:ℚ) (6484825304971,6489086713202)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21894990416580,21976461560549), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22068241335153,22151184562123)⟩,⟨powerIntervalFromScaled (20995722758173327/50000000000000000:ℚ) (2783325892319,2788730183785), powerIntervalFromScaled (46101558867588551/100000000000000000:ℚ) (3194030971122,3199564716154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21020649983368,21094793065839), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21218263293380,21294047672824)⟩,⟨powerIntervalFromScaled (16624020592113327/50000000000000000:ℚ) (1972944685221,1977807495626), powerIntervalFromScaled (37530189974598551/100000000000000000:ℚ) (2358660773780,2363833981734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24752221141533,24858770591074), powerIntervalFromScaled (26431927611/17131648000:ℚ) (24967534224476,25076039819169)⟩,⟨powerIntervalFromScaled (35281876382938327/50000000000000000:ℚ) (5981628374867,5986292439017), powerIntervalFromScaled (75350111438048551/100000000000000000:ℚ) (6589156499322,6593326857629)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22068241335153,22151184562123), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22242210747163,22326638703592)⟩,⟨powerIntervalFromScaled (105835216465212837/250000000000000000:ℚ) (2816865527173,2822283667222), powerIntervalFromScaled (232395629192536743/500000000000000000:ℚ) (3232661999589,3238203627198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21218263293380,21294047672824), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21416849570862,21494292188535)⟩,⟨powerIntervalFromScaled (84585765420887837/250000000000000000:ℚ) (2024435063505,2029345484739), powerIntervalFromScaled (190778303439686743/500000000000000000:ℚ) (2416827742232,2422039030872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (24967534224476,25076039819169), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25183828563431,25294308159027)⟩,⟨powerIntervalFromScaled (178317538698287837/250000000000000000:ℚ) (6077237511013,6081829847882), powerIntervalFromScaled (380779101964286743/500000000000000000:ℚ) (6693268081316,6697345085793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22242210747163,22326638703592), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539)⟩,⟨powerIntervalFromScaled (426682414124174169/1000000000000000000:ℚ) (2849698638534,2855129748449), powerIntervalFromScaled (234240901167299719/500000000000000000:ℚ) (3270566075805,3276114756909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21416849570862,21494292188535), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568)⟩,⟨powerIntervalFromScaled (344146296494074169/1000000000000000000:ℚ) (2075821793806,2080777747650), powerIntervalFromScaled (193876042468749719/500000000000000000:ℚ) (2474891160861,2480138343180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25183828563431,25294308159027), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25401104599752,25513576100897)⟩,⟨powerIntervalFromScaled (720844195750974169/1000000000000000000:ℚ) (6172593320729,6177111849660), powerIntervalFromScaled (384778490635199719/500000000000000000:ℚ) (6797143851419,6801125267747)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22592306227262,22679741711485)⟩,⟨powerIntervalFromScaled (429938956022877127/1000000000000000000:ℚ) (2881813976670,2887257217560), powerIntervalFromScaled (59010882516918121/125000000000000000:ℚ) (3307731120386,3313286070367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568), powerIntervalFromScaled (148770293573/102789888000:ℚ) (21816942916947,21897753042489)⟩,⟨powerIntervalFromScaled (349889990188877127/1000000000000000000:ℚ) (2127087317863,2132086772468), powerIntervalFromScaled (49236024154468121/125000000000000000:ℚ) (2532833226980,2538114166867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25401104599752,25513576100897), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25619362773191,25733844133268)⟩,⟨powerIntervalFromScaled (728359521318677127/1000000000000000000:ℚ) (6267680434750,6272123140539), powerIntervalFromScaled (97187162789205621/125000000000000000:ℚ) (6900767847061,6904651510067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22592306227262,22679741711485), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22768432880818,22857391227889)⟩,⟨powerIntervalFromScaled (433110349065403357/1000000000000000000:ℚ) (2913200602976,2918655174842), powerIntervalFromScaled (475606872999427107/1000000000000000000:ℚ) (3344145359718,3349705837490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (21816942916947,21897753042489), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22018450925296,22100970423853)⟩,⟨powerIntervalFromScaled (355574018033903357/1000000000000000000:ℚ) (2178214499461,2183255469248), powerIntervalFromScaled (399964792595827107/1000000000000000000:ℚ) (2590636534153,2595949146227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25619362773191,25733844133268), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25838603521916,25955112742889)⟩,⟨powerIntervalFromScaled (735816003658303357/1000000000000000000:ℚ) (6362483717835,6366848650278), powerIntervalFromScaled (785379024499427107/1000000000000000000:ℚ) (7004124337170,7007908150381)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22768432880818,22857391227889), powerIntervalFromScaled (304736940169/205579776000:ℚ) (22945279198754,23035773184161)⟩,⟨powerIntervalFromScaled (109049113042854381/250000000000000000:ℚ) (2943847885234,2949313026030), powerIntervalFromScaled (479041083709697457/1000000000000000000:ℚ) (3379797321375,3385362628438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22018450925296,22100970423853), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22220933780639,22305179800215)⟩,⟨powerIntervalFromScaled (90299564154804381/250000000000000000:ℚ) (2229186607769,2234267153295), powerIntervalFromScaled (405981745315097457/1000000000000000000:ℚ) (2648284057506,2653626306920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25838603521916,25955112742889), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26058827282517,26177382414777)⟩,⟨powerIntervalFromScaled (185803379070304381/250000000000000000:ℚ) (6456988263354,6461273536790), powerIntervalFromScaled (793202006771297457/1000000000000000000:ℚ) (7107197816941,7110879752128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (22945279198754,23035773184161), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668)⟩,⟨powerIntervalFromScaled (87839425128797607/200000000000000000:ℚ) (2973745493131,2979220477814), powerIntervalFromScaled (120597384147332679/250000000000000000:ℚ) (3414675829776,3420245309266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22220933780639,22305179800215), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153)⟩,⟨powerIntervalFromScaled (73352516766497607/200000000000000000:ℚ) (2279987301798,2285105529590), powerIntervalFromScaled (102984728784457679/250000000000000000:ℚ) (2705759139981,2711129042209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26058827282517,26177382414777), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26280034490022,26400653632230)⟩,⟨powerIntervalFromScaled (150110386804057607/200000000000000000:ℚ) (6551179388089,6555383180929), powerIntervalFromScaled (200241527386382679/250000000000000000:ℚ) (7209973002818,7213551099545)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (209/256:ℚ) (6504911616502,6518119778298)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668), powerIntervalFromScaled (612820062527/411159552000:ℚ) (23211898681238,23304720148215)⟩,⟨powerIntervalFromScaled (224776348931206419/500000000000000000:ℚ) (3077667191443,3083172874006), powerIntervalFromScaled (476650521819364279/1000000000000000000:ℚ) (3354967048187,3360529052490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153), powerIntervalFromScaled (20139210047/13705318400:ℚ) (22526486919192,22613354984856)⟩,⟨powerIntervalFromScaled (189853672775956419/500000000000000000:ℚ) (2399582732393,2404782955004), powerIntervalFromScaled (407514005483464279/1000000000000000000:ℚ) (2663029455268,2668378977981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26280034490022,26400653632230), powerIntervalFromScaled (325628606513/205579776000:ℚ) (26391007021886,26512664971109)⟩,⟨powerIntervalFromScaled (382635799861656419/500000000000000000:ℚ) (6741427960332,6745460948776), powerIntervalFromScaled (797445004108764279/1000000000000000000:ℚ) (7163304543751,7166930068799)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6504911616502,6518119778298), powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404)⟩ ![
    ⟨⟨powerIntervalFromScaled (612820062527/411159552000:ℚ) (23211898681238,23304720148215), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23301131988194,23394735704738)⟩,⟨powerIntervalFromScaled (112754388031646581/250000000000000000:ℚ) (3092459924477,3097969539638), powerIntervalFromScaled (239115596196242981/500000000000000000:ℚ) (3371378554263,3376942772624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/13705318400:ℚ) (22526486919192,22613354984856), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22628825891848,22716576602279)⟩,⟨powerIntervalFromScaled (95619093980496581/250000000000000000:ℚ) (2425419684411,2430636416668), powerIntervalFromScaled (205207641073292981/500000000000000000:ℚ) (2691021309524,2696384299190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (26391007021886,26512664971109), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26502225577908,26624926876845)⟩,⟨powerIntervalFromScaled (192232096547846581/250000000000000000:ℚ) (6788962020380,6792951053517), powerIntervalFromScaled (400625154801592981/500000000000000000:ℚ) (7213744016476,7217318260764)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404), powerIntervalFromScaled (211/256:ℚ) (6637584742156,6650428886355)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23301131988194,23394735704738), powerIntervalFromScaled (615050850653/411159552000:ℚ) (23390545428310,23484934612242)⟩,⟨powerIntervalFromScaled (90492196746806601/200000000000000000:ℚ) (3107058612746,3112572003667), powerIntervalFromScaled (239895161914764687/500000000000000000:ℚ) (3387591632572,3393157919223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22628825891848,22716576602279), powerIntervalFromScaled (303387454579/205579776000:ℚ) (22731408923940,22820046604446)⟩,⟨powerIntervalFromScaled (77046074819886601/200000000000000000:ℚ) (2451204458054,2456437250161), powerIntervalFromScaled (206650761524964687/500000000000000000:ℚ) (2718961307495,2724337298552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26502225577908,26624926876845), powerIntervalFromScaled (108975970129/68526592000:ℚ) (26613690212034,26737439409374)⟩,⟨powerIntervalFromScaled (154514068541086601/200000000000000000:ℚ) (6836409914005,6840354568559), powerIntervalFromScaled (402520401771364687/500000000000000000:ℚ) (7264100156963,7267622672162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6637584742156,6650428886355), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (615050850653/411159552000:ℚ) (23390545428310,23484934612242), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23480139037556,23575316910670)⟩,⟨powerIntervalFromScaled (56735371959509171/125000000000000000:ℚ) (3121462062340,3126979076538), powerIntervalFromScaled (120331974319702509/250000000000000000:ℚ) (3403605007248,3409173221170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (303387454579/205579776000:ℚ) (22731408923940,22820046604446), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22834236073025,22923765055258)⟩,⟨powerIntervalFromScaled (48496165654884171/125000000000000000:ℚ) (2476935146979,2482183554894), powerIntervalFromScaled (104043177934402509/250000000000000000:ℚ) (2746847496697,2752236029691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (26613690212034,26737439409374), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26725400978111,26850202628526)⟩,⟨powerIntervalFromScaled (97024681756059171/125000000000000000:ℚ) (6883769880124,6887669740713), powerIntervalFromScaled (202204117266102509/250000000000000000:ℚ) (7314371140397,7317841486416)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (213/256:ℚ) (6771673852963,6784137420129)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23480139037556,23575316910670), powerIntervalFromScaled (617281638779/411159552000:ℚ) (23569912851844,23665882639898)⟩,⟨powerIntervalFromScaled (455283511025072799/1000000000000000000:ℚ) (3135669097186,3141189586474), powerIntervalFromScaled (482843893976894967/1000000000000000000:ℚ) (3419417420178,3424987425042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22834236073025,22923765055258), powerIntervalFromScaled (304686758453/205579776000:ℚ) (22937307396550,23027732018495)⟩,⟨powerIntervalFromScaled (390693214571972799/1000000000000000000:ℚ) (2502609865805,2507873451220), powerIntervalFromScaled (419028831836594967/1000000000000000000:ℚ) (2774677945092,2780078566652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26725400978111,26850202628526), powerIntervalFromScaled (328227214261/205579776000:ℚ) (26837357929894,26963216594027)⟩,⟨powerIntervalFromScaled (779809705080572799/1000000000000000000:ℚ) (6931040170470,6934894829581), powerIntervalFromScaled (812577289389794967/1000000000000000000:ℚ) (7364555154763,7367972899715)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6771673852963,6784137420129), powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202)⟩ ![
    ⟨⟨powerIntervalFromScaled (617281638779/411159552000:ℚ) (23569912851844,23665882639898), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23659866907029,23756631839742)⟩,⟨powerIntervalFromScaled (228331286466763331/500000000000000000:ℚ) (3149678558946,3155202379368), powerIntervalFromScaled (484338295249415453/1000000000000000000:ℚ) (3435027630918,3440599295020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304686758453/205579776000:ℚ) (22937307396550,23027732018495), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23040622951850,23131947557819)⟩,⟨powerIntervalFromScaled (196701013702063331/500000000000000000:ℚ) (2528226749749,2533505080078), powerIntervalFromScaled (421869867057115453/1000000000000000000:ℚ) (2802450740760,2807863003589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (26837357929894,26963216594027), powerIntervalFromScaled (54812811033/34263296000:ℚ) (26949561121040,27076481365498)⟩,⟨powerIntervalFromScaled (391703540369263331/500000000000000000:ℚ) (6978219049469,6982028107423), powerIntervalFromScaled (816323247825015453/1000000000000000000:ℚ) (7414650400722,7418015120899)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202), powerIntervalFromScaled (215/256:ℚ) (6907180552866,6919246832636)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23659866907029,23756631839742), powerIntervalFromScaled (7288381493/4837171200:ℚ) (23750001238906,23847564549951)⟩,⟨powerIntervalFromScaled (114505036158342729/250000000000000000:ℚ) (3163489306909,3169016318683), powerIntervalFromScaled (9716221650178021/20000000000000000:ℚ) (3450434416571,3456007612776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23040622951850,23131947557819), powerIntervalFromScaled (101995354109/68526592000:ℚ) (23144182796154,23236411736773)⟩,⟨powerIntervalFromScaled (99023937278867729/250000000000000000:ℚ) (2553783954288,2559076602645), powerIntervalFromScaled (8493916023822021/20000000000000000:ℚ) (2830163991576,2835587454423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (26949561121040,27076481365498), powerIntervalFromScaled (65905303627/41115955200:ℚ) (27062010605115,27189997002458)⟩,⟨powerIntervalFromScaled (196747391508617729/250000000000000000:ℚ) (7025304794099,7029067859023), powerIntervalFromScaled (16401086555192021/20000000000000000:ℚ) (7464655091483,7467966371325)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6907180552866,6919246832636), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (7288381493/4837171200:ℚ) (23750001238906,23847564549951), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215)⟩,⟨powerIntervalFromScaled (459356209435005501/1000000000000000000:ℚ) (3177100217890,3182630285343), powerIntervalFromScaled (243631118627677023/500000000000000000:ℚ) (3465636571710,3471211177386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101995354109/68526592000:ℚ) (23144182796154,23236411736773), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779)⟩,⟨powerIntervalFromScaled (398774365159805501/1000000000000000000:ℚ) (2579279654832,2584586200013), powerIntervalFromScaled (213753309055877023/500000000000000000:ℚ) (2857815824895,2863250052544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (27062010605115,27189997002458), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27174706435587,27303763564320)⟩,⟨powerIntervalFromScaled (790557146055905501/1000000000000000000:ℚ) (7072295693772,7076012381568), powerIntervalFromScaled (411885256332927023/500000000000000000:ℚ) (7514567452680,7517824884743)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (217/256:ℚ) (7044106432608,7055758564803)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215), powerIntervalFromScaled (621743215031/411159552000:ℚ) (23930810875639,24029980660157)⟩,⟨powerIntervalFromScaled (460670750727330493/1000000000000000000:ℚ) (3190510186141,3196043177649), powerIntervalFromScaled (97738348214774139/200000000000000000:ℚ) (3480632908260,3486208805215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779), powerIntervalFromScaled (307285366201/205579776000:ℚ) (23352035580147,23446086267142)⟩,⟨powerIntervalFromScaled (401437861063930493/1000000000000000000:ℚ) (2604712046405,2610032072867), powerIntervalFromScaled (86060460354474139/200000000000000000:ℚ) (2885404387251,2890848950492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27174706435587,27303763564320), powerIntervalFromScaled (110275274003/68526592000:ℚ) (27287648665834,27417781110397)⟩,⟨powerIntervalFromScaled (794109805964430493/1000000000000000000:ℚ) (7119190050203,7122859984519), powerIntervalFromScaled (165494357219574139/200000000000000000:ℚ) (7564385722240,7567588907170)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (7044106432608,7055758564803), powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794)⟩ ![
    ⟨⟨powerIntervalFromScaled (621743215031/411159552000:ℚ) (23930810875639,24029980660157), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24021486251802,24121464139341)⟩,⟨powerIntervalFromScaled (230981875987959207/500000000000000000:ℚ) (3203718123245,3209253911171), powerIntervalFromScaled (7657805869302007/15625000000000000:ℚ) (3495422255419,3500999329842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (307285366201/205579776000:ℚ) (23352035580147,23446086267142), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23456328633753,23551296745049)⟩,⟨powerIntervalFromScaled (202043111213359207/500000000000000000:ℚ) (2630079343324,2635412441169), powerIntervalFromScaled (6766919315720757/15625000000000000:ℚ) (2912927844061,2918382319677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110275274003/68526592000:ℚ) (27287648665834,27417781110397), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27400837349138,27532049699898)⟩,⟨powerIntervalFromScaled (398823765497709207/500000000000000000:ℚ) (7165986177292,7169608989490), powerIntervalFromScaled (25973691615344639/31250000000000000:ℚ) (7614108150277,7617256696776)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794), powerIntervalFromScaled (219/256:ℚ) (7182453069963,7193674045675)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24021486251802,24121464139341), powerIntervalFromScaled (623974003157/411159552000:ℚ) (24112342047272,24213131287267)⟩,⟨powerIntervalFromScaled (18529407868939037/40000000000000000:ℚ) (3216722958039,3222261418669), powerIntervalFromScaled (491485722694758263/1000000000000000000:ℚ) (3510003459562,3515581601959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23456328633753,23551296745049), powerIntervalFromScaled (12343386803/8223191040:ℚ) (23560866204198,23656756115570)⟩,⟨powerIntervalFromScaled (16268777396743037/40000000000000000:ℚ) (2655379778908,2660725543858), powerIntervalFromScaled (435848205525058263/1000000000000000000:ℚ) (2940384379343,2945848350081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27400837349138,27532049699898), powerIntervalFromScaled (332125125883/205579776000:ℚ) (27514272538689,27646569391928)⟩,⟨powerIntervalFromScaled (32046812258283037/40000000000000000:ℚ) (7212682401002,7216257730130), powerIntervalFromScaled (834829533160858263/1000000000000000000:ℚ) (7663732998959,7666826523759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7182453069963,7193674045675), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (623974003157/411159552000:ℚ) (24112342047272,24213131287267), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24203378297561,24304982143372)⟩,⟨powerIntervalFromScaled (464485068588354443/1000000000000000000:ℚ) (3229523636512,3235064649995), powerIntervalFromScaled (492850164090542453/1000000000000000000:ℚ) (3524375384151,3529954489281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8223191040:ℚ) (23560866204198,23656756115570), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656)⟩,⟨powerIntervalFromScaled (409337484280954443/1000000000000000000:ℚ) (2680611605180,2685969638560), powerIntervalFromScaled (438598393918942453/1000000000000000000:ℚ) (2967772195427,2973245249985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332125125883/205579776000:ℚ) (27514272538689,27646569391928), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27627954287584,27761340245493)⟩,⟨powerIntervalFromScaled (804678117730054443/1000000000000000000:ℚ) (7259277059245,7262804552004), powerIntervalFromScaled (838485974302642453/1000000000000000000:ℚ) (7713258542403,7716296670234)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (221/256:ℚ) (7322222029959,7332994692620)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24203378297561,24304982143372), powerIntervalFromScaled (626204791283/411159552000:ℚ) (24294595038124,24397016747032)⟩,⟨powerIntervalFromScaled (23285667563201761/50000000000000000:ℚ) (3242119121728,3247662572011), powerIntervalFromScaled (494192881744276379/1000000000000000000:ℚ) (3538536909654,3544116876469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656), powerIntervalFromScaled (103294657983/68526592000:ℚ) (23770675122263,23868421786144)⟩,⟨powerIntervalFromScaled (20597017816261761/50000000000000000:ℚ) (2705773092578,2711143001293), powerIntervalFromScaled (441333385655476379/1000000000000000000:ℚ) (2995089512700,3000571245698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27627954287584,27761340245493), powerIntervalFromScaled (333424429757/205579776000:ℚ) (27741882648829,27876362319497)⟩,⟨powerIntervalFromScaled (40408547513316761/50000000000000000:ℚ) (7305768501761,7309247812474), powerIntervalFromScaled (842127438990776379/1000000000000000000:ℚ) (7762683066564,7765665430122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7322222029959,7332994692620), powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155)⟩ ![
    ⟨⟨powerIntervalFromScaled (626204791283/411159552000:ℚ) (24294595038124,24397016747032), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24385992304359,24489235137562)⟩,⟨powerIntervalFromScaled (93384005703740761/200000000000000000:ℚ) (3254508393739,3260054168508), powerIntervalFromScaled (495513857659753529/1000000000000000000:ℚ) (3552486933465,3558067665044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103294657983/68526592000:ℚ) (23770675122263,23868421786144), powerIntervalFromScaled (155266812943/102789888000:ℚ) (23875946582948,23974628211754)⟩,⟨powerIntervalFromScaled (82905607386520761/200000000000000000:ℚ) (2730862529689,2736243926201), powerIntervalFromScaled (444053165078953529/1000000000000000000:ℚ) (3022334569334,3027824581293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333424429757/205579776000:ℚ) (27741882648829,27876362319497), powerIntervalFromScaled (167037040847/102789888000:ℚ) (27856057675336,27991635672742)⟩,⟨powerIntervalFromScaled (162329757917840761/200000000000000000:ℚ) (7352155090014,7355585880596), powerIntervalFromScaled (845753911177753529/1000000000000000000:ℚ) (7812004869115,7814931109035)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155), powerIntervalFromScaled (223/256:ℚ) (7463414865098,7473721911535)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24385992304359,24489235137562), powerIntervalFromScaled (628435579409/411159552000:ℚ) (24477570131609,24581637354214)⟩,⟨powerIntervalFromScaled (93621016838801917/200000000000000000:ℚ) (3266690449503,3272238440116), powerIntervalFromScaled (124203268480409457/250000000000000000:ℚ) (3566224369811,3571805773299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (23875946582948,23974628211754), powerIntervalFromScaled (311183277823/205579776000:ℚ) (23981462786602,24081083781089)⟩,⟨powerIntervalFromScaled (83420102410581917/200000000000000000:ℚ) (2755878222970,2761270725277), powerIntervalFromScaled (111689429152284457/250000000000000000:ℚ) (3049505621026,3055003518348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (27856057675336,27991635672742), powerIntervalFromScaled (111574577877/68526592000:ℚ) (27970479419926,28107160363928)⟩,⟨powerIntervalFromScaled (163022324258341917/200000000000000000:ℚ) (7398435197069,7401817136999), powerIntervalFromScaled (212341343723259457/250000000000000000:ℚ) (7861222259336,7864092024160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7463414865098,7473721911535), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (628435579409/411159552000:ℚ) (24477570131609,24581637354214), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179)⟩,⟨powerIntervalFromScaled (234634251102689277/500000000000000000:ℚ) (3278664302817,3284214404243), powerIntervalFromScaled (249045256347831819/500000000000000000:ℚ) (3579748149689,3585330136231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311183277823/205579776000:ℚ) (23981462786602,24081083781089), powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639)⟩,⟨powerIntervalFromScaled (209828883852339277/500000000000000000:ℚ) (2780818496495,2786221728108), powerIntervalFromScaled (224723512370831819/500000000000000000:ℚ) (3076600940764,3082106335707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111574577877/68526592000:ℚ) (27970479419926,28107160363928), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28085147935330,28222936451658)⟩,⟨powerIntervalFromScaled (409279715518539277/500000000000000000:ℚ) (7444607207500,7447939973784), powerIntervalFromScaled (426480907121781819/500000000000000000:ℚ) (7910333558026,7913146504171)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (225/256:ℚ) (7606033115565,7615857097037)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179), powerIntervalFromScaled (126133273507/82231910400:ℚ) (24661267610248,24766993422588)⟩,⟨powerIntervalFromScaled (470410266540434547/1000000000000000000:ℚ) (3290428984228,3295981094984), powerIntervalFromScaled (49934615622738253/100000000000000000:ℚ) (3593057220784,3598639705464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639), powerIntervalFromScaled (312482581697/205579776000:ℚ) (24193229647789,24294742600778)⟩,⟨powerIntervalFromScaled (422199789973634547/1000000000000000000:ℚ) (2805681691695,2811095281614), powerIntervalFromScaled (45212107404638253/100000000000000000:ℚ) (3103618818574,3109131329226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28085147935330,28222936451658), powerIntervalFromScaled (67204607501/41115955200:ℚ) (28200063274185,28338963994432)⟩,⟨powerIntervalFromScaled (821992204557234547/1000000000000000000:ℚ) (7490669517268,7493952794414), powerIntervalFromScaled (85654321341178253/100000000000000000:ℚ) (7959337097374,7962092889107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7606033115565,7615857097037), powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039)⟩ ![
    ⟨⟨powerIntervalFromScaled (126133273507/82231910400:ℚ) (24661267610248,24766993422588), powerIntervalFromScaled (315890880799/205579776000:ℚ) (24753387332043,24859947352508)⟩,⟨powerIntervalFromScaled (471530361258812009/1000000000000000000:ℚ) (3301983540970,3307537563056), powerIntervalFromScaled (100115997368330103/200000000000000000:ℚ) (3606150547397,3611733449173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312482581697/205579776000:ℚ) (24193229647789,24294742600778), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24299480417548,24401945975767)⟩,⟨powerIntervalFromScaled (424726565012912009/1000000000000000000:ℚ) (2830466167117,2835889749810), powerIntervalFromScaled (90955969833510103/200000000000000000:ℚ) (3130557561293,3136076811551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67204607501/41115955200:ℚ) (28200063274185,28338963994432), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28315225489041,28455243050652)⟩,⟨powerIntervalFromScaled (825409927652512009/1000000000000000000:ℚ) (7536620533626,7539854013610), powerIntervalFromScaled (172021911331210103/200000000000000000:ℚ) (8008231220881,8010929530280)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039), powerIntervalFromScaled (227/256:ℚ) (7750078309437,7759401632655)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (24753387332043,24859947352508), powerIntervalFromScaled (632897155661/411159552000:ℚ) (24845687755667,24953085264950)⟩,⟨powerIntervalFromScaled (94525754098285661/200000000000000000:ℚ) (3313327036890,3318882875727), powerIntervalFromScaled (250895993470924639/500000000000000000:ℚ) (3619027110375,3624610352016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24299480417548,24401945975767), powerIntervalFromScaled (104593961857/68526592000:ℚ) (24405976154727,24509398743751)⟩,⟨powerIntervalFromScaled (85447615808385661/200000000000000000:ℚ) (2855170298181,2860603513556), powerIntervalFromScaled (228711667410974639/500000000000000000:ℚ) (3157415492332,3162941111876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28315225489041,28455243050652), powerIntervalFromScaled (337322341379/205579776000:ℚ) (28430634632354,28571773678620)⟩,⟨powerIntervalFromScaled (165762517238245661/200000000000000000:ℚ) (7582458675018,7585642057253), powerIntervalFromScaled (431830414154424639/500000000000000000:ℚ) (8057014283234,8059654790166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7750078309437,7759401632655), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (632897155661/411159552000:ℚ) (24845687755667,24953085264950), powerIntervalFromScaled (158503137431/102789888000:ℚ) (24938168916185,25046407198859)⟩,⟨powerIntervalFromScaled (3789643827517759/8000000000000000:ℚ) (3324458552380,3330016116745), powerIntervalFromScaled (502982139008998947/1000000000000000000:ℚ) (3631685907042,3637269415059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104593961857/68526592000:ℚ) (24405976154727,24509398743751), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764)⟩,⟨powerIntervalFromScaled (3437874546765759/8000000000000000:ℚ) (2879792476945,2885234970330), powerIntervalFromScaled (460051515799498947/1000000000000000000:ℚ) (3184190951461,3189722575730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337322341379/205579776000:ℚ) (28430634632354,28571773678620), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28546290756493,28688555936539)⟩,⟨powerIntervalFromScaled (6657601328867359/8000000000000000:ℚ) (7628182370968,7631315362274), powerIntervalFromScaled (867197012776998947/1000000000000000000:ℚ) (8105684650228,8108267042311)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (229/256:ℚ) (7895551962885,7904356891016)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (24938168916185,25046407198859), powerIntervalFromScaled (635127943787/411159552000:ℚ) (25030830848608,25139913193124)⟩,⟨powerIntervalFromScaled (59345058671939587/125000000000000000:ℚ) (3335377184315,3340936386280), powerIntervalFromScaled (504150425601630403/1000000000000000000:ℚ) (3644125951135,3649709655725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764), powerIntervalFromScaled (63016237889/41115955200:ℚ) (24619702754662,24725052706726)⟩,⟨powerIntervalFromScaled (54026908659402087/125000000000000000:ℚ) (2904331111887,2909782534002), powerIntervalFromScaled (462664376961830403/1000000000000000000:ℚ) (3210882294591,3216419564756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28546290756493,28688555936539), powerIntervalFromScaled (6639640103/4030976000:ℚ) (28662193913736,28805589882515)⟩,⟨powerIntervalFromScaled (104446581675789587/125000000000000000:ℚ) (7673790061998,7676872376569), powerIntervalFromScaled (870718094540730403/1000000000000000000:ℚ) (8154240698659,8156764671237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7895551962885,7904356891016), powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235)⟩ ![
    ⟨⟨powerIntervalFromScaled (635127943787/411159552000:ℚ) (25030830848608,25139913193124), powerIntervalFromScaled (12724866757/8223191040:ℚ) (25123673587890,25233603286573)⟩,⟨powerIntervalFromScaled (95158745527935257/200000000000000000:ℚ) (3346082045986,3351642800849), powerIntervalFromScaled (101059365870944287/200000000000000000:ℚ) (3656346272742,3661930107718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63016237889/41115955200:ℚ) (24619702754662,24725052706726), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24726933728816,24833254025444)⟩,⟨powerIntervalFromScaled (86936183649015257/200000000000000000:ℚ) (2928784627671,2934244634605), powerIntervalFromScaled (93052380648364287/200000000000000000:ℚ) (3237487893560,3243030456502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6639640103/4030976000:ℚ) (28662193913736,28805589882515), powerIntervalFromScaled (33927129719/20557977600:ℚ) (28778344156271,28922875574554)⟩,⟨powerIntervalFromScaled (167786006830495257/200000000000000000:ℚ) (7719280199515,7722311558889), powerIntervalFromScaled (174844811630564287/200000000000000000:ℚ) (8202680816232,8205146072340)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235), powerIntervalFromScaled (231/256:ℚ) (8042455580368,8050724234025)⟩ ![
    ⟨⟨powerIntervalFromScaled (12724866757/8223191040:ℚ) (25123673587890,25233603286573), powerIntervalFromScaled (637358731913/411159552000:ℚ) (25216697168934,25327477517971)⟩,⟨powerIntervalFromScaled (19072209505689391/40000000000000000:ℚ) (3356572267044,3362134493268), powerIntervalFromScaled (253210666489410063/500000000000000000:ℚ) (3668345918235,3673929820960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24726933728816,24833254025444), powerIntervalFromScaled (316380493319/205579776000:ℚ) (24834409893192,24941704984614)⟩,⟨powerIntervalFromScaled (17485250069393391/40000000000000000:ℚ) (2953151464945,2958619718131), powerIntervalFromScaled (233922039821560063/500000000000000000:ℚ) (3264006135934,3269553644215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (28778344156271,28922875574554), powerIntervalFromScaled (339920949127/205579776000:ℚ) (28894741536199,29040413070564)⟩,⟨powerIntervalFromScaled (33690891779213391/40000000000000000:ℚ) (7764651245730,7767631378758), powerIntervalFromScaled (438857444119060063/500000000000000000:ℚ) (8251003401465,8253409651799)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8042455580368,8050724234025), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (637358731913/411159552000:ℚ) (25216697168934,25327477517971), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25309901626584,25421535926027)⟩,⟨powerIntervalFromScaled (23889749193065769/50000000000000000:ℚ) (3366846993436,3372410612585), powerIntervalFromScaled (31720244953761313/62500000000000000:ℚ) (3680123950220,3685707861545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (316380493319/205579776000:ℚ) (24834409893192,24941704984614), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819)⟩,⟨powerIntervalFromScaled (21978312814355769/50000000000000000:ℚ) (2977430080124,2982906246311), powerIntervalFromScaled (29400680702461313/62500000000000000:ℚ) (3290435424802,3295987536640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (28894741536199,29040413070564), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29011386105530,29158202428357)⟩,⟨powerIntervalFromScaled (42279971029390769/50000000000000000:ℚ) (7809901673556,7812830316369), powerIntervalFromScaled (55074410593323813/62500000000000000:ℚ) (8299206863602,8301553826489)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (233/256:ℚ) (8190790654828,8198505013042)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25309901626584,25421535926027), powerIntervalFromScaled (639589520039/411159552000:ℚ) (25403286995634,25515778549388)⟩,⟨powerIntervalFromScaled (239381475421333351/500000000000000000:ℚ) (3376905387353,3382470324027), powerIntervalFromScaled (127151142764759343/250000000000000000:ℚ) (3691679447467,3697263311667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819), powerIntervalFromScaled (105893265731/68526592000:ℚ) (25050098014287,25159356070533)⟩,⟨powerIntervalFromScaled (220992959253883351/500000000000000000:ℚ) (3001618945194,3007102696422), powerIntervalFromScaled (118240580793384343/250000000000000000:ℚ) (3316774178583,3322330557826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29011386105530,29158202428357), powerIntervalFromScaled (341220253001/205579776000:ℚ) (29128277916187,29276243705647)⟩,⟨powerIntervalFromScaled (424455699368633351/500000000000000000:ℚ) (7855029966522,7857906862500), powerIntervalFromScaled (221162771671234343/250000000000000000:ℚ) (8347289622517,8349577023884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8190790654828,8198505013042), powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511)⟩ ![
    ⟨⟨powerIntervalFromScaled (639589520039/411159552000:ℚ) (25403286995634,25515778549388), powerIntervalFromScaled (320352457051/205579776000:ℚ) (25496853310821,25610205426643)⟩,⟨powerIntervalFromScaled (479709123199435041/1000000000000000000:ℚ) (3386746627178,3392312808945), powerIntervalFromScaled (127415817827500317/250000000000000000:ℚ) (3703011504870,3708595269576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105893265731/68526592000:ℚ) (25050098014287,25159356070533), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25158310081592,25268556320118)⟩,⟨powerIntervalFromScaled (444390225064735041/1000000000000000000:ℚ) (3025716547503,3031207561078), powerIntervalFromScaled (118874590164375317/250000000000000000:ℚ) (3343020830839,3348581146938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (29128277916187,29276243705647), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29245417020004,29394536960050)⟩,⟨powerIntervalFromScaled (852208215254735041/1000000000000000000:ℚ) (7900034618682,7902859518425), powerIntervalFromScaled (222024106162675317/250000000000000000:ℚ) (8395250108630,8397477681972)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (320352457051/205579776000:ℚ) (25496853310821,25610205426643), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25684528918292,25799612096895)⟩,⟨powerIntervalFromScaled (118040323305321963/250000000000000000:ℚ) (3308497774963,3314052847569), powerIntervalFromScaled (104035910615627163/200000000000000000:ℚ) (3816179234465,3821759146268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25158310081592,25268556320118), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795)⟩,⟨powerIntervalFromScaled (109576742574596963/250000000000000000:ℚ) (2964866180677,2970338289634), powerIntervalFromScaled (97797799453627163/200000000000000000:ℚ) (3483753914647,3489330068005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29245417020004,29394536960050), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29480437314020,29631879630187)⟩,⟨powerIntervalFromScaled (211754416034896963/250000000000000000:ℚ) (7829216115419,7832122659347), powerIntervalFromScaled (180681261281467163/200000000000000000:ℚ) (8609434830973,8611390188336)⟩⟩])

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25684528918292,25799612096895), powerIntervalFromScaled (322583245177/205579776000:ℚ) (25872928725826,25989756244310)⟩,⟨powerIntervalFromScaled (23693231240226903/50000000000000000:ℚ) (3326104900771,3331662715538), powerIntervalFromScaled (130555980242407749/250000000000000000:ℚ) (3838305925291,3843884484096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25593613014693,25707856790548)⟩,⟨powerIntervalFromScaled (22147939175921903/50000000000000000:ℚ) (3011362199120,3016848921907), powerIntervalFromScaled (123508493898357749/250000000000000000:ℚ) (3536859987928,3542439857201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29480437314020,29631879630187), powerIntervalFromScaled (57411418781/34263296000:ℚ) (29716447400503,29870230897782)⟩,⟨powerIntervalFromScaled (42672773218866903/50000000000000000:ℚ) (7917082286443,7919887388571), powerIntervalFromScaled (227567846579207749/250000000000000000:ℚ) (8706038887804,8707868813747)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (322583245177/205579776000:ℚ) (25872928725826,25989756244310), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480)⟩,⟨powerIntervalFromScaled (475480460348116383/1000000000000000000:ℚ) (3342835339064,3348395628441), powerIntervalFromScaled (131045056979290899/250000000000000000:ℚ) (3859517985792,3865095065889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25593613014693,25707856790548), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329)⟩,⟨powerIntervalFromScaled (447548889234816383/1000000000000000000:ℚ) (3057468841105,3062968979705), powerIntervalFromScaled (124754291650515899/250000000000000000:ℚ) (3589568592142,3595150953490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (29716447400503,29870230897782), powerIntervalFromScaled (4322097707/2569747200:ℚ) (29953447690992,30109591220324)⟩,⟨powerIntervalFromScaled (859832327815816383/1000000000000000000:ℚ) (8004426997602,8007129795694), powerIntervalFromScaled (229268883100390899/250000000000000000:ℚ) (8802126821202,8803830375087)⟩⟩])

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480), powerIntervalFromScaled (324814033303/205579776000:ℚ) (26251902044148,26372258196064)⟩,⟨powerIntervalFromScaled (477008680176766353/1000000000000000000:ℚ) (3358683414564,3364245930882), powerIntervalFromScaled (526048340513064861/1000000000000000000:ℚ) (3879808815365,3885384315502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26032846041319,26151159339357)⟩,⟨powerIntervalFromScaled (452077184009566353/1000000000000000000:ℚ) (3103174752582,3108687149173), powerIntervalFromScaled (503938454842364861/1000000000000000000:ℚ) (3641867847579,3647451521280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (29953447690992,30109591220324), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30191438595646,30349961053785)⟩,⟨powerIntervalFromScaled (866148148335766353/1000000000000000000:ℚ) (8091238746724,8093838434258), powerIntervalFromScaled (923818626285164861/1000000000000000000:ℚ) (8897686510550,8899262811290)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (324814033303/205579776000:ℚ) (26251902044148,26372258196064), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26442476104352,26564616610795)⟩,⟨powerIntervalFromScaled (478449165618239583/1000000000000000000:ℚ) (3373643707599,3379208222019), powerIntervalFromScaled (105565625293009513/200000000000000000:ℚ) (3899172063966,3904745906288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26032846041319,26151159339357), powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134)⟩,⟨powerIntervalFromScaled (456543565335339583/1000000000000000000:ℚ) (3148468806198,3153992342704), powerIntervalFromScaled (101759545179789513/200000000000000000:ℚ) (3693746094613,3699329944597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30191438595646,30349961053785), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30430420523252,30591340852632)⟩,⟨powerIntervalFromScaled (872402820768039583/1000000000000000000:ℚ) (8177506190532,8180002016195), powerIntervalFromScaled (186100110129749513/200000000000000000:ℚ) (8992705993793,8994154219344)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26442476104352,26564616610795), powerIntervalFromScaled (327044821429/205579776000:ℚ) (26633775463462,26757713723488)⟩,⟨powerIntervalFromScaled (479801798987931493/1000000000000000000:ℚ) (3387711053008,3393277354456), powerIntervalFromScaled (264759727289255947/500000000000000000:ℚ) (3917601630895,3923173759876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26476012649444,26598467841456)⟩,⟨powerIntervalFromScaled (460947931619831493/1000000000000000000:ℚ) (3193340096184,3198873693819), powerIntervalFromScaled (256797433187655947/500000000000000000:ℚ) (3745191888943,3750774822336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30430420523252,30591340852632), powerIntervalFromScaled (10284286123/6046464000:ℚ) (30670393881241,30833731069838)⟩,⟨powerIntervalFromScaled (878596240877931493/1000000000000000000:ℚ) (8263218142216,8265609409386), powerIntervalFromScaled (468560594606755947/500000000000000000:ℚ) (9087173465055,9088492851911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (327044821429/205579776000:ℚ) (26633775463462,26757713723488), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26825800394097,26951549837045)⟩,⟨powerIntervalFromScaled (240533231785870211/500000000000000000:ℚ) (3400880539139,3406448433244), powerIntervalFromScaled (16597568585572681/31250000000000000:ℚ) (3935091663686,3940662045061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26476012649444,26598467841456), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424)⟩,⟨powerIntervalFromScaled (232645091084970211/500000000000000000:ℚ) (3237777933491,3243320552300), powerIntervalFromScaled (2024725640141507/3906250000000000:ℚ) (3796193997068,3801774963719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (30670393881241,30833731069838), powerIntervalFromScaled (43870629007/25697472000:ℚ) (30911359075692,31077132156890)⟩,⟨powerIntervalFromScaled (442364152674820211/500000000000000000:ℚ) (8348363569076,8350649635315), powerIntervalFromScaled (14745006667544153/15625000000000000:ℚ) (9181077272332,9182267115018)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26825800394097,26951549837045), powerIntervalFromScaled (65855121911/41115955200:ℚ) (27018551168049,27146125253459)⟩,⟨powerIntervalFromScaled (482243043611267199/1000000000000000000:ℚ) (3413147506993,3418716815015), powerIntervalFromScaled (532636217891407459/1000000000000000000:ℚ) (3951636557112,3957205176803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424), powerIntervalFromScaled (164361940061/102789888000:ℚ) (26923116302194,27049786144462)⟩,⟨powerIntervalFromScaled (469570217177167199/1000000000000000000:ℚ) (3281771841173,3287322479560), powerIntervalFromScaled (523002306991707459/1000000000000000000:ℚ) (3846741391983,3852319383983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (30911359075692,31077132156890), powerIntervalFromScaled (11742144531/6852659200:ℚ) (31153316511341,31321544563802)⟩,⟨powerIntervalFromScaled (890798911770767199/1000000000000000000:ℚ) (8432931590256,8435111866791), powerIntervalFromScaled (950178148925707459/1000000000000000000:ℚ) (9274405915276,9275465565837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (65855121911/41115955200:ℚ) (27018551168049,27146125253459), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27212028056289,27341440273820)⟩,⟨powerIntervalFromScaled (15104107009024729/31250000000000000:ℚ) (3424507549475,3430078107232), powerIntervalFromScaled (133515349007461539/250000000000000000:ℚ) (3967230952301,3972797815336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (26923116302194,27049786144462), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325)⟩,⟨powerIntervalFromScaled (7402936526613927/15625000000000000:ℚ) (3325311549990,3330869244247), powerIntervalFromScaled (131903096320086539/250000000000000000:ℚ) (3896823249055,3902397300261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (31153316511341,31321544563802), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31396266591598,31566968739125)⟩,⟨powerIntervalFromScaled (28025248706812229/31250000000000000:ℚ) (8516911474562,8518985425771), powerIntervalFromScaled (239153560640086539/250000000000000000:ℚ) (9367148043049,9368076910540)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27212028056289,27341440273820), powerIntervalFromScaled (331506397681/205579776000:ℚ) (27406231328972,27537495198324)⟩,⟨powerIntervalFromScaled (96866298342258789/200000000000000000:ℚ) (3434956510756,3440528167543), powerIntervalFromScaled (535397602174210241/1000000000000000000:ℚ) (3981869735955,3987434865381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325), powerIntervalFromScaled (649651937/403097600:ℚ) (27374160438223,27505118069110)⟩,⟨powerIntervalFromScaled (95588649133058789/200000000000000000:ℚ) (3368386994212,3373950818034), powerIntervalFromScaled (532159889252810241/1000000000000000000:ℚ) (3946428942106,3951998127649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31396266591598,31566968739125), powerIntervalFromScaled (177431471839/102789888000:ℚ) (31640209718545,31813405129956)⟩,⟨powerIntervalFromScaled (180551069048438789/200000000000000000:ℚ) (8600292638342,8602259781236), powerIntervalFromScaled (962988595337410241/1000000000000000000:ℚ) (9459292452244,9460090002216)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (331506397681/205579776000:ℚ) (27406231328972,27537495198324), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (242621566448487231/500000000000000000:ℚ) (3444490485763,3450063103273), powerIntervalFromScaled (536644710357508433/1000000000000000000:ℚ) (3995548039672,4001111475469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27374160438223,27505118069110), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (241018021911037231/500000000000000000:ℚ) (3410988307635,3416557371639), powerIntervalFromScaled (536644710357508433/1000000000000000000:ℚ) (3995548039672,4001111475469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (31640209718545,31813405129956), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (454320485927137231/500000000000000000:ℚ) (8683064643448,8684924547155), powerIntervalFromScaled (969301095924708433/1000000000000000000:ℚ) (9550828084886,9551493838875)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T7Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T7Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T7Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T7Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T7Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T7Pack4Fast.wy smallRowParametersB1T7Pack4Fast.wz smallRowParametersB1T7Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T8Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7145423273129/8000000000000:ℚ),(3229311273129/8000000000000:ℚ),(4131/40000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1038068842458,1049220092210), powerIntervalFromScaled (44982853/535364000:ℚ) (52447332554,53762496437)⟩,⟨powerIntervalFromScaled (2622366627587231/500000000000000000:ℚ) (4355355374,4406778661), powerIntervalFromScaled (619810808396643423/1000000000000000000:ℚ) (4940873830141,4946160172398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (3978399/2141456000:ℚ) (16228494,17281774)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (559486661446843423/1000000000000000000:ℚ) (4248726806562,4254246321047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (12240313/401523000:ℚ) (6112995036,6330138648)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (559486661446843423/1000000000000000000:ℚ) (4248726806562,4254246321047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (52447332554,53762496437), powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437)⟩,⟨powerIntervalFromScaled (487695764702337463/1000000000000000000:ℚ) (3470182329957,3475757337427), powerIntervalFromScaled (873644646710542591/1000000000000000000:ℚ) (8194669021046,8197144018593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (16228494,17281774), powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112)⟩,⟨powerIntervalFromScaled (466984997634837463/1000000000000000000:ℚ) (3255175879651,3260721777620), powerIntervalFromScaled (868266774217442591/1000000000000000000:ℚ) (8120426898142,8122991599765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (6112995036,6330138648), powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168)⟩,⟨powerIntervalFromScaled (439737637529237463/1000000000000000000:ℚ) (2979141271432,2984617983978), powerIntervalFromScaled (867657097563242591/1000000000000000000:ℚ) (8112023965166,8114598755146)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437), powerIntervalFromScaled (257351689/1070728000:ℚ) (486852573117,493843101016)⟩,⟨powerIntervalFromScaled (817079667019990937/1000000000000000000:ℚ) (7424779348318,7428133284778), powerIntervalFromScaled (907238704755729217/1000000000000000000:ℚ) (8663320854385,8665206447065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (454705852565,461383441112), powerIntervalFromScaled (7463809213/25697472000:ℚ) (727291767329,736339282961)⟩,⟨powerIntervalFromScaled (792830048825490937/1000000000000000000:ℚ) (7102286045976,7105972887625), powerIntervalFromScaled (886757021999429217/1000000000000000000:ℚ) (8376594590072,8378845484585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1112039451527,1123620432175)⟩,⟨powerIntervalFromScaled (754101933904090937/1000000000000000000:ℚ) (6596902007822,6601065506303), powerIntervalFromScaled (859744764626929217/1000000000000000000:ℚ) (8003225548158,8005929763299)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (486852573117,493843101016), powerIntervalFromScaled (5106487/16730125:ℚ) (807980454307,817625870509)⟩,⟨powerIntervalFromScaled (21221061927940781/25000000000000000:ℚ) (7854090004009,7856967981818), powerIntervalFromScaled (469015859183360959/500000000000000000:ℚ) (9100190282508,9101491799533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (727291767329,736339282961), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444)⟩,⟨powerIntervalFromScaled (20566685153103281/25000000000000000:ℚ) (7499740384866,7503013865653), powerIntervalFromScaled (456993899472760959/500000000000000000:ℚ) (8758479920937,8760241075948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1112039451527,1123620432175), powerIntervalFromScaled (674132563/1606092000:ℚ) (1587474507532,1601315881962)⟩,⟨powerIntervalFromScaled (19261836899308281/25000000000000000:ℚ) (6809078677424,6813048956367), powerIntervalFromScaled (437756515262860959/500000000000000000:ℚ) (8220513071532,8222956603089)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (807980454307,817625870509), powerIntervalFromScaled (144618763/428291200:ℚ) (1000896663690,1011822625965)⟩,⟨powerIntervalFromScaled (176829041041972283/200000000000000000:ℚ) (8340254991594,8342551133224), powerIntervalFromScaled (18593317355397429/20000000000000000:ℚ) (8980818758499,8982283090213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1068048248827,1079376580444), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1264470059472,1276864553482)⟩,⟨powerIntervalFromScaled (171528202491632283/200000000000000000:ℚ) (7974377527403,7977115685194), powerIntervalFromScaled (18073181766357429/20000000000000000:ℚ) (8612985778417,8614936554159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1587474507532,1601315881962), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1858849389983,1873661636142)⟩,⟨powerIntervalFromScaled (159592260838432283/200000000000000000:ℚ) (7170141446786,7173760052342), powerIntervalFromScaled (17034329248947429/20000000000000000:ℚ) (7893316484635,7896149170907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (1000896663690,1011822625965), powerIntervalFromScaled (396278647/1070728000:ℚ) (1215742516177,1227886967012)⟩,⟨powerIntervalFromScaled (44320836065617179/50000000000000000:ℚ) (8371856927542,8374113734567), powerIntervalFromScaled (58238812995658089/62500000000000000:ℚ) (9011521765356,9012944448544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1264470059472,1276864553482), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486)⟩,⟨powerIntervalFromScaled (43000904613247179/50000000000000000:ℚ) (8006976052853,8009675843558), powerIntervalFromScaled (56591479272020589/62500000000000000:ℚ) (8638349243519,8640267229539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1858849389983,1873661636142), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2152936797095,2168589544021)⟩,⟨powerIntervalFromScaled (39617323180572179/50000000000000000:ℚ) (7095901849826,7099595061077), powerIntervalFromScaled (52876608456326839/62500000000000000:ℚ) (7815705855552,7818627865027)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1215742516177,1227886967012), powerIntervalFromScaled (862020773/2141456000:ℚ) (1452761029616,1466040930602)⟩,⟨powerIntervalFromScaled (884186018955423191/1000000000000000000:ℚ) (8340822464159,8343117901059), powerIntervalFromScaled (929509199962089277/1000000000000000000:ℚ) (8978588118929,8980055470310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1478481745220,1491873257486), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075)⟩,⟨powerIntervalFromScaled (858335558508123191/1000000000000000000:ℚ) (7983897891412,7986624864971), powerIntervalFromScaled (903235277057789277/1000000000000000000:ℚ) (8607032567606,8608991023238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2152936797095,2168589544021), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2469926475268,2486272482787)⟩,⟨powerIntervalFromScaled (782162863736923191/1000000000000000000:ℚ) (6961889746533,6965714642576), powerIntervalFromScaled (835789771870289277/1000000000000000000:ℚ) (7676729248379,7679808282978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1452761029616,1466040930602), powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148)⟩,⟨powerIntervalFromScaled (877456516917358883/1000000000000000000:ℚ) (8247423712912,8249834349068), powerIntervalFromScaled (36909390328297879/40000000000000000:ℚ) (8882304115500,8883901005797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1710239805746,1724545535075), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785)⟩,⟨powerIntervalFromScaled (852603954653658883/1000000000000000000:ℚ) (7905442389586,7908261015264), powerIntervalFromScaled (35879475223777879/40000000000000000:ℚ) (8519416111788,8521486872599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2469926475268,2486272482787), powerIntervalFromScaled (882523/1606092:ℚ) (2809997290784,2826873307367)⟩,⟨powerIntervalFromScaled (767418168495458883/1000000000000000000:ℚ) (6769317893549,6773325153188), powerIntervalFromScaled (32840728545689879/40000000000000000:ℚ) (7477590840955,7480888213514)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148), powerIntervalFromScaled (107041121/214145600:ℚ) (2299026437916,2315024281719)⟩,⟨powerIntervalFromScaled (33427013730576441/40000000000000000:ℚ) (7675180154915,7678260918430), powerIntervalFromScaled (462020940062784951/500000000000000000:ℚ) (8900856020553,8902428073852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1959891222785,1975015445785), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969)⟩,⟨powerIntervalFromScaled (32567723881576441/40000000000000000:ℚ) (7386150191938,7389545142098), powerIntervalFromScaled (449635234354334951/500000000000000000:ℚ) (8551403682065,8553433599248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2809997290784,2826873307367), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3560050705058,3577436686078)⟩,⟨powerIntervalFromScaled (28377364113140441/40000000000000000:ℚ) (6029124757140,6033753476068), powerIntervalFromScaled (407129930954384951/500000000000000000:ℚ) (7387042932144,7390436937905)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2299026437916,2315024281719), powerIntervalFromScaled (151167271/267682000:ℚ) (2977815878410,2994880204859)⟩,⟨powerIntervalFromScaled (397612061908115363/500000000000000000:ℚ) (7133919326242,7137574478794), powerIntervalFromScaled (88405835457053667/100000000000000000:ℚ) (8339047465355,8341345106387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2513421208555,2529846743969), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930)⟩,⟨powerIntervalFromScaled (389491053054565363/500000000000000000:ℚ) (6920200941221,6924066008462), powerIntervalFromScaled (86261887750663667/100000000000000000:ℚ) (8042691353682,8045348878205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3560050705058,3577436686078), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4404353097021,4421421618246)⟩,⟨powerIntervalFromScaled (326284991238765363/500000000000000000:ℚ) (5330557525365,5335646420346), powerIntervalFromScaled (75795592785633667/100000000000000000:ℚ) (6646655562314,6650774668575)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2977815878410,2994880204859), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (414954206079612769/500000000000000000:ℚ) (7597239859980,7600406997817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3140096477604,3157300381930), powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685)⟩,⟨powerIntervalFromScaled (162583558796254207/250000000000000000:ℚ) (5303661181692,5308765129662), powerIntervalFromScaled (406840176119912769/500000000000000000:ℚ) (7379295229270,7382697425610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4404353097021,4421421618246), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (343627345149062769/500000000000000000:ℚ) (5753370146330,5758196016407)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927263972861109063/1000000000000000000:ℚ) (8946640109605,8948150617515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4616520500173,4633382876685), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927263972861109063/1000000000000000000:ℚ) (8946640109605,8948150617515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (750897236451509063/1000000000000000000:ℚ) (6555622258578,6559822157170)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (89889427/66920500:ℚ) (18637828346169,18692905133087)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (482178910375542591/1000000000000000000:ℚ) (3412478491023,3418047723659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16604380683344,16644332811796)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (277321678246442591/1000000000000000000:ℚ) (1510063146739,1514399084663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22149382616956,22233017525797)⟩,⟨powerIntervalFromScaled (273440155652692207/1000000000000000000:ℚ) (1479014336891,1483307861678), powerIntervalFromScaled (836190149646542591/1000000000000000000:ℚ) (7682150210358,7685223190986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (89889427/66920500:ℚ) (18637828346169,18692905133087), powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714)⟩,⟨powerIntervalFromScaled (121526176362937463/1000000000000000000:ℚ) (447573193750,449686988159), powerIntervalFromScaled (182209436119797319/250000000000000000:ℚ) (6273746919916,6278184713704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16604380683344,16644332811796), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (114262601435697319/250000000000000000:ℚ) (3153622048318,3159146789345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22149382616956,22233017525797), powerIntervalFromScaled (79676453/50190375:ℚ) (26515337159464,26638161606451)⟩,⟨powerIntervalFromScaled (472681603441637463/1000000000000000000:ℚ) (3313872968762,3319428893547), powerIntervalFromScaled (279944807813222319/250000000000000000:ℚ) (11811582088818,11814569729864)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714), powerIntervalFromScaled (1646621269/1070728000:ℚ) (24796462243223,24903412899870)⟩,⟨powerIntervalFromScaled (81751677495417607/200000000000000000:ℚ) (2675023869874,2680379217527), powerIntervalFromScaled (749850089162643423/1000000000000000000:ℚ) (6542152011958,6546363703373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19945502263010,20010873351350), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21737198990498,21817335108140)⟩,⟨powerIntervalFromScaled (27843886413917607/200000000000000000:ℚ) (546852757620,549268503748), powerIntervalFromScaled (441242309989643423/1000000000000000000:ℚ) (2994178546897,2999659996602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26515337159464,26638161606451), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28853646088083,28998914834472)⟩,⟨powerIntervalFromScaled (159240584342997607/200000000000000000:ℚ) (7146865345070,7150507467417), powerIntervalFromScaled (1159400282622843423/1000000000000000000:ℚ) (12431747378311,12435858518370)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (1646621269/1070728000:ℚ) (24796462243223,24903412899870), powerIntervalFromScaled (429021187/267682000:ℚ) (27055383618653,27183307122317)⟩,⟨powerIntervalFromScaled (250578856683389277/500000000000000000:ℚ) (3612286603841,3617869676255), powerIntervalFromScaled (864509219229564279/1000000000000000000:ℚ) (8068682538501,8071309153442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21737198990498,21817335108140), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801)⟩,⟨powerIntervalFromScaled (97615694047139277/500000000000000000:ℚ) (900154889866,903448179084), powerIntervalFromScaled (516825268577964279/1000000000000000000:ℚ) (3779964238887,3785545944794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28853646088083,28998914834472), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31296125869179,31465807133964)⟩,⟨powerIntervalFromScaled (453438048926389277/500000000000000000:ℚ) (8658217735417,8660109956770), powerIntervalFromScaled (1292759220394264279/1000000000000000000:ℚ) (14592184302334,14600563181383)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27055383618653,27183307122317), powerIntervalFromScaled (1785548227/1070728000:ℚ) (29418126881938,29568952594919)⟩,⟨powerIntervalFromScaled (593725949630816383/1000000000000000000:ℚ) (4637466998973,4642874972114), powerIntervalFromScaled (97954207346048253/100000000000000000:ℚ) (9699930824768,9700379056599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23610142422858,23706467615801), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088)⟩,⟨powerIntervalFromScaled (249201830051316383/1000000000000000000:ℚ) (1289901501532,1293914500239), powerIntervalFromScaled (59051286147738253/100000000000000000:ℚ) (4600523540623,4605944306528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31296125869179,31465807133964), powerIntervalFromScaled (5724464303/3212184000:ℚ) (33843218824540,34039330248382)⟩,⟨powerIntervalFromScaled (1017800174683416383/1000000000000000000:ℚ) (10263061179665,10263465992749), powerIntervalFromScaled (142657983880678253/100000000000000000:ℚ) (16868530581383,16881933580915)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (29418126881938,29568952594919), powerIntervalFromScaled (3640559933/2141456000:ℚ) (30638574295323,30801590498838)⟩,⟨powerIntervalFromScaled (379750802709670211/500000000000000000:ℚ) (6666643399306,6670744512434), powerIntervalFromScaled (968981570790464861/1000000000000000000:ℚ) (9546187941985,9546860409080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25564683474396,25678660475088), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26572659517611,26696022718023)⟩,⟨powerIntervalFromScaled (187078632332570211/500000000000000000:ℚ) (2348065417868,2353231456421), powerIntervalFromScaled (558424792708964861/1000000000000000000:ℚ) (4236846643361,4242368741355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (33843218824540,34039330248382), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35156129438149,35366227600441)⟩,⟨powerIntervalFromScaled (601005399839770211/500000000000000000:ℚ) (13109948839287,13115342454521), powerIntervalFromScaled (1425445280950764861/1000000000000000000:ℚ) (16848790675790,16862147999347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/2141456000:ℚ) (30638574295323,30801590498838), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (404238714766037231/500000000000000000:ℚ) (7309852454674,7313327511467), powerIntervalFromScaled (1024109110740207459/1000000000000000000:ℚ) (10356822348210,10357373939735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26572659517611,26696022718023), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (200942975880437231/500000000000000000:ℚ) (2608998519335,2614320780774), powerIntervalFromScaled (591452725173007459/1000000000000000000:ℚ) (4611320076326,4616737149970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35156129438149,35366227600441), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (630116471907337231/500000000000000000:ℚ) (14055079114329,14062348479320), powerIntervalFromScaled (1490019675472607459/1000000000000000000:ℚ) (17984002091247,18000042120477)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T8Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T8Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1038068842458,1049220092210), powerIntervalFromScaled (221487453/428291200:ℚ) (2470888528118,2487236333614)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (411081914929843423/1000000000000000000:ℚ) (2697466344751,2702832372396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (461763727/1070728000:ℚ) (1681319261643,1695519472395)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2470888528118,2487236333614), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3433403797260,3450760833394)⟩,⟨powerIntervalFromScaled (168047258406637463/1000000000000000000:ℚ) (721667792277,724550898487), powerIntervalFromScaled (116063554448997319/250000000000000000:ℚ) (3227158126137,3232698673670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1453487877314,1466770961792), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2198724084239,2214489889592)⟩,⟨powerIntervalFromScaled (291674352786837463/1000000000000000000:ℚ) (1626655231850,1631141936907), powerIntervalFromScaled (141498570719097319/250000000000000000:ℚ) (4321767054984,4327269584248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1681319261643,1695519472395), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2627834131289,2644452037640)⟩,⟨powerIntervalFromScaled (248678137982037463/1000000000000000000:ℚ) (1285908101216,1289914742389), powerIntervalFromScaled (135802786110872319/250000000000000000:ℚ) (4067816995606,4073370310116)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3433403797260,3450760833394), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3977630709457,3994965414222)⟩,⟨powerIntervalFromScaled (309885077670892207/1000000000000000000:ℚ) (1778539591320,1783203781927), powerIntervalFromScaled (451345592809131363/1000000000000000000:ℚ) (3095775745752,3101286227666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2198724084239,2214489889592), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2632696632015,2649322185255)⟩,⟨powerIntervalFromScaled (444449400567592207/1000000000000000000:ℚ) (3026310425639,3031801614507), powerIntervalFromScaled (574813564111231363/1000000000000000000:ℚ) (4421389393367,4426865744240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2627834131289,2644452037640), powerIntervalFromScaled (499341369/856582400:ℚ) (3185167015569,3202402570340)⟩,⟨powerIntervalFromScaled (389141362059092207/1000000000000000000:ℚ) (2487972045672,2493227027251), powerIntervalFromScaled (531902559406231363/1000000000000000000:ℚ) (3943616520190,3949186006994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3977630709457,3994965414222), powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657)⟩,⟨powerIntervalFromScaled (334641252860011731/1000000000000000000:ℚ) (1991873227541,1996753774664), powerIntervalFromScaled (470505326121142591/1000000000000000000:ℚ) (3291409084149,3296961359416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2632696632015,2649322185255), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490)⟩,⟨powerIntervalFromScaled (480231984476711731/1000000000000000000:ℚ) (3392188912130,3397755763808), powerIntervalFromScaled (604998733865342591/1000000000000000000:ℚ) (4767827818859,4773187109038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3185167015569,3202402570340), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820)⟩,⟨powerIntervalFromScaled (411087083143711731/1000000000000000000:ℚ) (2697516330634,2702882381749), powerIntervalFromScaled (549751695509942591/1000000000000000000:ℚ) (4140213863936,4145755086931)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4873682556349,4890233651232)⟩,⟨powerIntervalFromScaled (377440611998390937/1000000000000000000:ℚ) (2378498893192,2383685330719), powerIntervalFromScaled (445010275021012659/1000000000000000000:ℚ) (3031941153864,3037433995949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3361546461099,3378877323741)⟩,⟨powerIntervalFromScaled (528576244747490937/1000000000000000000:ℚ) (3907320492804,3912893593846), powerIntervalFromScaled (590627224005112659/1000000000000000000:ℚ) (4601836827201,4607257146031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4128016484481,4145280881172)⟩,⟨powerIntervalFromScaled (451935889004390937/1000000000000000000:ℚ) (3101745311632,3107257340408), powerIntervalFromScaled (521502683295312659/1000000000000000000:ℚ) (3830495099116,3836074157684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4873682556349,4890233651232), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5193787810534,5209862463882)⟩,⟨powerIntervalFromScaled (94683683489457683/250000000000000000:ℚ) (2390528736432,2395723073928), powerIntervalFromScaled (444859351621029217/1000000000000000000:ℚ) (3030425673418,3035918072110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3361546461099,3378877323741), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651)⟩,⟨powerIntervalFromScaled (133858889320232683/250000000000000000:ℚ) (3982285805639,3987850884597), powerIntervalFromScaled (596072961146029217/1000000000000000000:ℚ) (4664512454617,4669910779362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4128016484481,4145280881172), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4471076109402,4488084886509)⟩,⟨powerIntervalFromScaled (112728122923782683/250000000000000000:ℚ) (3091398219688,3096907556181), powerIntervalFromScaled (519425958807829217/1000000000000000000:ℚ) (3808033282361,3813613643330)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5193787810534,5209862463882), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5524669167832,5540153691678)⟩,⟨powerIntervalFromScaled (9414742375018281/25000000000000000:ℚ) (2370599617108,2375780817001), powerIntervalFromScaled (220633455399547671/500000000000000000:ℚ) (2994424602701,2999906128965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3625461673219,3642854230651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3899935899159,3917296486797)⟩,⟨powerIntervalFromScaled (13471885387220781/25000000000000000:ℚ) (4020052033184,4025612257532), powerIntervalFromScaled (299049762265297671/500000000000000000:ℚ) (4687905916857,4693295704229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4471076109402,4488084886509), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4828634844112,4845245183391)⟩,⟨powerIntervalFromScaled (11152013645735781/25000000000000000:ℚ) (3042695145145,3048191100609), powerIntervalFromScaled (256769040456147671/500000000000000000:ℚ) (3744581569611,3750164520190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5524669167832,5540153691678), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5866364370569,5881141561814)⟩,⟨powerIntervalFromScaled (371020025498627301/1000000000000000000:ℚ) (2319104219453,2324250290039), powerIntervalFromScaled (217125029447610959/500000000000000000:ℚ) (2924506750824,2929965278367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3899935899159,3917296486797), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591)⟩,⟨powerIntervalFromScaled (538909801420927301/1000000000000000000:ℚ) (4020430134862,4025990307879), powerIntervalFromScaled (298361692881260959/500000000000000000:ℚ) (4672016474907,4677412080418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4828634844112,4845245183391), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5200755979168,5216819206385)⟩,⟨powerIntervalFromScaled (437452261041527301/1000000000000000000:ℚ) (2956348482210,2961817794642), powerIntervalFromScaled (251926745633610959/500000000000000000:ℚ) (3640962865368,3646546526092)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5866364370569,5881141561814), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6218910218981,6232859437544)⟩,⟨powerIntervalFromScaled (72408304810392283/200000000000000000:ℚ) (2236861709534,2241948059908), powerIntervalFromScaled (8476549522873429/20000000000000000:ℚ) (2821639208140,2827059269823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4185012854530,4202243802591), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622)⟩,⟨powerIntervalFromScaled (107110799368832283/200000000000000000:ℚ) (3983584248107,3989149169145), powerIntervalFromScaled (11839252554951429/20000000000000000:ℚ) (4617180905599,4622595958867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5200755979168,5216819206385), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5587500849614,5602862595632)⟩,⟨powerIntervalFromScaled (85008241648632283/200000000000000000:ℚ) (2833557324318,2838982130169), powerIntervalFromScaled (9807766305675429/20000000000000000:ℚ) (3498457965537,3504035269897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6218910218981,6232859437544), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6582342620070,6595339863227)⟩,⟨powerIntervalFromScaled (17483571584542179/50000000000000000:ℚ) (2125129216658,2130127044481), powerIntervalFromScaled (25626228275089339/62500000000000000:ℚ) (2687198688455,2692559865200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4480734971590,4497734709622), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587)⟩,⟨powerIntervalFromScaled (26441237737742179/50000000000000000:ℚ) (3910028448707,3915601297693), powerIntervalFromScaled (36489823571283089/62500000000000000:ℚ) (4524072339290,4529518145986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5587500849614,5602862595632), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5988928959727,6003429311897)⟩,⟨powerIntervalFromScaled (20443124341192179/50000000000000000:ℚ) (2676028053486,2681383885101), powerIntervalFromScaled (29572536833633089/62500000000000000:ℚ) (3318823731016,3324380428990)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6582342620070,6595339863227), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6956696632694,6968614605869)⟩,⟨powerIntervalFromScaled (333928651428723191/1000000000000000000:ℚ) (1985624558042,1990499280261), powerIntervalFromScaled (392849189572789277/1000000000000000000:ℚ) (2522991825093,2528267174388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4787143477154,4803806632587), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723)⟩,⟨powerIntervalFromScaled (518740516543323191/1000000000000000000:ℚ) (3800628879500,3806209625818), powerIntervalFromScaled (572369103864389277/1000000000000000000:ℚ) (4393703759506,4399187730337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5988928959727,6003429311897), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6405098095958,6418571740711)⟩,⟨powerIntervalFromScaled (388932937944523191/1000000000000000000:ℚ) (2486008193146,2491262010483), powerIntervalFromScaled (452190555607089277/1000000000000000000:ℚ) (3104321853562,3109834544596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6956696632694,6968614605869), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7342006509249,7352714693532)⟩,⟨powerIntervalFromScaled (314834029878958883/1000000000000000000:ℚ) (1820562872902,1825272616467), powerIntervalFromScaled (14893647915985879/40000000000000000:ℚ) (2331286439085,2336440975478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5104278463489,5120495954723), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500)⟩,⟨powerIntervalFromScaled (505321691482158883/1000000000000000000:ℚ) (3656611441303,3662195278420), powerIntervalFromScaled (22303320592805879/40000000000000000:ℚ) (4227436455392,4232960563919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6405098095958,6418571740711), powerIntervalFromScaled (536919011/642436800:ℚ) (6836064429541,6848340786945)⟩,⟨powerIntervalFromScaled (365271420537658883/1000000000000000000:ℚ) (2266337334124,2271445607229), powerIntervalFromScaled (17100042062929879/40000000000000000:ℚ) (2857760977854,2863195184553)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7342006509249,7352714693532), powerIntervalFromScaled (814772927/856582400:ℚ) (8993463564507,8997965115351)⟩,⟨powerIntervalFromScaled (6695250396048441/40000000000000000:ℚ) (717456176520,720328851687), powerIntervalFromScaled (37976034743723667/100000000000000000:ℚ) (2400076440599,2405276982629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5432178953000,5447838077500), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516)⟩,⟨powerIntervalFromScaled (15229466143388441/40000000000000000:ℚ) (2409176490850,2414382892850), powerIntervalFromScaled (57074310306213667/100000000000000000:ℚ) (4375318884781,4380807769657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6836064429541,6848340786945), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8708973647613,8714654043662)⟩,⟨powerIntervalFromScaled (7828494682804441/40000000000000000:ℚ) (903425471455,906725738653), powerIntervalFromScaled (43035455540803667/100000000000000000:ℚ) (2885920851141,2891365604038)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8993463564507,8997965115351), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (7848905442579207/250000000000000000:ℚ) (60881419541,61354309602), powerIntervalFromScaled (114171821774762769/500000000000000000:ℚ) (1133972795673,1137722988580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6852182129295,6864411178516), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (221235893535362769/500000000000000000:ℚ) (3006483655163,3011968896049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8708973647613,8714654043662), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (7848905442579207/250000000000000000:ℚ) (60881419541,61354309602), powerIntervalFromScaled (128396317619462769/500000000000000000:ℚ) (1348229650835,1352333397456)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (2594629349/2141456000:ℚ) (14993486066046,15022294858875)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29963158871/80000000000:ℚ) (2351601756465,2356770195951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15750765417904,15784714908879)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4507814908879/10000000000000:ℚ) (3090074534559,3095583522846)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (14993486066046,15022294858875), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17350514037973,17395884990599)⟩,⟨powerIntervalFromScaled (45859214882192283/200000000000000000:ℚ) (1140951163114,1144713782624), powerIntervalFromScaled (22088774409157879/40000000000000000:ℚ) (4167634758673,4173170898813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12159878117823,12171153229969), powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9719505043013879/40000000000000000:ℚ) (1242773018903,1246709775365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15750765417904,15784714908879), powerIntervalFromScaled (574496653/428291200:ℚ) (18583479037009,18638137253856)⟩,⟨powerIntervalFromScaled (61004801919352283/200000000000000000:ℚ) (1737571036066,1742189365830), powerIntervalFromScaled (27057783462185879/40000000000000000:ℚ) (5620482043974,5625395826907)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17350514037973,17395884990599), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18597058536621,18651821264648)⟩,⟨powerIntervalFromScaled (10256911699145781/25000000000000000:ℚ) (2689679871633,2695042226046), powerIntervalFromScaled (298259551071610959/500000000000000000:ℚ) (4669659214567,4675055676249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14279439019897,14303567649063), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15406554213662,15438145016425)⟩,⟨powerIntervalFromScaled (2579224153955781/25000000000000000:ℚ) (351590226060,353380060001), powerIntervalFromScaled (137575738660460959/500000000000000000:ℚ) (1492677856208,1496990166318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18583479037009,18638137253856), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20092465815535,20159019947613)⟩,⟨powerIntervalFromScaled (13339324196735781/25000000000000000:ℚ) (3961884314300,3967451790106), powerIntervalFromScaled (373619485219860959/500000000000000000:ℚ) (6508602052069,6512842932641)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18597058536621,18651821264648), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19237411222770,19297155440210)⟩,⟨powerIntervalFromScaled (126011708502032683/250000000000000000:ℚ) (3643022343896,3648606033654), powerIntervalFromScaled (606563151276929217/1000000000000000000:ℚ) (4786010695218,4791362762185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15406554213662,15438145016425), powerIntervalFromScaled (12838749773/10278988800:ℚ) (15987024517166,16022613784161)⟩,⟨powerIntervalFromScaled (46249100428057683/250000000000000000:ℚ) (831471371824,834613842937), powerIntervalFromScaled (279108985672029217/1000000000000000000:ℚ) (1524429630794,1528784864212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20092465815535,20159019947613), powerIntervalFromScaled (12139584997/8565824000:ℚ) (20870228457753,20943128145486)⟩,⟨powerIntervalFromScaled (163396890474882683/250000000000000000:ℚ) (5342813622516,5347895589876), powerIntervalFromScaled (771160421804529217/1000000000000000000:ℚ) (6818028672967,6821990579118)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19237411222770,19297155440210), powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736)⟩,⟨powerIntervalFromScaled (534825099398590937/1000000000000000000:ℚ) (3975595568922,3981161451382), powerIntervalFromScaled (641471426872212659/1000000000000000000:ℚ) (5197471997739,5202633346461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (15987024517166,16022613784161), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734)⟩,⟨powerIntervalFromScaled (209786428838190937/1000000000000000000:ℚ) (1000794416081,1004294454619), powerIntervalFromScaled (307918566472012659/1000000000000000000:ℚ) (1761929082795,1766574853938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (20870228457753,20943128145486), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900)⟩,⟨powerIntervalFromScaled (698106822896890937/1000000000000000000:ℚ) (5887775076275,5892507297863), powerIntervalFromScaled (820367736888612659/1000000000000000000:ℚ) (7468860382197,7472167144635)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20552378112752,20622667512572)⟩,⟨powerIntervalFromScaled (141088729536562599/250000000000000000:ℚ) (4303329450459,4308836445189), powerIntervalFromScaled (675155148324042591/1000000000000000000:ℚ) (5604697809201,5609621720029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17181899427461,17226032172327)⟩,⟨powerIntervalFromScaled (58329262230162599/250000000000000000:ℚ) (1170563669445,1174378304122), powerIntervalFromScaled (335491614299542591/1000000000000000000:ℚ) (1999338145319,2004225612108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900), powerIntervalFromScaled (443741869/302323200:ℚ) (22472446099739,22558848974592)⟩,⟨powerIntervalFromScaled (185447912658762599/250000000000000000:ℚ) (6438788912603,6443089690405), powerIntervalFromScaled (868773294526042591/1000000000000000000:ℚ) (8127410194958,8129966502581)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (35/64:ℚ) (2781779543936,2798619323585)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20552378112752,20622667512572), powerIntervalFromScaled (48578231983/34263296000:ℚ) (20888272045595,20961320610160)⟩,⟨powerIntervalFromScaled (122390061754768627/200000000000000000:ℚ) (4848794393044,4854120716296), powerIntervalFromScaled (67344106075313941/100000000000000000:ℚ) (5583737480684,5588674736451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17181899427461,17226032172327), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17487703347275,17534087514045)⟩,⟨powerIntervalFromScaled (54980488048948627/200000000000000000:ℚ) (1490686985701,1494996570521), powerIntervalFromScaled (33071775114163941/100000000000000000:ℚ) (1957547226485,1962395405694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22472446099739,22558848974592), powerIntervalFromScaled (76085769667/51394944000:ℚ) (22882750036962,22972700305514)⟩,⟨powerIntervalFromScaled (160791421494508627/200000000000000000:ℚ) (7249691922331,7253229292780), powerIntervalFromScaled (87457903028853941/100000000000000000:ℚ) (8207590426722,8210049707438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2781779543936,2798619323585), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (20888272045595,20961320610160), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21227031729620,21302889140572)⟩,⟨powerIntervalFromScaled (626211668785211731/1000000000000000000:ℚ) (5016265002223,5021516670248), powerIntervalFromScaled (1345508626302893/1953125000000000:ℚ) (5773688402505,5778500418183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17487703347275,17534087514045), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522)⟩,⟨powerIntervalFromScaled (286154798953211731/1000000000000000000:ℚ) (1581488282409,1585918139284), powerIntervalFromScaled (5361162500970019/15625000000000000:ℚ) (2066654267574,2071602241199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (22882750036962,22972700305514), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23296961195319,23390528312826)⟩,⟨powerIntervalFromScaled (825659467921911731/1000000000000000000:ℚ) (7539979120952,7543208944555), powerIntervalFromScaled (14026005217070019/15625000000000000:ℚ) (8528901579357,8530960247504)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21227031729620,21302889140572), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21568659569331,21647375772480)⟩,⟨powerIntervalFromScaled (640154338360160429/1000000000000000000:ℚ) (5181750413580,5186919982733), powerIntervalFromScaled (704043549783131363/1000000000000000000:ℚ) (5961723229502,5966401936688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17796346593847,17845028974522), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18107831758058,18158859426872)⟩,⟨powerIntervalFromScaled (297085824782860429/1000000000000000000:ℚ) (1671332813742,1675873876937), powerIntervalFromScaled (355191915222331363/1000000000000000000:ℚ) (2174765301142,2179803527971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23296961195319,23390528312826), powerIntervalFromScaled (77385073541/51394944000:ℚ) (23715083230742,23812337055887)⟩,⟨powerIntervalFromScaled (847147284930060429/1000000000000000000:ℚ) (7830982129498,7833886649213), powerIntervalFromScaled (920539678123831363/1000000000000000000:ℚ) (8851177487812,8852815918039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21568659569331,21647375772480), powerIntervalFromScaled (24846813023/17131648000:ℚ) (21913157953035,21994783156780)⟩,⟨powerIntervalFromScaled (653776730791549227/1000000000000000000:ℚ) (5345093038994,5350173713237), powerIntervalFromScaled (718868666014064343/1000000000000000000:ℚ) (6147675761789,6152213794454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18107831758058,18158859426872), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408)⟩,⟨powerIntervalFromScaled (307693949664249227/1000000000000000000:ℚ) (1760035005734,1764678661467), powerIntervalFromScaled (366948522676864343/1000000000000000000:ℚ) (2281691215645,2286810677349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (23715083230742,23812337055887), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24137119771718,24238130563925)⟩,⟨powerIntervalFromScaled (868419096932649227/1000000000000000000:ℚ) (8122526738791,8125088917338), powerIntervalFromScaled (943203406728564343/1000000000000000000:ℚ) (9174237664788,9175436992294)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (21913157953035,21994783156780), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22260529253066,22345113926837)⟩,⟨powerIntervalFromScaled (667077301196118759/1000000000000000000:ℚ) (5506141023724,5511126641745), powerIntervalFromScaled (733374019265456387/1000000000000000000:ℚ) (6331385435959,6335776117869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18422161411818,18475581723408), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18739338108357,18795198695958)⟩,⟨powerIntervalFromScaled (317977647074418759/1000000000000000000:ℚ) (1847419791995,1852157874680), powerIntervalFromScaled (378382496177556387/1000000000000000000:ℚ) (2387252486973,2392444682087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24137119771718,24238130563925), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24563074419727,24667912836507)⟩,⟨powerIntervalFromScaled (889473483064418759/1000000000000000000:ℚ) (8414444012538,8416647526138), powerIntervalFromScaled (965653910232456387/1000000000000000000:ℚ) (9497906788709,9498648903351)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22260529253066,22345113926837), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22610775826015,22698370698739)⟩,⟨powerIntervalFromScaled (680054544399692207/1000000000000000000:ℚ) (5664747990833,5669633012862), powerIntervalFromScaled (747557908962575501/1000000000000000000:ℚ) (6512697081599,6516934413425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18739338108357,18795198695958), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178)⟩,⟨powerIntervalFromScaled (327935429928792207/1000000000000000000:ℚ) (1933321769032,1938146555592), powerIntervalFromScaled (389492154706475501/1000000000000000000:ℚ) (2491278475152,2496535411588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24563074419727,24667912836507), powerIntervalFromScaled (9916753669/6424368000:ℚ) (24992950749659,25101687844008)⟩,⟨powerIntervalFromScaled (910309061065792207/1000000000000000000:ℚ) (8706569995105,8708399226950), powerIntervalFromScaled (987889623489475501/1000000000000000000:ℚ) (9822014427026,9822281967146)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (81/128:ℚ) (3790557634518,3807942254227)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22610775826015,22698370698739), powerIntervalFromScaled (101246242197/68526592000:ℚ) (22786978072016,22876097148242)⟩,⟨powerIntervalFromScaled (703969742534575437/1000000000000000000:ℚ) (5960802062343,5965481444741), powerIntervalFromScaled (185893196357997319/250000000000000000:ℚ) (6461589388016,6465870729348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19059364382516,19117713156178), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19220446898379,19280057817367)⟩,⟨powerIntervalFromScaled (348828598184675437/1000000000000000000:ℚ) (2117583566214,2122575099509), powerIntervalFromScaled (95992213086122319/250000000000000000:ℚ) (2439382365471,2444607845642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (24992950749659,25101687844008), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25209360655331,25320073856223)⟩,⟨powerIntervalFromScaled (942187234898975437/1000000000000000000:ℚ) (9159673056773,9160892555996), powerIntervalFromScaled (246992614057522319/250000000000000000:ℚ) (9823199010861,9823464786416)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3790557634518,3807942254227), powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (22786978072016,22876097148242), powerIntervalFromScaled (50809020109/34263296000:ℚ) (22963900012946,23054556071529)⟩,⟨powerIntervalFromScaled (355163608790533291/500000000000000000:ℚ) (6040315448473,6044935756950), powerIntervalFromScaled (375154106632969829/500000000000000000:ℚ) (6548044112152,6552250650365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19220446898379,19280057817367), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19382242751018,19443127895859)⟩,⟨powerIntervalFromScaled (176837050108683291/500000000000000000:ℚ) (2161081530899,2166108793831), powerIntervalFromScaled (194582697849469829/500000000000000000:ℚ) (2488198531973,2493453647671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25209360655331,25320073856223), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25426752310229,25539459528057)⟩,⟨powerIntervalFromScaled (476282737956283291/500000000000000000:ℚ) (9308771938707,9309783290064), powerIntervalFromScaled (499399279459369829/500000000000000000:ℚ) (9982296598312,9982323425570)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522), powerIntervalFromScaled (83/128:ℚ) (3991723218542,4009052457765)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (22963900012946,23054556071529), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23141541939047,23233747790856)⟩,⟨powerIntervalFromScaled (143320632936979743/200000000000000000:ℚ) (6119140686374,6123700866269), powerIntervalFromScaled (151392445153578439/200000000000000000:ℚ) (6633815758685,6637946375360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19382242751018,19443127895859), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19544752252238,19606923737573)⟩,⟨powerIntervalFromScaled (71687487698419743/200000000000000000:ℚ) (2204118120914,2209179426407), powerIntervalFromScaled (78855964087918439/200000000000000000:ℚ) (2536545900070,2541828933922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25426752310229,25539459528057), powerIntervalFromScaled (32123402903/20557977600:ℚ) (25645126153921,25759845347795)⟩,⟨powerIntervalFromScaled (192577678882639743/200000000000000000:ℚ) (9457841756084,9458641384052), powerIntervalFromScaled (201914396292358439/200000000000000000:ℚ) (10141188158020,10141404134628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3991723218542,4009052457765), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23141541939047,23233747790856), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23319904139617,23413672627445)⟩,⟨powerIntervalFromScaled (361398704031749629/500000000000000000:ℚ) (6197261226450,6201760296896), powerIntervalFromScaled (381767313556368601/500000000000000000:ℚ) (6718886945623,6722940600703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19544752252238,19606923737573), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222)⟩,⟨powerIntervalFromScaled (181559219691299629/500000000000000000:ℚ) (2246675710565,2251769425267), powerIntervalFromScaled (199655966545218601/500000000000000000:ℚ) (2584406157217,2589715450373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (25645126153921,25759845347795), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25864482624386,25981231801981)⟩,⟨powerIntervalFromScaled (486577914775449629/500000000000000000:ℚ) (9606863606693,9607448022448), powerIntervalFromScaled (510145272283168601/500000000000000000:ℚ) (10300039521059,10300502066921)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (85/128:ℚ) (4198392010100,4215614574370)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23319904139617,23413672627445), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23498986903020,23594330901487)⟩,⟨powerIntervalFromScaled (72890977402456947/100000000000000000:ℚ) (6274660812005,6279097865048), powerIntervalFromScaled (154005044761141449/200000000000000000:ℚ) (6803240583105,6807216314027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19707975712747,19771445687222), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19871913442160,19936694088323)⟩,⟨powerIntervalFromScaled (36771693133756947/100000000000000000:ℚ) (2288737128785,2293861672391), powerIntervalFromScaled (80852308497861449/200000000000000000:ℚ) (2631761432449,2637095383883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25864482624386,25981231801981), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26084822158030,26203619375427)⟩,⟨powerIntervalFromScaled (98336762250146947/100000000000000000:ℚ) (9755818843281,9756184644246), powerIntervalFromScaled (206190814239941449/200000000000000000:ℚ) (10458858305244,10459571096011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4198392010100,4215614574370), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23498986903020,23594330901487), powerIntervalFromScaled (51552616151/34263296000:ℚ) (23678790516687,23775722932151)⟩,⟨powerIntervalFromScaled (183735022729507483/250000000000000000:ℚ) (6351323474061,6355697673777), powerIntervalFromScaled (7764338246281331/10000000000000000:ℚ) (6886859868321,6890756789146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19871913442160,19936694088323), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207)⟩,⟨powerIntervalFromScaled (93058186208007483/250000000000000000:ℚ) (2330285645895,2335439490454), powerIntervalFromScaled (4091284597337331/10000000000000000:ℚ) (2678594284025,2683951349827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26084822158030,26203619375427), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26306145189698,26427008551234)⟩,⟨powerIntervalFromScaled (248380904104757483/250000000000000000:ℚ) (9904689067560,9904832936948), powerIntervalFromScaled (10415623865364331/10000000000000000:ℚ) (10617625548543,10618592170563)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (87/128:ℚ) (4410579757183,4427642903456)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (23678790516687,23775722932151), powerIntervalFromScaled (103477030323/68526592000:ℚ) (23859315267124,23957849037594)⟩,⟨powerIntervalFromScaled (11576377954513599/15625000000000000:ℚ) (6427233526392,6431544107997), powerIntervalFromScaled (97845030073250771/125000000000000000:ℚ) (6969728280650,6973545581190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20036565749011,20102669283207), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20201932940762,20269371613026)⟩,⟨powerIntervalFromScaled (5885401755019849/15625000000000000:ℚ) (2371304961215,2376486630410), powerIntervalFromScaled (51739062266150771/125000000000000000:ℚ) (2724887687842,2730266380480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26306145189698,26427008551234), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26528452152685,26651399810796)⟩,⟨powerIntervalFromScaled (31363239262186573/31250000000000000:ℚ) (10053374830797,10053456124453), powerIntervalFromScaled (131514414738275771/125000000000000000:ℚ) (10776322530696,10777546481453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4410579757183,4427642903456), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (23859315267124,23957849037594), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24040561439921,24140709534962)⟩,⟨powerIntervalFromScaled (18668847520806951/25000000000000000:ℚ) (6502375560785,6506621829740), powerIntervalFromScaled (789004284858430273/1000000000000000000:ℚ) (7051829576999,7055566521932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20201932940762,20269371613026), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763)⟩,⟨powerIntervalFromScaled (9525391704901951/25000000000000000:ℚ) (2411779191439,2416987259844), powerIntervalFromScaled (418613473138530273/1000000000000000000:ℚ) (2770625026529,2776023914095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26528452152685,26651399810796), powerIntervalFromScaled (819326371/513949440:ℚ) (26751743478747,26876793633819)⟩,⟨powerIntervalFromScaled (25341689734709451/25000000000000000:ℚ) (10201792493268,10202102096561), powerIntervalFromScaled (1062612694744130273/1000000000000000000:ℚ) (10934930767817,10936415456372)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (89/128:ℚ) (4628301884959,4645151448016)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24040561439921,24140709534962), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24222529319756,24324304740401)⟩,⟨powerIntervalFromScaled (47033566271923981/62500000000000000:ℚ) (6576734442502,6580915773617), powerIntervalFromScaled (795165772749667147/1000000000000000000:ℚ) (7133147787341,7136803715325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20368015323806,20436801417763), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20534813203479,20604959036238)⟩,⟨powerIntervalFromScaled (24080153046205231/62500000000000000:ℚ) (2451692859718,2456925952036), powerIntervalFromScaled (423231202333367147/1000000000000000000:ℚ) (2815790079200,2821207784636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26751743478747,26876793633819), powerIntervalFromScaled (164514926137/102789888000:ℚ) (26976019598113,27103190498331)⟩,⟨powerIntervalFromScaled (63978454014586481/62500000000000000:ℚ) (10350068323750,10350609298883), powerIntervalFromScaled (1073054348542667147/1000000000000000000:ℚ) (11093432007202,11095180754645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4628301884959,4645151448016), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24222529319756,24324304740401), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24405219190399,24508634969061)⟩,⟨powerIntervalFromScaled (758237503711019647/1000000000000000000:ℚ) (6650295305922,6654411142447), powerIntervalFromScaled (801244521641158529/1000000000000000000:ℚ) (7213667210435,7217241533217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20534813203479,20604959036238), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120)⟩,⟨powerIntervalFromScaled (389465892083319647/1000000000000000000:ℚ) (2491030885404,2496287675689), powerIntervalFromScaled (427765505347058529/1000000000000000000:ℚ) (2860367011797,2865802212102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (26976019598113,27103190498331), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27201280939496,27330590880698)⟩,⟨powerIntervalFromScaled (1033586531546719647/1000000000000000000:ℚ) (10498184948454,10498960273708), powerIntervalFromScaled (1083440112804858529/1000000000000000000:ℚ) (11251808222341,11253824262238)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24405219190399,24508634969061), powerIntervalFromScaled (104964222407/68526592000:ℚ) (24588631334723,24693700535108)⟩,⟨powerIntervalFromScaled (763855068803974163/1000000000000000000:ℚ) (6723043550382,6727093403101), powerIntervalFromScaled (807240350946941951/1000000000000000000:ℚ) (7293372409738,7296864611256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20702326884066,20773844806120), powerIntervalFromScaled (291352211413/205579776000:ℚ) (20870556668809,20943459063932)⟩,⟨powerIntervalFromScaled (393565838170674163/1000000000000000000:ℚ) (2529778574420,2535057785275), powerIntervalFromScaled (432216203829341951/1000000000000000000:ℚ) (2904340368000,2909791793424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27201280939496,27330590880698), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27427527930108,27558995255628)⟩,⟨powerIntervalFromScaled (1043461243713674163/1000000000000000000:ℚ) (10646125215531,10647137785737), powerIntervalFromScaled (1093769822998941951/1000000000000000000:ℚ) (11410041608116,11412328086964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (24588631334723,24693700535108), powerIntervalFromScaled (26334005107/17131648000:ℚ) (24772766034707,24879501751723)⟩,⟨powerIntervalFromScaled (30775583812201741/40000000000000000:ℚ) (6794964836179,6798948282502), powerIntervalFromScaled (162630616413756289/200000000000000000:ℚ) (7372248209466,7375657844947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (20870556668809,20943459063932), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062)⟩,⟨powerIntervalFromScaled (15903285148545741/40000000000000000:ℚ) (2567921610182,2573222011950), powerIntervalFromScaled (87316624280536289/200000000000000000:ℚ) (2947695060657,2953161493876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27427527930108,27558995255628), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27654760995665,27788404096194)⟩,⟨powerIntervalFromScaled (42131170193741741/40000000000000000:ℚ) (10793872190360,10795124817377), powerIntervalFromScaled (220808663303176289/200000000000000000:ℚ) (11568114576209,11570674553897)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (24772766034707,24879501751723), powerIntervalFromScaled (105707818449/68526592000:ℚ) (24957623571442,25066038931114)⟩,⟨powerIntervalFromScaled (96855115579541109/125000000000000000:ℚ) (6866045080754,6869961763795), powerIntervalFromScaled (818982538353387633/1000000000000000000:ℚ) (7450279690824,7453606385877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21039502859915,21113802145062), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21209165758563,21284874383771)⟩,⟨powerIntervalFromScaled (50189325894641109/125000000000000000:ℚ) (2605446045074,2610766455004), powerIntervalFromScaled (440866083619087633/1000000000000000000:ℚ) (2990416363694,2995896638976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27654760995665,27788404096194), powerIntervalFromScaled (11140902259/6852659200:ℚ) (27882980560401,28018817873838)⟩,⟨powerIntervalFromScaled (132880052591516109/125000000000000000:ℚ) (10941409151024,10942904564218), powerIntervalFromScaled (1114260432625787633/1000000000000000000:ℚ) (11726009750641,11728846200906)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (24957623571442,25066038931114), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25143204225137,25253312384519)⟩,⟨powerIntervalFromScaled (78020889992900751/100000000000000000:ℚ) (6936270455016,6940120082672), powerIntervalFromScaled (51545534065708219/62500000000000000:ℚ) (7527452188392,7530695638101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21209165758563,21284874383771), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197)⟩,⟨powerIntervalFromScaled (40536311864110751/100000000000000000:ℚ) (2642338292399,2647677573804), powerIntervalFromScaled (27816557369945719/62500000000000000:ℚ) (3032489904485,3037982906837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (27882980560401,28018817873838), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28112187047082,28250237058386)⟩,⟨powerIntervalFromScaled (107274459882490751/100000000000000000:ℚ) (11088719583954,11090460430678), powerIntervalFromScaled (70276313277376969/62500000000000000:ℚ) (11883709963518,11886825774410)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25143204225137,25253312384519), powerIntervalFromScaled (106451414491/68526592000:ℚ) (25329508275125,25441322422218)⟩,⟨powerIntervalFromScaled (785493365988410677/1000000000000000000:ℚ) (7005627379835,7009409723866), powerIntervalFromScaled (166078185855506961/200000000000000000:ℚ) (7603751286669,7606911254673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21379545664911,21456676113197), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21550642878103,21629207665369)⟩,⟨powerIntervalFromScaled (409127509965810677/1000000000000000000:ℚ) (2678585118815,2683942180216), powerIntervalFromScaled (89835890718526961/200000000000000000:ℚ) (3073901656658,3079406320963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28112187047082,28250237058386), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28342380877010,28482662118059)⟩,⟨powerIntervalFromScaled (1082391648182910677/1000000000000000000:ℚ) (11235787179750,11237776025830), powerIntervalFromScaled (226904979772326961/200000000000000000:ℚ) (12041198250910,12044596225259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (25329508275125,25441322422218), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25516535999871,25630069353531)⟩,⟨powerIntervalFromScaled (790694169258537463/1000000000000000000:ℚ) (7074102522662,7077817417763), powerIntervalFromScaled (417984759985518523/500000000000000000:ℚ) (7679162816722,7682239134300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21550642878103,21629207665369), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211)⟩,⟨powerIntervalFromScaled (412807629556337463/1000000000000000000:ℚ) (2714173637186,2719547431441), powerIntervalFromScaled (226604760869518523/500000000000000000:ℚ) (3114637933277,3120153243421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28342380877010,28482662118059), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28573562470041,28716093519487)⟩,⟨powerIntervalFromScaled (1091981429447037463/1000000000000000000:ℚ) (11382595829130,11384835159347), powerIntervalFromScaled (572285968283318523/500000000000000000:ℚ) (12198457848887,12202140704770)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25516535999871,25630069353531), powerIntervalFromScaled (107195010533/68526592000:ℚ) (25704287676973,25819553486831)⟩,⟨powerIntervalFromScaled (49738197361828103/62500000000000000:ℚ) (7141682794309,7145330137177), powerIntervalFromScaled (841464147858743423/1000000000000000000:ℚ) (7753672853008,7756665418155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21722457696280,21802469371211), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21894990416580,21976461560549)⟩,⟨powerIntervalFromScaled (26025207964384353/62500000000000000:ℚ) (2749091299863,2754480823285), powerIntervalFromScaled (457154955230543423/1000000000000000000:ℚ) (3154685380425,3160210368405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28573562470041,28716093519487), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28805732244589,28950531727716)⟩,⟨powerIntervalFromScaled (68844612800390603/62500000000000000:ℚ) (11529129619055,11531621837637), powerIntervalFromScaled (1154561971947243423/1000000000000000000:ℚ) (12355472189701,12359442560913)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (25704287676973,25819553486831), powerIntervalFromScaled (53783404277/34263296000:ℚ) (25892763583173,26009775129549)⟩,⟨powerIntervalFromScaled (40042209060138327/50000000000000000:ℚ) (7208355345838,7211935094237), powerIntervalFromScaled (84687464541848551/100000000000000000:ℚ) (7827267710308,7830176486807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21894990416580,21976461560549), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22068241335153,22151184562123)⟩,⟨powerIntervalFromScaled (20995722758173327/50000000000000000:ℚ) (2783325892319,2788730183785), powerIntervalFromScaled (46101558867588551/100000000000000000:ℚ) (3194030971122,3199564716154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28805732244589,28950531727716), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29038890617642,29185977206225)⟩,⟨powerIntervalFromScaled (55549431898218327/50000000000000000:ℚ) (11675372828970,11678120260077), powerIntervalFromScaled (116449485308608551/100000000000000000:ℚ) (12512224898104,12516485334630)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (25892763583173,26009775129549), powerIntervalFromScaled (4317544263/2741063680:ℚ) (26081963994358,26200734588177)⟩,⟨powerIntervalFromScaled (201448272665712837/250000000000000000:ℚ) (7274107565595,7277619737418), powerIntervalFromScaled (426100423421786743/500000000000000000:ℚ) (7899933940776,7902758957272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22068241335153,22151184562123), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22242210747163,22326638703592)⟩,⟨powerIntervalFromScaled (105835216465212837/250000000000000000:ℚ) (2816865527173,2822283667222), powerIntervalFromScaled (232395629192536743/500000000000000000:ℚ) (3232661999589,3238203627198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29038890617642,29185977206225), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29273038004768,29422430416932)⟩,⟨powerIntervalFromScaled (280101448527437837/250000000000000000:ℚ) (11821309927199,11824314815416), powerIntervalFromScaled (587185214859536743/500000000000000000:ℚ) (12668699787790,12673252756281)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (4317544263/2741063680:ℚ) (26081963994358,26200734588177), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26271889185569,26392432168276)⟩,⟨powerIntervalFromScaled (810657738843674169/1000000000000000000:ℚ) (7338927076351,7342371748685), powerIntervalFromScaled (428721294004149719/500000000000000000:ℚ) (7971658331117,7974399680176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22242210747163,22326638703592), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539)⟩,⟨powerIntervalFromScaled (426682414124174169/1000000000000000000:ℚ) (2849698638534,2855129748449), powerIntervalFromScaled (234240901167299719/500000000000000000:ℚ) (3270566075805,3276114756909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29273038004768,29422430416932), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29508174820127,29659891820208)⟩,⟨powerIntervalFromScaled (1129765139884674169/1000000000000000000:ℚ) (11966925567455,11970190078282), powerIntervalFromScaled (592094276600749719/500000000000000000:ℚ) (12824880857966,12829728742214)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26271889185569,26392432168276), powerIntervalFromScaled (108682202617/68526592000:ℚ) (26462539431004,26584868174484)⟩,⟨powerIntervalFromScaled (815437979900377127/1000000000000000000:ℚ) (7402801732576,7406179040751), powerIntervalFromScaled (107824963304405621/125000000000000000:ℚ) (8042427899876,8045085737057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22416898946794,22502824311539), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22592306227262,22679741711485)⟩,⟨powerIntervalFromScaled (429938956022877127/1000000000000000000:ℚ) (2881813976670,2887257217560), powerIntervalFromScaled (59010882516918121/125000000000000000:ℚ) (3307731120386,3313286070367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29508174820127,29659891820208), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29744301476483,29898361874889)⟩,⟨powerIntervalFromScaled (1139066543356177127/1000000000000000000:ℚ) (12112204585477,12115730805826), powerIntervalFromScaled (149243634559468121/125000000000000000:ℚ) (12980752290046,12985897391462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (108682202617/68526592000:ℚ) (26462539431004,26584868174484), powerIntervalFromScaled (3207470607/2015488000:ℚ) (26653915004026,26778042910519)⟩,⟨powerIntervalFromScaled (820133669439603357/1000000000000000000:ℚ) (7465719617803,7469029754449), powerIntervalFromScaled (867672041262427107/1000000000000000000:ℚ) (8112229894836,8114804437740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22592306227262,22679741711485), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22768432880818,22857391227889)⟩,⟨powerIntervalFromScaled (433110349065403357/1000000000000000000:ℚ) (2913200602976,2918655174842), powerIntervalFromScaled (475606872999427107/1000000000000000000:ℚ) (3344145359718,3349705837490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29744301476483,29898361874889), powerIntervalFromScaled (1695690209/1007744000:ℚ) (29981418385210,30137841038284)⟩,⟨powerIntervalFromScaled (1148309873987503357/1000000000000000000:ℚ) (12257131995784,12260921934469), powerIntervalFromScaled (1203651854038927107/1000000000000000000:ℚ) (13136298444449,13141742982546)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (26653915004026,26778042910519), powerIntervalFromScaled (109425798659/68526592000:ℚ) (26846016177165,26971956679187)⟩,⟨powerIntervalFromScaled (206186166123054381/250000000000000000:ℚ) (7527669042123,7530912256219), powerIntervalFromScaled (872659433212297457/1000000000000000000:ℚ) (8181051790513,8183543317847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22768432880818,22857391227889), powerIntervalFromScaled (304736940169/205579776000:ℚ) (22945279198754,23035773184161)⟩,⟨powerIntervalFromScaled (109049113042854381/250000000000000000:ℚ) (2943847885234,2949313026030), powerIntervalFromScaled (479041083709697457/1000000000000000000:ℚ) (3379797321375,3385362628438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (29981418385210,30137841038284), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30219525956305,30378329766187)⟩,⟨powerIntervalFromScaled (289373750652654381/250000000000000000:ℚ) (12401692988537,12405748576776), powerIntervalFromScaled (1213296741912297457/1000000000000000000:ℚ) (13291503857511,13297249970382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (109425798659/68526592000:ℚ) (26846016177165,26971956679187), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27038843222128,27166609782386)⟩,⟨powerIntervalFromScaled (165854164697017607/200000000000000000:ℚ) (7588638539758,7591815135679), powerIntervalFromScaled (219390431140282679/250000000000000000:ℚ) (8248881285762,8251290136388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (22945279198754,23035773184161), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668)⟩,⟨powerIntervalFromScaled (87839425128797607/200000000000000000:ℚ) (2973745493131,2979220477814), powerIntervalFromScaled (120597384147332679/250000000000000000:ℚ) (3414675829776,3420245309266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30219525956305,30378329766187), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30458624598396,30619828512888)⟩,⟨powerIntervalFromScaled (233324360279817607/200000000000000000:ℚ) (12545872926511,12550196018416), powerIntervalFromScaled (305720899402832679/250000000000000000:ℚ) (13446353238505,13452402983308)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27038843222128,27166609782386), powerIntervalFromScaled (55270596361/34263296000:ℚ) (27426676010246,27558135195467)⟩,⟨powerIntervalFromScaled (102339094382234171/125000000000000000:ℚ) (7446662619941,7449993187084), powerIntervalFromScaled (901992026544564279/1000000000000000000:ℚ) (8589576459437,8591557398203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23122845471413,23214887902668), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23480139037556,23575316910670)⟩,⟨powerIntervalFromScaled (53389122498296671/125000000000000000:ℚ) (2853938147301,2859370889941), powerIntervalFromScaled (503710198064864279/1000000000000000000:ℚ) (3639436753994,3645020392063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30458624598396,30619828512888), powerIntervalFromScaled (87779504533/51394944000:ℚ) (30939796723297,31105857872392)⟩,⟨powerIntervalFromScaled (145086361585584171/125000000000000000:ℚ) (12452119043817,12456267901273), powerIntervalFromScaled (1256764294237064279/1000000000000000000:ℚ) (13998183410182,14005337053616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (27426676010246,27558135195467), powerIntervalFromScaled (27821197191/17131648000:ℚ) (27817415525710,27952621547023)⟩,⟨powerIntervalFromScaled (827023686569005501/1000000000000000000:ℚ) (7558348778159,7561558563254), powerIntervalFromScaled (911517784689394967/1000000000000000000:ℚ) (8723615103637,8725422033377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23480139037556,23575316910670), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215)⟩,⟨powerIntervalFromScaled (432369989300005501/1000000000000000000:ℚ) (2905863636004,2911315605286), powerIntervalFromScaled (510123711008594967/1000000000000000000:ℚ) (3707943417426,3713527122394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (30939796723297,31105857872392), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31424938001938,31595932721435)⟩,⟨powerIntervalFromScaled (1178335757874105501/1000000000000000000:ℚ) (12731704105818,12736375694384), powerIntervalFromScaled (1275848902130594967/1000000000000000000:ℚ) (14312139088110,14319935643176)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (27817415525710,27952621547023), powerIntervalFromScaled (56014192403/34263296000:ℚ) (28211063912973,28350071220168)⟩,⟨powerIntervalFromScaled (834992416432154443/1000000000000000000:ℚ) (7665937026699,7669028096462), powerIntervalFromScaled (184140159414994139/200000000000000000:ℚ) (8853460988297,8855096376715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23840315883216,23938680810215), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24203378297561,24304982143372)⟩,⟨powerIntervalFromScaled (437282452182754443/1000000000000000000:ℚ) (2954657171948,2960125924664), powerIntervalFromScaled (103238377879074139/200000000000000000:ℚ) (3773138345460,3778720330736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31424938001938,31595932721435), powerIntervalFromScaled (89078808407/51394944000:ℚ) (31914051655059,32090056641258)⟩,⟨powerIntervalFromScaled (1195744664054954443/1000000000000000000:ℚ) (13009492726434,13014692942456), powerIntervalFromScaled (258939867836794139/200000000000000000:ℚ) (14624424921147,14632871369243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (56014192403/34263296000:ℚ) (28211063912973,28350071220168), powerIntervalFromScaled (7048248803/4282912000:ℚ) (28607623303770,28750486584041)⟩,⟨powerIntervalFromScaled (421308940170889277/500000000000000000:ℚ) (7769347434646,7772322242445), powerIntervalFromScaled (929539865445176379/1000000000000000000:ℚ) (8979024720704,8980491481113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24203378297561,24304982143372), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179)⟩,⟨powerIntervalFromScaled (220924659400289277/500000000000000000:ℚ) (3000251710665,3005735041070), powerIntervalFromScaled (521913550658976379/1000000000000000000:ℚ) (3834944064274,3840522841140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (31914051655059,32090056641258), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32407140882410,32588233190022)⟩,⟨powerIntervalFromScaled (606458327275189277/500000000000000000:ℚ) (13285376444389,13291110598763), powerIntervalFromScaled (1313314526043276379/1000000000000000000:ℚ) (14934925579684,14944028270770)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (28607623303770,28750486584041), powerIntervalFromScaled (11351557689/6852659200:ℚ) (29007095817282,29153869993984)⟩,⟨powerIntervalFromScaled (6799192266000159/8000000000000000:ℚ) (7868503433508,7871364803750), powerIntervalFromScaled (93803381336698253/100000000000000000:ℚ) (9100220239293,9101521715159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24569328555162,24674223436179), powerIntervalFromScaled (158503137431/102789888000:ℚ) (24938168916185,25046407198859)⟩,⟨powerIntervalFromScaled (3568556467113759/8000000000000000:ℚ) (3042584682082,3048080605859), powerIntervalFromScaled (52728753385448253/100000000000000000:ℚ) (3893287389051,3898861750657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32407140882410,32588233190022), powerIntervalFromScaled (30126037427/17131648000:ℚ) (32904208863038,33090465903125)⟩,⟨powerIntervalFromScaled (9838806328912159/8000000000000000:ℚ) (13559249248775,13565522075002), powerIntervalFromScaled (133169340428108253/100000000000000000:ℚ) (15243528186613,15253292847068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (11351557689/6852659200:ℚ) (29007095817282,29153869993984), powerIntervalFromScaled (28564793233/17131648000:ℚ) (29409483560289,29560223791710)⟩,⟨powerIntervalFromScaled (42841742434805769/50000000000000000:ℚ) (7963331765069,7966082877505), powerIntervalFromScaled (946181485460230403/1000000000000000000:ℚ) (9216964760473,9218104709869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (24938168916185,25046407198859), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25309901626584,25421535926027)⟩,⟨powerIntervalFromScaled (22497107929320769/50000000000000000:ℚ) (3081597908482,3087104646516), powerIntervalFromScaled (532312698891930403/1000000000000000000:ℚ) (3948099341729,3953668346903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (32904208863038,33090465903125), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33405258755572,33596758293510)⟩,⟨powerIntervalFromScaled (62327307663585769/50000000000000000:ℚ) (13831007506688,13837823168945), powerIntervalFromScaled (1349834935640230403/1000000000000000000:ℚ) (15550122246270,15560553986784)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (29409483560289,29560223791710), powerIntervalFromScaled (57501384487/34263296000:ℚ) (29814788627324,29969550305474)⟩,⟨powerIntervalFromScaled (215856079542021963/250000000000000000:ℚ) (8053762433816,8056406807775), powerIntervalFromScaled (238495436666909343/250000000000000000:ℚ) (9329178729807,9330161309773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25309901626584,25421535926027), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25684528918292,25799612096895)⟩,⟨powerIntervalFromScaled (113366531199396963/250000000000000000:ℚ) (3117237533492,3122753495454), powerIntervalFromScaled (134246981452434343/250000000000000000:ℚ) (3999315078326,4004878035212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33405258755572,33596758293510), powerIntervalFromScaled (18335483231/10278988800:ℚ) (33910293698495,34107113851969)⟩,⟨powerIntervalFromScaled (315750459424096963/250000000000000000:ℚ) (14100549895268,14107911996500), powerIntervalFromScaled (341934525329284343/250000000000000000:ℚ) (15854599577633,15865702901120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (57501384487/34263296000:ℚ) (29814788627324,29969550305474), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30223013100822,30381851850233)⟩,⟨powerIntervalFromScaled (869666450497916383/1000000000000000000:ℚ) (8139728663726,8142270142258), powerIntervalFromScaled (240358370390482749/250000000000000000:ℚ) (9436785777274,9437615528108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25684528918292,25799612096895), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480)⟩,⟨powerIntervalFromScaled (456640479594716383/1000000000000000000:ℚ) (3149453961341,3154977729105), powerIntervalFromScaled (135328028521657749/250000000000000000:ℚ) (4046873825144,4052430274665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (33910293698495,34107113851969), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34419316810419,34621536047437)⟩,⟨powerIntervalFromScaled (1279216957615016383/1000000000000000000:ℚ) (14367777337848,14375688927869), powerIntervalFromScaled (346350475320582749/250000000000000000:ℚ) (16156854251469,16168633061005)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30223013100822,30381851850233), powerIntervalFromScaled (1172335571/685265920:ℚ) (31048228537350,31215389227050)⟩,⟨powerIntervalFromScaled (419995113653870211/500000000000000000:ℚ) (7733663018034,7736678182058), powerIntervalFromScaled (1010361443611664861/1000000000000000000:ℚ) (10152861136246,10153095103513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26062053009402,26180638175480), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26825800394097,26951549837045)⟩,⟨powerIntervalFromScaled (211947109082870211/500000000000000000:ℚ) (2822294154711,2827714479085), powerIntervalFromScaled (583977504611164861/1000000000000000000:ℚ) (4525675153408,4531120455108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34419316810419,34621536047437), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35449339917945,35662594117604)⟩,⟨powerIntervalFromScaled (629810299133720211/500000000000000000:ℚ) (14045029532594,14052278431964), powerIntervalFromScaled (1455081932667064861/1000000000000000000:ℚ) (17366853878868,17381421486170)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/685265920:ℚ) (31048228537350,31215389227050), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (424721426867387231/500000000000000000:ℚ) (7862279237374,7865147784224), powerIntervalFromScaled (1024109110740207459/1000000000000000000:ℚ) (10356822348210,10357373939735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26825800394097,26951549837045), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (213600019704737231/500000000000000000:ℚ) (2854795612457,2860228684163), powerIntervalFromScaled (591452725173007459/1000000000000000000:ℚ) (4611320076326,4616737149970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35449339917945,35662594117604), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (644776995897137231/500000000000000000:ℚ) (14538970258565,14547237850306), powerIntervalFromScaled (1490019675472607459/1000000000000000000:ℚ) (17984002091247,18000042120477)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T8Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T8Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T8Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T8Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T8Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T8Pack4Fast.wy smallRowParametersB1T8Pack4Fast.wz smallRowParametersB1T8Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6766217273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3754377273129/8000000000000:ℚ)):ℝ)*|v|^p+(((90173/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6735479273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5257807273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-43501/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7145423273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3229311273129/8000000000000:ℚ)):ℝ)*|v|^p+(((4131/40000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB1T6Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB1T7Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB1T8Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
