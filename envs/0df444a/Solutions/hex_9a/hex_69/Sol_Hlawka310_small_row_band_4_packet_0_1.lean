-- Prove2me | solution 1 for Hlawka310.small_row_band_4_packet_0_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:33:24.746929+00:00
-- url     : https://prove2.me/submissions/9b235734-44d9-46bf-8732-02d04c5b7fe4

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

def smallRowParametersB4T0Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4506235273129/8000000000000:ℚ),(4171619273129/8000000000000:ℚ),(74789/250000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (21344188101,21963502347), powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10447023005936657/20000000000000000:ℚ) (3856287077196,3861733935977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (550041336549,557511660346)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729), powerIntervalFromScaled (1066432811/3212184000:ℚ) (934191971663,944549668315)⟩,⟨powerIntervalFromScaled (84789909390693547/200000000000000000:ℚ) (2838977306983,2844277275858), powerIntervalFromScaled (684988215626756177/1000000000000000000:ℚ) (5739836239850,5744558215783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242)⟩,⟨powerIntervalFromScaled (80163568892153547/200000000000000000:ℚ) (2614618234084,2619818813436), powerIntervalFromScaled (668484881818656177/1000000000000000000:ℚ) (5538073151321,5542922941237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (550041336549,557511660346), powerIntervalFromScaled (1557/4000:ℚ) (1315199198908,1327667271247)⟩,⟨powerIntervalFromScaled (77127557332053547/200000000000000000:ℚ) (2470617733195,2475739628656), powerIntervalFromScaled (662168280221856177/1000000000000000000:ℚ) (5461459709955,5466355203928)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (934191971663,944549668315), powerIntervalFromScaled (79676453/200761500:ℚ) (1371186581363,1383917046858)⟩,⟨powerIntervalFromScaled (576846720288388077/1000000000000000000:ℚ) (4460734982182,4466072233412), powerIntervalFromScaled (706965409362496429/1000000000000000000:ℚ) (6012062347773,6016595297133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852)⟩,⟨powerIntervalFromScaled (551698340088988077/1000000000000000000:ℚ) (4178318352638,4183722999176), powerIntervalFromScaled (683968259420596429/1000000000000000000:ℚ) (5727300134185,5732030361327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1315199198908,1327667271247), powerIntervalFromScaled (3633/8000:ℚ) (1832007019493,1846525796563)⟩,⟨powerIntervalFromScaled (530585845317888077/1000000000000000000:ℚ) (3945815817526,3951254801890), powerIntervalFromScaled (668864686637996429/1000000000000000000:ℚ) (5542690589459,5547537574474)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1371186581363,1383917046858), powerIntervalFromScaled (2758036933/6424368000:ℚ) (1623509315063,1637295575075)⟩,⟨powerIntervalFromScaled (634766423114576459/1000000000000000000:ℚ) (5133073373828,5138146456198), powerIntervalFromScaled (350557704072479293/500000000000000000:ℚ) (5939208005949,5943793366587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1880920742969,1895594835757)⟩,⟨powerIntervalFromScaled (608936497046376459/1000000000000000000:ℚ) (4829528319198,4834737919979), powerIntervalFromScaled (338035944715779293/500000000000000000:ℚ) (5630543247811,5635335786542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1832007019493,1846525796563), powerIntervalFromScaled (1557/3200:ℚ) (2124946810144,2140309983644)⟩,⟨powerIntervalFromScaled (584464982257676459/1000000000000000000:ℚ) (4547441688138,4552752854693), powerIntervalFromScaled (327516682165979293/500000000000000000:ℚ) (5375330938078,5380275911632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/6424368000:ℚ) (1623509315063,1637295575075), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (645049762052559007/1000000000000000000:ℚ) (5255548983669,5260559366256), powerIntervalFromScaled (355628142474209753/500000000000000000:ℚ) (6065679269834,6070172811622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1880920742969,1895594835757), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353)⟩,⟨powerIntervalFromScaled (618763268793759007/1000000000000000000:ℚ) (4944314398767,4949475603426), powerIntervalFromScaled (342757571078909753/500000000000000000:ℚ) (5746316021644,5751033716718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2124946810144,2140309983644), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (590667409351259007/1000000000000000000:ℚ) (4618425555740,4623713542968), powerIntervalFromScaled (330556267720159753/500000000000000000:ℚ) (5448687874315,5453590833253)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2197151755125,2212693042504)⟩,⟨powerIntervalFromScaled (325285313342286957/500000000000000000:ℚ) (5321681360431,5326656124182), powerIntervalFromScaled (358325889560088939/500000000000000000:ℚ) (6133313796911,6137756628581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143)⟩,⟨powerIntervalFromScaled (312028634510336957/500000000000000000:ℚ) (5006508237883,5011641566329), powerIntervalFromScaled (345218844222888939/500000000000000000:ℚ) (5806962451885,5811639558276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (8823/16000:ℚ) (2781102769977,2797706002703)⟩,⟨powerIntervalFromScaled (296034665332336957/500000000000000000:ℚ) (4634518337423,4639800844113), powerIntervalFromScaled (331201427624688939/500000000000000000:ℚ) (5464298765925,5469192594498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2197151755125,2212693042504), powerIntervalFromScaled (845802061/1606092000:ℚ) (2518960680363,2535166020418)⟩,⟨powerIntervalFromScaled (651327794618786107/1000000000000000000:ℚ) (5330771709510,5335741481752), powerIntervalFromScaled (717300352428736511/1000000000000000000:ℚ) (6141459972275,6145896621483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451)⟩,⟨powerIntervalFromScaled (624821603415486107/1000000000000000000:ℚ) (5015508061572,5020637261081), powerIntervalFromScaled (690843065486836511/1000000000000000000:ℚ) (5811965781529,5816639497355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2781102769977,2797706002703), powerIntervalFromScaled (4671/8000:ℚ) (3144761707652,3161728280352)⟩,⟨powerIntervalFromScaled (588671568625386107/1000000000000000000:ℚ) (4595545899922,4600841536001), powerIntervalFromScaled (658905250943536511/1000000000000000000:ℚ) (5422016118401,5426934523581)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2518960680363,2535166020418), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2864398221342,2881103243965)⟩,⟨powerIntervalFromScaled (323661202613025717/500000000000000000:ℚ) (5282740230871,5287736116539), powerIntervalFromScaled (713203313387814249/1000000000000000000:ℚ) (6090058446967,6094533838076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681)⟩,⟨powerIntervalFromScaled (310530701227225717/500000000000000000:ℚ) (4971282425545,4976431684117), powerIntervalFromScaled (686737236104514249/1000000000000000000:ℚ) (5761353455247,5766061174208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3144761707652,3161728280352), powerIntervalFromScaled (9861/16000:ℚ) (3532418078052,3549556463316)⟩,⟨powerIntervalFromScaled (290238541645475717/500000000000000000:ℚ) (4501987393896,4507312543124), powerIntervalFromScaled (650623210658914249/1000000000000000000:ℚ) (5322312509433,5327286927363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2864398221342,2881103243965), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515)⟩,⟨powerIntervalFromScaled (79819746433762189/125000000000000000:ℚ) (5178124021135,5183174538035), powerIntervalFromScaled (176091208216711227/250000000000000000:ℚ) (5979640545479,5984196981346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530)⟩,⟨powerIntervalFromScaled (76597985046074689/125000000000000000:ℚ) (4874367117840,4879558289225), powerIntervalFromScaled (169532166717886227/250000000000000000:ℚ) (5655695044709,5660471620696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3532418078052,3549556463316), powerIntervalFromScaled (519/800:ℚ) (3944267375086,3961371508205)⟩,⟨powerIntervalFromScaled (70936377487637189/125000000000000000:ℚ) (4354983968524,4360349650350), powerIntervalFromScaled (159390711798961227/250000000000000000:ℚ) (5166287962490,5171344464375)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515), powerIntervalFromScaled (527096249/803046000:ℚ) (4044561376282,4061626044102)⟩,⟨powerIntervalFromScaled (36455802071280591/62500000000000000:ℚ) (4534066381048,4539381732284), powerIntervalFromScaled (711827479702700251/1000000000000000000:ℚ) (6072828098366,6077316332743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676)⟩,⟨powerIntervalFromScaled (34951957067693091/62500000000000000:ℚ) (4262295688724,4267683164936), powerIntervalFromScaled (686063913650000251/1000000000000000000:ℚ) (5753066912427,5757780136032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3944267375086,3961371508205), powerIntervalFromScaled (5709/8000:ℚ) (4841284673383,4857646641744)⟩,⟨powerIntervalFromScaled (31480673336018091/62500000000000000:ℚ) (3655849362001,3661302577368), powerIntervalFromScaled (640768471390700251/1000000000000000000:ℚ) (5204446658441,5209483721658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (4044561376282,4061626044102), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (134294759569050363/250000000000000000:ℚ) (4017967941893,4023398387393), powerIntervalFromScaled (665985805819050551/1000000000000000000:ℚ) (5507721475252,5512589560467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483)⟩,⟨powerIntervalFromScaled (128958915951850363/250000000000000000:ℚ) (3785915194641,3791366085358), powerIntervalFromScaled (641910145789350551/1000000000000000000:ℚ) (5218058355117,5223088383922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4841284673383,4857646641744), powerIntervalFromScaled (1557/2000:ℚ) (5837219523190,5851853433469)⟩,⟨powerIntervalFromScaled (112231932602200363/250000000000000000:ℚ) (3087749467648,3093128975650), powerIntervalFromScaled (586313476108950551/1000000000000000000:ℚ) (4568560192222,4573864632974)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505)⟩,⟨powerIntervalFromScaled (55197092903948207/500000000000000000:ℚ) (394207424258,396100051434), powerIntervalFromScaled (316188584618912769/500000000000000000:ℚ) (5104749063638,5109836034007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505)⟩,⟨powerIntervalFromScaled (55197092903948207/500000000000000000:ℚ) (394207424258,396100051434), powerIntervalFromScaled (305500950398112769/500000000000000000:ℚ) (4853582876885,4858782667171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5837219523190,5851853433469), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (271984023840612769/500000000000000000:ℚ) (4092696630774,4098116209831)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2305051532597/5000000000000:ℚ) (3210451190203,3215858835091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4218517078093/10000000000000:ℚ) (2818388415604,2823680391512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (519/400:ℚ) (17460222123105,17505754676283)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6228854676283/10000000000000:ℚ) (4992720604244,4997860211704)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19614598415123,19676444026682)⟩,⟨powerIntervalFromScaled (19959924688330591/62500000000000000:ℚ) (1873412864806,1878066294930), powerIntervalFromScaled (782706346115450551/1000000000000000000:ℚ) (6980374026484,6984091981101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668)⟩,⟨powerIntervalFromScaled (17528994450880591/62500000000000000:ℚ) (1548372958112,1552657210278), powerIntervalFromScaled (717005145414050551/1000000000000000000:ℚ) (6137751702140,6142191167689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17460222123105,17505754676283), powerIntervalFromScaled (5709/4000:ℚ) (21410662742624,21486966716713)⟩,⟨powerIntervalFromScaled (30006103116324341/62500000000000000:ℚ) (3407361161707,3412799543946), powerIntervalFromScaled (963758615118550551/1000000000000000000:ℚ) (9472766062345,9473526105046)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19614598415123,19676444026682), powerIntervalFromScaled (28806689/20076150:ℚ) (21656069266802,21734405275673)⟩,⟨powerIntervalFromScaled (320756285567425717/500000000000000000:ℚ) (5213316957271,5218349442365), powerIntervalFromScaled (227216295642086227/250000000000000000:ℚ) (8691739344144,8693544725404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20855085865515,20926838709377)⟩,⟨powerIntervalFromScaled (288158692259575717/500000000000000000:ℚ) (4454730162473,4460069128326), powerIntervalFromScaled (207027131484686227/250000000000000000:ℚ) (7582462530072,7585571483544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21410662742624,21486966716713), powerIntervalFromScaled (11937/8000:ℚ) (23547409839760,23641835695693)⟩,⟨powerIntervalFromScaled (410559501942475717/500000000000000000:ℚ) (7488743499492,7491952045186), powerIntervalFromScaled (274902056142586227/250000000000000000:ℚ) (11492603804027,11494975855367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (28806689/20076150:ℚ) (21656069266802,21734405275673), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201)⟩,⟨powerIntervalFromScaled (391033428807586957/500000000000000000:ℚ) (6972007493474,6975733384033), powerIntervalFromScaled (1071857268461336511/1000000000000000000:ℚ) (11070166344051,11071836087534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20855085865515,20926838709377), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310)⟩,⟨powerIntervalFromScaled (350984258743236957/500000000000000000:ℚ) (5949814772746,5954392584788), powerIntervalFromScaled (974840893772236511/1000000000000000000:ℚ) (9633022823923,9633556329513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23547409839760,23641835695693), powerIntervalFromScaled (1557/1000:ℚ) (25792748942792,25907202338768)⟩,⟨powerIntervalFromScaled (485600457455486957/500000000000000000:ℚ) (9580292032970,9580900516750), powerIntervalFromScaled (1272355761818036511/1000000000000000000:ℚ) (14231926933112,14239379537597)⟩⟩])))

private theorem firstRLChecked : firstRL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26063677745589,26180611694849)⟩,⟨powerIntervalFromScaled (923669855889676459/1000000000000000000:ℚ) (8900268571798,8901804645217), powerIntervalFromScaled (618144192969809753/500000000000000000:ℚ) (13644769483269,13651061396245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490)⟩,⟨powerIntervalFromScaled (827486098482476459/1000000000000000000:ℚ) (7574101662425,7577219570673), powerIntervalFromScaled (560898779601859753/500000000000000000:ℚ) (11833971879410,11836928358948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25792748942792,25907202338768), powerIntervalFromScaled (519/320:ℚ) (28147329181086,28283774495456)⟩,⟨powerIntervalFromScaled (1122390874901276459/1000000000000000000:ℚ) (11843143105175,11846115489779), powerIntervalFromScaled (723302333000159753/500000000000000000:ℚ) (17176362318383,17190151468656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26063677745589,26180611694849), powerIntervalFromScaled (2052018533/1284873600:ℚ) (27233701196909,27361498392461)⟩,⟨powerIntervalFromScaled (8664872765095867/7812500000000000:ℚ) (11638297194118,11640916857654), powerIntervalFromScaled (1281154445774896429/1000000000000000000:ℚ) (14376351798617,14384095477983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26008206177807,26124631158142)⟩,⟨powerIntervalFromScaled (31113833725861593/31250000000000000:ℚ) (9936130620235,9936224925202), powerIntervalFromScaled (1157467722342996429/1000000000000000000:ℚ) (12389332457584,12393270812906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28147329181086,28283774495456), powerIntervalFromScaled (26469/16000:ℚ) (29365781278248,29513977052569)⟩,⟨powerIntervalFromScaled (41170901796311593/31250000000000000:ℚ) (14977300654156,14986278407862), powerIntervalFromScaled (1496402311785696429/1000000000000000000:ℚ) (18049543282744,18065362244914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (2052018533/1284873600:ℚ) (27233701196909,27361498392461), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28431132594837,28570292997769)⟩,⟨powerIntervalFromScaled (1183228544665088077/1000000000000000000:ℚ) (12795405430088,12800085236930), powerIntervalFromScaled (272337360895432601/200000000000000000:ℚ) (15719500097698,15730051323673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26008206177807,26124631158142), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253)⟩,⟨powerIntervalFromScaled (1060679042754888077/1000000000000000000:ℚ) (10901431176132,10902827039851), powerIntervalFromScaled (245699356045112601/200000000000000000:ℚ) (13518961629401,13525009677334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29365781278248,29513977052569), powerIntervalFromScaled (6747/4000:ℚ) (30611776813946,30772235361373)⟩,⟨powerIntervalFromScaled (1396436552798988077/1000000000000000000:ℚ) (16310712513039,16322554525531), powerIntervalFromScaled (316376208167512601/200000000000000000:ℚ) (19580005410548,19599531936466)⟩⟩]))

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28431132594837,28570292997769), powerIntervalFromScaled (10676873539/6424368000:ℚ) (29656049206383,29807079815418)⟩,⟨powerIntervalFromScaled (628789345514385397/500000000000000000:ℚ) (13990415016042,13997385754475), powerIntervalFromScaled (1442500395418556177/1000000000000000000:ℚ) (17105010898694,17118637056931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068)⟩,⟨powerIntervalFromScaled (562819674795235397/500000000000000000:ℚ) (11893396626323,11896456349511), powerIntervalFromScaled (1299498480083556177/1000000000000000000:ℚ) (14678941557965,14687302046413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30611776813946,30772235361373), powerIntervalFromScaled (27507/16000:ℚ) (31885390771831,32058631263723)⟩,⟨powerIntervalFromScaled (737821556469835397/500000000000000000:ℚ) (17683869655139,17698830742074), powerIntervalFromScaled (1667655540249056177/1000000000000000000:ℚ) (21154931818698,21178459409144)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (29656049206383,29807079815418), powerIntervalFromScaled (1360657997/803046000:ℚ) (30908526986757,31071941735273)⟩,⟨powerIntervalFromScaled (166518079088408827/125000000000000000:ℚ) (15222369284404,15231860669838), powerIntervalFromScaled (380896013045913739/250000000000000000:ℚ) (18531926372705,18548893828237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055)⟩,⟨powerIntervalFromScaled (148814124218358827/125000000000000000:ℚ) (12910983352795,12915877722579), powerIntervalFromScaled (342615123340463739/250000000000000000:ℚ) (15868116024521,15878988659140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (31885390771831,32058631263723), powerIntervalFromScaled (14013/8000:ℚ) (33186696905388,33373245274284)⟩,⟨powerIntervalFromScaled (194384848656508827/125000000000000000:ℚ) (19095874841147,19114208629616), powerIntervalFromScaled (438428601521188739/250000000000000000:ℚ) (22773412422192,22801233459651)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (30908526986757,31071941735273), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32188640626607,32364960283102)⟩,⟨powerIntervalFromScaled (1406917411089414197/1000000000000000000:ℚ) (16490383120470,16502623772067), powerIntervalFromScaled (320985456512452027/200000000000000000:ℚ) (19999355129741,20019929199818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592)⟩,⟨powerIntervalFromScaled (1255289953170514197/1000000000000000000:ℚ) (13953126108216,13960022997199), powerIntervalFromScaled (288274237742252027/200000000000000000:ℚ) (17085396550705,17098977980259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33186696905388,33373245274284), powerIntervalFromScaled (5709/3200:ℚ) (34515767780775,34716156626498)⟩,⟨powerIntervalFromScaled (1634734402952514197/1000000000000000000:ℚ) (20545890585962,20567849500659), powerIntervalFromScaled (368009383380372027/200000000000000000:ℚ) (24434594020535,24466999748429)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32188640626607,32364960283102), powerIntervalFromScaled (22395699263/12848736000:ℚ) (32839083899928,33022053408162)⟩,⟨powerIntervalFromScaled (754365148581222017/500000000000000000:ℚ) (18267822359678,18284158672449), powerIntervalFromScaled (1620103977193643001/1000000000000000000:ℚ) (20277046477338,20298321440271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31167158268614,31333160451990)⟩,⟨powerIntervalFromScaled (673401228352422017/500000000000000000:ℚ) (15468394823733,15478407746188), powerIntervalFromScaled (1451214681576443001/1000000000000000000:ℚ) (17256618293698,17270591303721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (34515767780775,34716156626498), powerIntervalFromScaled (57609/32000:ℚ) (35190737358952,35398248226609)⟩,⟨powerIntervalFromScaled (870721506289622017/500000000000000000:ℚ) (22540320602945,22567512460597), powerIntervalFromScaled (1857723459038343001/1000000000000000000:ℚ) (24779271695573,24812650136115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (22395699263/12848736000:ℚ) (32839083899928,33022053408162), powerIntervalFromScaled (226040897/128487360:ℚ) (33496463596693,33686215668507)⟩,⟨powerIntervalFromScaled (309386580755553547/200000000000000000:ℚ) (18949499580582,18967476321559), powerIntervalFromScaled (1660283238914966521/1000000000000000000:ℚ) (21018053904702,21041226646889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31167158268614,31333160451990), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534)⟩,⟨powerIntervalFromScaled (275948068129273547/200000000000000000:ℚ) (16025787926275,16037003816593), powerIntervalFromScaled (1485982601417666521/1000000000000000000:ℚ) (17865702919584,17881089198727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (35190737358952,35398248226609), powerIntervalFromScaled (3633/2000:ℚ) (35872674817410,36087443316150)⟩,⟨powerIntervalFromScaled (356419649936033547/200000000000000000:ℚ) (23315462566274,23344760409038), powerIntervalFromScaled (1900406003679266521/1000000000000000000:ℚ) (25617833037991,25653607568408)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (33496463596693,33686215668507), powerIntervalFromScaled (22812480137/12848736000:ℚ) (34160788717078,34357456892131)⟩,⟨powerIntervalFromScaled (317036802214262991/200000000000000000:ℚ) (19639932956851,19659608371618), powerIntervalFromScaled (34010409785504657/20000000000000000:ℚ) (21768537382600,21793671779148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32381271711043,32559554333904)⟩,⟨powerIntervalFromScaled (282530040555442991/200000000000000000:ℚ) (16588922867874,16601383389656), powerIntervalFromScaled (30414604669050657/20000000000000000:ℚ) (18481091312616,18497936847579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (35872674817410,36087443316150), powerIntervalFromScaled (58647/32000:ℚ) (36561588910712,36783751457989)⟩,⟨powerIntervalFromScaled (364561026628602991/200000000000000000:ℚ) (24099874139812,24131342178707), powerIntervalFromScaled (38862998917220657/20000000000000000:ℚ) (26466425994336,26504666853472)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (34160788717078,34357456892131), powerIntervalFromScaled (11510435287/6424368000:ℚ) (34832068190179,35035786830314)⟩,⟨powerIntervalFromScaled (1623482653925816793/1000000000000000000:ℚ) (20339032110784,20360464300328), powerIntervalFromScaled (870407323806485851/500000000000000000:ℚ) (22528405482632,22555565274062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32381271711043,32559554333904), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782)⟩,⟨powerIntervalFromScaled (1445530953322316793/1000000000000000000:ℚ) (17157687064038,17171433510730), powerIntervalFromScaled (777728180979885851/500000000000000000:ℚ) (19102668197096,19121018596949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (36561588910712,36783751457989), powerIntervalFromScaled (29583/16000:ℚ) (37257488326453,37487182142690)⟩,⟨powerIntervalFromScaled (1863562673289216793/1000000000000000000:ℚ) (24893467761665,24927170052104), powerIntervalFromScaled (992977089425285851/500000000000000000:ℚ) (27324961624629,27365738906710)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (34832068190179,35035786830314), powerIntervalFromScaled (23229261011/12848736000:ℚ) (35510310875218,35721215158907)⟩,⟨powerIntervalFromScaled (830913946286250657/500000000000000000:ℚ) (21046709370206,21069956290631), powerIntervalFromScaled (1781164661816658931/1000000000000000000:ℚ) (23297569417817,23326818209434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889)⟩,⟨powerIntervalFromScaled (739190764516000657/500000000000000000:ℚ) (17731970735124,17747044030577), powerIntervalFromScaled (1590159801014858931/1000000000000000000:ℚ) (19730321041851,19750221538232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (37257488326453,37487182142690), powerIntervalFromScaled (11937/6400:ℚ) (37960381686357,38197744789692)⟩,⟨powerIntervalFromScaled (952184953099950657/500000000000000000:ℚ) (25696158252426,25732158694134), powerIntervalFromScaled (2028817624895158931/1000000000000000000:ℚ) (28193353334641,28236736988809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (35510310875218,35721215158907), powerIntervalFromScaled (2929706431/1606092000:ℚ) (36195525562713,36413751479596)⟩,⟨powerIntervalFromScaled (850109405757325307/500000000000000000:ℚ) (21762879618287,21787999080605), powerIntervalFromScaled (1821569507099241759/1000000000000000000:ℚ) (24075942899865,24107344161216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013)⟩,⟨powerIntervalFromScaled (755600446041125307/500000000000000000:ℚ) (18311666758047,18328107457147), powerIntervalFromScaled (1624839393240941759/1000000000000000000:ℚ) (20363939919202,20385435366601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (37960381686357,38197744789692), powerIntervalFromScaled (15051/8000:ℚ) (38670277547351,38915448748461)⟩,⟨powerIntervalFromScaled (972612946314275307/500000000000000000:ℚ) (26507862693999,26546225030986), powerIntervalFromScaled (2071739233985741759/1000000000000000000:ℚ) (29071516759300,29117576589213)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (36195525562713,36413751479596), powerIntervalFromScaled (4729208377/2569747200:ℚ) (36887720975619,37113405321123)⟩,⟨powerIntervalFromScaled (1738654518513866057/1000000000000000000:ℚ) (22487460154974,22514509824963), powerIntervalFromScaled (1862028184845836307/1000000000000000000:ℚ) (24863442007228,24897059071633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991)⟩,⟨powerIntervalFromScaled (1543988029038566057/1000000000000000000:ℚ) (18896670529339,18914518818714), powerIntervalFromScaled (1659494008632636307/1000000000000000000:ℚ) (21003417374441,21026552250561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (38670277547351,38915448748461), powerIntervalFromScaled (60723/32000:ℚ) (39387184402604,39640303299609)⟩,⟨powerIntervalFromScaled (1986129716977666057/1000000000000000000:ℚ) (27328500317066,27369288137651), powerIntervalFromScaled (2114717982694436307/1000000000000000000:ℚ) (29959369654237,30008175317729)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (36887720975619,37113405321123), powerIntervalFromScaled (47500474207/25697472000:ℚ) (37236439161825,37465904270284)⟩,⟨powerIntervalFromScaled (1792585978804177441/1000000000000000000:ℚ) (23516769763581,23546620861146), powerIntervalFromScaled (116694470906801023/62500000000000000:ℚ) (24962953349400,24996853076396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35203599077196,35411246254137)⟩,⟨powerIntervalFromScaled (1592193785048877441/1000000000000000000:ℚ) (19767307449714,19787300226214), powerIntervalFromScaled (103852858305882273/62500000000000000:ℚ) (21043329411196,21066567579156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (39387184402604,39640303299609), powerIntervalFromScaled (24393/12800:ℚ) (39748269590012,40005414928960)⟩,⟨powerIntervalFromScaled (2042532321502677441/1000000000000000000:ℚ) (28473021745059,28517253322528), powerIntervalFromScaled (132566412523526023/62500000000000000:ℚ) (30091152995679,30140369586762)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (47500474207/25697472000:ℚ) (37236439161825,37465904270284), powerIntervalFromScaled (11927216161/6424368000:ℚ) (37586905770442,37820186140487)⟩,⟨powerIntervalFromScaled (453001490563732193/250000000000000000:ℚ) (23890974530717,23921860854181), powerIntervalFromScaled (94360420905830927/50000000000000000:ℚ) (25357601612316,25392628128630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35203599077196,35411246254137), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687)⟩,⟨powerIntervalFromScaled (402180488448007193/250000000000000000:ℚ) (20068673048537,20089421543053), powerIntervalFromScaled (83939562001830927/50000000000000000:ℚ) (21362216868032,21386284338311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (39748269590012,40005414928960), powerIntervalFromScaled (30621/16000:ℚ) (40111110682551,40372317655990)⟩,⟨powerIntervalFromScaled (515797251268407193/250000000000000000:ℚ) (28895900347636,28941421795745), powerIntervalFromScaled (107121078483345927/50000000000000000:ℚ) (30536144556470,30586755047324)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (37586905770442,37820186140487), powerIntervalFromScaled (47917255081/25697472000:ℚ) (37939121873330,38176252102839)⟩,⟨powerIntervalFromScaled (915718410186356687/500000000000000000:ℚ) (24267260444948,24299196543689), powerIntervalFromScaled (953659022780092407/500000000000000000:ℚ) (25754461571019,25790630406069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35847865504483,36062368885781)⟩,⟨powerIntervalFromScaled (812620834551356687/500000000000000000:ℚ) (20371326993011,20392841209926), powerIntervalFromScaled (847964861927192407/500000000000000000:ℚ) (21682491181548,21707398687247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (40111110682551,40372317655990), powerIntervalFromScaled (123003/64000:ℚ) (40475708724387,40741012621895)⟩,⟨powerIntervalFromScaled (1041928655791806687/500000000000000000:ℚ) (29320992414944,29367819766458), powerIntervalFromScaled (1081897048732892407/500000000000000000:ℚ) (30983488804645,31035510291647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (47917255081/25697472000:ℚ) (37939121873330,38176252102839), powerIntervalFromScaled (24062822759/12848736000:ℚ) (38293088538329,38534103324105)⟩,⟨powerIntervalFromScaled (1850878448631912799/1000000000000000000:ℚ) (24645617950625,24678618355673), powerIntervalFromScaled (963720151094678441/500000000000000000:ℚ) (26153523573282,26190850239487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35847865504483,36062368885781), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929)⟩,⟨powerIntervalFromScaled (1641752811747212799/1000000000000000000:ℚ) (20675257016003,20697546913596), powerIntervalFromScaled (856530526835878441/500000000000000000:ℚ) (22004139811914,22029898039582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (40475708724387,40741012621895), powerIntervalFromScaled (61761/32000:ℚ) (40842064755885,41111500963767)⟩,⟨powerIntervalFromScaled (2104537133737612799/1000000000000000000:ℚ) (29748288541937,29796437810018), powerIntervalFromScaled (1092590033077778441/500000000000000000:ℚ) (31433176225806,31486625787173)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (38293088538329,38534103324105), powerIntervalFromScaled (9666807191/5139494400:ℚ) (38648806829291,38893740966745)⟩,⟨powerIntervalFromScaled (74813229750748097/40000000000000000:ℚ) (25026037615570,25060116839611), powerIntervalFromScaled (486893768684200489/250000000000000000:ℚ) (26554778089118,26593278081884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36498359878872,36719841222037)⟩,⟨powerIntervalFromScaled (66330210552768097/40000000000000000:ℚ) (20980450980560,21003526471063), powerIntervalFromScaled (432546275066500489/250000000000000000:ℚ) (22327150348393,22353769938066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (40842064755885,41111500963767), powerIntervalFromScaled (124041/64000:ℚ) (41210179813644,41483783814625)⟩,⟨powerIntervalFromScaled (85009134620972097/40000000000000000:ℚ) (30177779435339,30227266613556), powerIntervalFromScaled (551644839881200489/250000000000000000:ℚ) (31885197416528,31940092112310)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (9666807191/5139494400:ℚ) (38648806829291,38893740966745), powerIntervalFromScaled (6067803299/3212184000:ℚ) (39006277806116,39255166188950)⟩,⟨powerIntervalFromScaled (236224200469535593/125000000000000000:ℚ) (25408510128032,25443682665412), powerIntervalFromScaled (1967722251291277907/1000000000000000000:ℚ) (26958215707806,26997904505510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36498359878872,36719841222037), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436)⟩,⟨powerIntervalFromScaled (209343613589298093/125000000000000000:ℚ) (21286896876889,21310767826547), powerIntervalFromScaled (1747301735839877907/1000000000000000000:ℚ) (22651510506395,22679002051628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (41210179813644,41483783814625), powerIntervalFromScaled (1557/800:ℚ) (41580054930523,41857862303453)⟩,⟨powerIntervalFromScaled (268241362773948093/125000000000000000:ℚ) (30609455911104,30660296973445), powerIntervalFromScaled (2227991862741577907/1000000000000000000:ℚ) (32339543081882,32395899953949)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (39006277806116,39255166188950), powerIntervalFromScaled (48750816829/25697472000:ℚ) (39365502524781,39618380144672)⟩,⟨powerIntervalFromScaled (954633463890712401/500000000000000000:ℚ) (25793026293757,25829306620489), powerIntervalFromScaled (993940860635261971/500000000000000000:ℚ) (27363827135003,27404720198982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37155089531789,37383671271910)⟩,⟨powerIntervalFromScaled (845616815553112401/500000000000000000:ℚ) (21594582819445,21619259048572), powerIntervalFromScaled (882205416997161971/500000000000000000:ℚ) (22977208124609,23005582172523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (41580054930523,41857862303453), powerIntervalFromScaled (125079/64000:ℚ) (41951691135673,42233737555222)⟩,⟨powerIntervalFromScaled (1083322320111062401/500000000000000000:ℚ) (31043308891950,31095519792833), powerIntervalFromScaled (1124708731162761971/500000000000000000:ℚ) (32796204032978,32854040105016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (39365502524781,39618380144672), powerIntervalFromScaled (24479603633/12848736000:ℚ) (39726482037370,39983383983660)⟩,⟨powerIntervalFromScaled (192875061622017287/100000000000000000:ℚ) (26179577033138,26216979606908), powerIntervalFromScaled (100402668769799587/50000000000000000:ℚ) (27771603189973,27813715964513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37155089531789,37383671271910), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719)⟩,⟨powerIntervalFromScaled (170770931692097287/100000000000000000:ℚ) (21903497044094,21928988327138), powerIntervalFromScaled (89075613485094587/50000000000000000:ℚ) (23304231162243,23333498213558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (41951691135673,42233737555222), powerIntervalFromScaled (62799/32000:ℚ) (42325089454560,42611410690929)⟩,⟨powerIntervalFromScaled (218736947730937287/100000000000000000:ℚ) (31479329404964,31532926079251), powerIntervalFromScaled (113542802306144587/50000000000000000:ℚ) (33255171184648,33314503462149)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (39726482037370,39983383983660), powerIntervalFromScaled (49167597703/25697472000:ℚ) (40089217392108,40350178851496)⟩,⟨powerIntervalFromScaled (487061142653901047/250000000000000000:ℚ) (26568153378477,26606692638655), powerIntervalFromScaled (1014118552834126601/500000000000000000:ℚ) (28181534802915,28224882715238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634)⟩,⟨powerIntervalFromScaled (431043963328851047/250000000000000000:ℚ) (22213627905412,22239943971010), powerIntervalFromScaled (899302959641026601/500000000000000000:ℚ) (23632567696370,23662738205453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (42325089454560,42611410690929), powerIntervalFromScaled (126117/64000:ℚ) (42700250909000,42990882827623)⟩,⟨powerIntervalFromScaled (552026328083651047/250000000000000000:ℚ) (31917508579294,31972506942306), powerIntervalFromScaled (1146153751640476601/500000000000000000:ℚ) (33716435553159,33777281023418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (40089217392108,40350178851496), powerIntervalFromScaled (2468799407/1284873600:ℚ) (40453709633390,40718765889621)⟩,⟨powerIntervalFromScaled (122984293353462179/62500000000000000:ℚ) (26958746471343,26998436838989), powerIntervalFromScaled (2048432805341182663/1000000000000000000:ℚ) (28593613012337,28638211472596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956)⟩,⟨powerIntervalFromScaled (108789570540818429/62500000000000000:ℚ) (22524963874031,22552114405076), powerIntervalFromScaled (1815691660374682663/1000000000000000000:ℚ) (23962205919318,23993290294227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (42700250909000,42990882827623), powerIntervalFromScaled (31659/16000:ℚ) (43077176517185,43372155078438)⟩,⟨powerIntervalFromScaled (139303252834037179/62500000000000000:ℚ) (32357837643914,32414253591442), powerIntervalFromScaled (2313771724222882663/1000000000000000000:ℚ) (34179988254009,34242363886118)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (40453709633390,40718765889621), powerIntervalFromScaled (49584378577/25697472000:ℚ) (40819959801810,41089146235373)⟩,⟨powerIntervalFromScaled (1987262889150476539/1000000000000000000:ℚ) (27351347560013,27392203437885), powerIntervalFromScaled (2068640368899707253/1000000000000000000:ℚ) (29007828962581,29053693363848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546)⟩,⟨powerIntervalFromScaled (1757081032483076539/1000000000000000000:ℚ) (22837493534109,22865488167815), powerIntervalFromScaled (1832769371917007253/1000000000000000000:ℚ) (24293134136204,24325142738726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (43077176517185,43372155078438), powerIntervalFromScaled (25431/12800:ℚ) (43455867293706,43755228552618)⟩,⟨powerIntervalFromScaled (2249609577529976539/1000000000000000000:ℚ) (32800307925461,32858157333785), powerIntervalFromScaled (2335248600624207253/1000000000000000000:ℚ) (34645820499794,34709743244642)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (40819959801810,41089146235373), powerIntervalFromScaled (24896384507/12848736000:ℚ) (41187968934192,41461321022017)⟩,⟨powerIntervalFromScaled (1003393531006732757/500000000000000000:ℚ) (27745947996988,27787983769559), powerIntervalFromScaled (2088859692035742337/1000000000000000000:ℚ) (29424173901374,29471319619637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852)⟩,⟨powerIntervalFromScaled (886759727758582757/500000000000000000:ℚ) (23151205580854,23180053908814), powerIntervalFromScaled (1849838934119242337/1000000000000000000:ℚ) (24625340762498,24658283908204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (43455867293706,43755228552618), powerIntervalFromScaled (63837/32000:ℚ) (43836324249588,44140104355551)⟩,⟨powerIntervalFromScaled (1135188905601532757/500000000000000000:ℚ) (33244910846115,33304209572016), powerIntervalFromScaled (2356738025389142337/1000000000000000000:ℚ) (35113923598141,35179410388405)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (41187968934192,41461321022017), powerIntervalFromScaled (50001159451/25697472000:ℚ) (41557738063620,41835291378776)⟩,⟨powerIntervalFromScaled (2026321118238419567/1000000000000000000:ℚ) (28142539236609,28185769270073), powerIntervalFromScaled (2109090671626256797/1000000000000000000:ℚ) (29842639177500,29891081571654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931)⟩,⟨powerIntervalFromScaled (1789948289609819567/1000000000000000000:ℚ) (23466088818150,23495800386407), powerIntervalFromScaled (1866900228441756797/1000000000000000000:ℚ) (24958814321697,24992702279980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (43836324249588,44140104355551), powerIntervalFromScaled (128193/64000:ℚ) (44218548392312,44526783588798)⟩,⟨powerIntervalFromScaled (2291156649778019567/1000000000000000000:ℚ) (33691637921578,33752401802359), powerIntervalFromScaled (2378239892628456797/1000000000000000000:ℚ) (35584288949709,35651356699858)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (41557738063620,41835291378776), powerIntervalFromScaled (784524217/401523000:ℚ) (41929268219466,42211058430866)⟩,⟨powerIntervalFromScaled (1022932482440698461/500000000000000000:ℚ) (28541112832749,28585551475037), powerIntervalFromScaled (2129333205711400007/1000000000000000000:ℚ) (30263216238524,30312970650369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479)⟩,⟨powerIntervalFromScaled (903183713868848461/500000000000000000:ℚ) (23782132156260,23812716465368), powerIntervalFromScaled (1883953137572700007/1000000000000000000:ℚ) (25293543443062,25328386437190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (44218548392312,44526783588798), powerIntervalFromScaled (16089/8000:ℚ) (44602540725842,44915267350119)⟩,⟨powerIntervalFromScaled (1155972998875298461/500000000000000000:ℚ) (34140480759104,34202725612602), powerIntervalFromScaled (2399754097636700007/1000000000000000000:ℚ) (36056908046237,36125573652528)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (41929268219466,42211058430866), powerIntervalFromScaled (2016717613/1027898880:ℚ) (42302560427418,42588623299519)⟩,⟨powerIntervalFromScaled (1032709255019956533/500000000000000000:ℚ) (28941660436560,28987322017349), powerIntervalFromScaled (26869839918404137/12500000000000000:ℚ) (30685896628580,30736978382816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852)⟩,⟨powerIntervalFromScaled (911388381989256533/500000000000000000:ℚ) (24099324609568,24130791114662), powerIntervalFromScaled (23762469317570387/12500000000000000:ℚ) (25629516859414,25665325066578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (44602540725842,44915267350119), powerIntervalFromScaled (129231/64000:ℚ) (44988302250655,45305556733503)⟩,⟨powerIntervalFromScaled (1166372880338756533/500000000000000000:ℚ) (34591431055560,34655172680166), powerIntervalFromScaled (30266006710884137/12500000000000000:ℚ) (36531772468655,36602052809132)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (42302560427418,42588623299519), powerIntervalFromScaled (25313165381/12848736000:ℚ) (42677615709512,42967987102023)⟩,⟨powerIntervalFromScaled (2084981662834991253/1000000000000000000:ℚ) (29344173794318,29391072625048), powerIntervalFromScaled (2169852535211424009/1000000000000000000:ℚ) (31110671986266,31163096390490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093)⟩,⟨powerIntervalFromScaled (1839176193493091253/1000000000000000000:ℚ) (24417655294447,24450013405306), powerIntervalFromScaled (1918033337018424009/1000000000000000000:ℚ) (25966723405024,26003506956384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (44988302250655,45305556733503), powerIntervalFromScaled (519/256:ℚ) (45375833963761,45697652829195)⟩,⟨powerIntervalFromScaled (2353555845158691253/1000000000000000000:ℚ) (35044480595600,35109734770277), powerIntervalFromScaled (2442819107928624009/1000000000000000000:ℚ) (37008873885252,37080785819751)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (42677615709512,42967987102023), powerIntervalFromScaled (50834721199/25697472000:ℚ) (43054435084155,43349150951745)⟩,⟨powerIntervalFromScaled (2104554333392372549/1000000000000000000:ℚ) (29748644745321,29796795119209), powerIntervalFromScaled (1095064566165725611/500000000000000000:ℚ) (31537534042569,31591316387271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956)⟩,⟨powerIntervalFromScaled (1855565612505172549/1000000000000000000:ℚ) (24737113427144,24770372508261), powerIntervalFromScaled (967530199326275611/500000000000000000:ℚ) (26305152013547,26342920994288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (45375833963761,45697652829195), powerIntervalFromScaled (130269/64000:ℚ) (45765136858736,46091556723725)⟩,⟨powerIntervalFromScaled (2374376158817272549/1000000000000000000:ℚ) (35499621249833,35566403734134), powerIntervalFromScaled (1232184854764725611/500000000000000000:ℚ) (37488204049909,37561764420053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (43054435084155,43349150951745), powerIntervalFromScaled (12760777909/6424368000:ℚ) (43433019566156,43732115958164)⟩,⟨powerIntervalFromScaled (66379263525752073/31250000000000000:ℚ) (30155065219851,30204481411902), powerIntervalFromScaled (88416675492639611/40000000000000000:ℚ) (31966474618872,32021630177438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933)⟩,⟨powerIntervalFromScaled (58498278696358323/31250000000000000:ℚ) (25057688321759,25091857692409), powerIntervalFromScaled (78083144707715611/40000000000000000:ℚ) (26644791716040,26683556165419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (45765136858736,46091556723725), powerIntervalFromScaled (32697/16000:ℚ) (46156211925741,46487269499937)⟩,⟨powerIntervalFromScaled (37425103285658849/15625000000000000:ℚ) (35956844973092,36025171507178), powerIntervalFromScaled (99437289659731611/40000000000000000:ℚ) (37969754800368,38044980429575)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (43433019566156,43732115958164), powerIntervalFromScaled (51251502073/25697472000:ℚ) (43813370166753,44116883226898)⟩,⟨powerIntervalFromScaled (214372787321137743/100000000000000000:ℚ) (30563427237212,30614123504239), powerIntervalFromScaled (223071570370979619/100000000000000000:ℚ) (32397485625012,32454029653719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273)⟩,⟨powerIntervalFromScaled (188831400912337743/100000000000000000:ℚ) (25379369388273,25414458322582), powerIntervalFromScaled (196908788264729619/100000000000000000:ℚ) (26985631639008,27025401550407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (46156211925741,46487269499937), powerIntervalFromScaled (131307/64000:ℚ) (46549060151552,46884792237011)⟩,⟨powerIntervalFromScaled (241604710916987743/100000000000000000:ℚ) (36416143802726,36486030107386), powerIntervalFromScaled (250750660472109619/100000000000000000:ℚ) (38453518056547,38530425750029)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (43813370166753,44116883226898), powerIntervalFromScaled (5145989251/2569747200:ℚ) (44195487893640,44503453859739)⟩,⟨powerIntervalFromScaled (2163328567587533199/1000000000000000000:ℚ) (30973722903818,31025713484455), powerIntervalFromScaled (1125512743050493997/500000000000000000:ℚ) (32830559057425,32888506795444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009)⟩,⟨powerIntervalFromScaled (1904672784329533199/1000000000000000000:ℚ) (25702146130649,25738163857660), powerIntervalFromScaled (993044041563993997/500000000000000000:ℚ) (27327661002545,27368446323524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (46549060151552,46884792237011), powerIntervalFromScaled (65913/32000:ℚ) (46943682519583,47284126010495)⟩,⟨powerIntervalFromScaled (2436897566067433199/1000000000000000000:ℚ) (36877509856953,36948971633624), powerIntervalFromScaled (1264546350588293997/500000000000000000:ℚ) (38939485818931,39018092363696)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (44195487893640,44503453859739), powerIntervalFromScaled (51668282947/25697472000:ℚ) (44579373750992,44891828954673)⟩,⟨powerIntervalFromScaled (436587685984197459/200000000000000000:ℚ) (31385944411346,31439243526064), powerIntervalFromScaled (2271346140101397071/1000000000000000000:ℚ) (33265686997295,33325053666691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980)⟩,⟨powerIntervalFromScaled (384204228839637459/200000000000000000:ℚ) (26026008144967,26062963848713), powerIntervalFromScaled (2003079109832097071/1000000000000000000:ℚ) (27670869118503,27712679750852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (46943682519583,47284126010495), powerIntervalFromScaled (26469/12800:ℚ) (47340080009910,47685271892328)⟩,⟨powerIntervalFromScaled (491551578503057459/200000000000000000:ℚ) (37340935333258,37413988264044), powerIntervalFromScaled (2550690433866897071/1000000000000000000:ℚ) (39427650166969,39507972331829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (44579373750992,44891828954673), powerIntervalFromScaled (6484584173/3212184000:ℚ) (44965028739494,45282009605916)⟩,⟨powerIntervalFromScaled (1101278687549487231/500000000000000000:ℚ) (31800084034935,31854705886062), powerIntervalFromScaled (1145838786164934371/500000000000000000:ℚ) (33702861608820,33763662414553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (968679495000537231/500000000000000000:ℚ) (26350945117647,26388847937220), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (47340080009910,47685271892328), powerIntervalFromScaled (519/250:ℚ) (47738253599297,48088230950871)⟩,⟨powerIntervalFromScaled (1239314000495387231/500000000000000000:ℚ) (37806412506832,37881072254524), powerIntervalFromScaled (1286149853412684371/500000000000000000:ℚ) (39918003257562,40000057793133)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T0Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T0Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (21344188101,21963502347), powerIntervalFromScaled (51813019/171316480:ℚ) (764496452899,773693729655)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10360407625040657/20000000000000000:ℚ) (3809465681580,3814915436913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (550041336549,557511660346)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (764496452899,773693729655), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1588949525601,1602602694676)⟩,⟨powerIntervalFromScaled (71628848863473547/200000000000000000:ℚ) (2216531219946,2221483445460), powerIntervalFromScaled (640722768586856177/1000000000000000000:ℚ) (5203901999159,5208939342756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242)⟩,⟨powerIntervalFromScaled (80163568892153547/200000000000000000:ℚ) (2614618234084,2619818813436), powerIntervalFromScaled (668484881818656177/1000000000000000000:ℚ) (5538073151321,5542922941237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (550041336549,557511660346), powerIntervalFromScaled (1557/4000:ℚ) (1315199198908,1327667271247)⟩,⟨powerIntervalFromScaled (77127557332053547/200000000000000000:ℚ) (2470617733195,2475739628656), powerIntervalFromScaled (662168280221856177/1000000000000000000:ℚ) (5461459709955,5466355203928)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1588949525601,1602602694676), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2122766903550,2138124523711)⟩,⟨powerIntervalFromScaled (501425972603088077/1000000000000000000:ℚ) (3631755117266,3637208017923), powerIntervalFromScaled (641489653968696429/1000000000000000000:ℚ) (5213043693460,5218076319924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852)⟩,⟨powerIntervalFromScaled (551698340088988077/1000000000000000000:ℚ) (4178318352638,4183722999176), powerIntervalFromScaled (683968259420596429/1000000000000000000:ℚ) (5727300134185,5732030361327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1315199198908,1327667271247), powerIntervalFromScaled (3633/8000:ℚ) (1832007019493,1846525796563)⟩,⟨powerIntervalFromScaled (530585845317888077/1000000000000000000:ℚ) (3945815817526,3951254801890), powerIntervalFromScaled (668864686637996429/1000000000000000000:ℚ) (5542690589459,5547537574474)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2122766903550,2138124523711), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2420839541513,2436863925281)⟩,⟨powerIntervalFromScaled (554809588093976459/1000000000000000000:ℚ) (4212937920392,4218335788471), powerIntervalFromScaled (312978687963129293/500000000000000000:ℚ) (5028890969001,5034013984503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1880920742969,1895594835757)⟩,⟨powerIntervalFromScaled (608936497046376459/1000000000000000000:ℚ) (4829528319198,4834737919979), powerIntervalFromScaled (338035944715779293/500000000000000000:ℚ) (5630543247811,5635335786542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1832007019493,1846525796563), powerIntervalFromScaled (1557/3200:ℚ) (2124946810144,2140309983644)⟩,⟨powerIntervalFromScaled (584464982257676459/1000000000000000000:ℚ) (4547441688138,4552752854693), powerIntervalFromScaled (327516682165979293/500000000000000000:ℚ) (5375330938078,5380275911632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2420839541513,2436863925281), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2739947747733,2756496420504)⟩,⟨powerIntervalFromScaled (560747747578659007/1000000000000000000:ℚ) (4279265091437,4284648798850), powerIntervalFromScaled (315761631151709753/500000000000000000:ℚ) (5094638216152,5099730087792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1880920742969,1895594835757), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353)⟩,⟨powerIntervalFromScaled (618763268793759007/1000000000000000000:ℚ) (4944314398767,4949475603426), powerIntervalFromScaled (342757571078909753/500000000000000000:ℚ) (5746316021644,5751033716718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2124946810144,2140309983644), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (590667409351259007/1000000000000000000:ℚ) (4618425555740,4623713542968), powerIntervalFromScaled (330556267720159753/500000000000000000:ℚ) (5448687874315,5453590833253)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2739947747733,2756496420504), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3080274120227,3097191232017)⟩,⟨powerIntervalFromScaled (281060403866636957/500000000000000000:ℚ) (4294648599264,4300028803964), powerIntervalFromScaled (316265855320388939/500000000000000000:ℚ) (5106579622663,5111665702490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143)⟩,⟨powerIntervalFromScaled (312028634510336957/500000000000000000:ℚ) (5006508237883,5011641566329), powerIntervalFromScaled (345218844222888939/500000000000000000:ℚ) (5806962451885,5811639558276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (8823/16000:ℚ) (2781102769977,2797706002703)⟩,⟨powerIntervalFromScaled (296034665332336957/500000000000000000:ℚ) (4634518337423,4639800844113), powerIntervalFromScaled (331201427624688939/500000000000000000:ℚ) (5464298765925,5469192594498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3080274120227,3097191232017), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3441992759825,3459109617202)⟩,⟨powerIntervalFromScaled (558933434940386107/1000000000000000000:ℚ) (4258964858103,4264353062338), powerIntervalFromScaled (628988115918536511/1000000000000000000:ℚ) (5064657976981,5069764206778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451)⟩,⟨powerIntervalFromScaled (624821603415486107/1000000000000000000:ℚ) (5015508061572,5020637261081), powerIntervalFromScaled (690843065486836511/1000000000000000000:ℚ) (5811965781529,5816639497355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2781102769977,2797706002703), powerIntervalFromScaled (4671/8000:ℚ) (3144761707652,3161728280352)⟩,⟨powerIntervalFromScaled (588671568625386107/1000000000000000000:ℚ) (4595545899922,4600841536001), powerIntervalFromScaled (658905250943536511/1000000000000000000:ℚ) (5422016118401,5426934523581)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3441992759825,3459109617202), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3825270086688,3842405637528)⟩,⟨powerIntervalFromScaled (275596082934875717/500000000000000000:ℚ) (4172694646451,4178100354086), powerIntervalFromScaled (620900105441614249/1000000000000000000:ℚ) (4969388121263,4974538226045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681)⟩,⟨powerIntervalFromScaled (310530701227225717/500000000000000000:ℚ) (4971282425545,4976431684117), powerIntervalFromScaled (686737236104514249/1000000000000000000:ℚ) (5761353455247,5766061174208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3144761707652,3161728280352), powerIntervalFromScaled (9861/16000:ℚ) (3532418078052,3549556463316)⟩,⟨powerIntervalFromScaled (290238541645475717/500000000000000000:ℚ) (4501987393896,4507312543124), powerIntervalFromScaled (650623210658914249/1000000000000000000:ℚ) (5322312509433,5327286927363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3825270086688,3842405637528), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4230265541851,4247226819204)⟩,⟨powerIntervalFromScaled (67363186100149689/125000000000000000:ℚ) (4036929902171,4042357783767), powerIntervalFromScaled (152069411583061227/250000000000000000:ℚ) (4821863078708,4827075768478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530)⟩,⟨powerIntervalFromScaled (76597985046074689/125000000000000000:ℚ) (4874367117840,4879558289225), powerIntervalFromScaled (169532166717886227/250000000000000000:ℚ) (5655695044709,5660471620696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3532418078052,3549556463316), powerIntervalFromScaled (519/800:ℚ) (3944267375086,3961371508205)⟩,⟨powerIntervalFromScaled (70936377487637189/125000000000000000:ℚ) (4354983968524,4360349650350), powerIntervalFromScaled (159390711798961227/250000000000000000:ℚ) (5166287962490,5171344464375)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4230265541851,4247226819204), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5106017272249,5122005452016)⟩,⟨powerIntervalFromScaled (29828430771818091/62500000000000000:ℚ) (3377798577136,3383233444750), powerIntervalFromScaled (612168654714200251/1000000000000000000:ℚ) (4867188194604,4872382357840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676)⟩,⟨powerIntervalFromScaled (34951957067693091/62500000000000000:ℚ) (4262295688724,4267683164936), powerIntervalFromScaled (686063913650000251/1000000000000000000:ℚ) (5753066912427,5757780136032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3944267375086,3961371508205), powerIntervalFromScaled (5709/8000:ℚ) (4841284673383,4857646641744)⟩,⟨powerIntervalFromScaled (31480673336018091/62500000000000000:ℚ) (3655849362001,3661302577368), powerIntervalFromScaled (640768471390700251/1000000000000000000:ℚ) (5204446658441,5209483721658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5106017272249,5122005452016), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6070405133568,6084515003640)⟩,⟨powerIntervalFromScaled (106415393347925363/250000000000000000:ℚ) (2855815030266,2861121371302), powerIntervalFromScaled (559840216222350551/1000000000000000000:ℚ) (4269106935726,4274492911200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483)⟩,⟨powerIntervalFromScaled (128958915951850363/250000000000000000:ℚ) (3785915194641,3791366085358), powerIntervalFromScaled (641910145789350551/1000000000000000000:ℚ) (5218058355117,5223088383922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4841284673383,4857646641744), powerIntervalFromScaled (1557/2000:ℚ) (5837219523190,5851853433469)⟩,⟨powerIntervalFromScaled (112231932602200363/250000000000000000:ℚ) (3087749467648,3093128975650), powerIntervalFromScaled (586313476108950551/1000000000000000000:ℚ) (4568560192222,4573864632974)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6070405133568,6084515003640), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (260324743321712769/500000000000000000:ℚ) (3837868099566,3843316198854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505)⟩,⟨powerIntervalFromScaled (55197092903948207/500000000000000000:ℚ) (394207424258,396100051434), powerIntervalFromScaled (305500950398112769/500000000000000000:ℚ) (4853582876885,4858782667171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5837219523190,5851853433469), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (271984023840612769/500000000000000000:ℚ) (4092696630774,4098116209831)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17050619603594,17093187771120)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72703597139/125000000000:ℚ) (4515099525888,4520420710998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4218517078093/10000000000000:ℚ) (2818388415604,2823680391512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (519/400:ℚ) (17460222123105,17505754676283)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6228854676283/10000000000000:ℚ) (4992720604244,4997860211704)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17050619603594,17093187771120), powerIntervalFromScaled (12041662493/8565824000:ℚ) (20727314158730,20798030127746)⟩,⟨powerIntervalFromScaled (27446087369380591/62500000000000000:ℚ) (2989449879773,2994801647007), powerIntervalFromScaled (894864956221850551/1000000000000000000:ℚ) (8495995568321,8498047013694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668)⟩,⟨powerIntervalFromScaled (17528994450880591/62500000000000000:ℚ) (1548372958112,1552657210278), powerIntervalFromScaled (717005145414050551/1000000000000000000:ℚ) (6137751702140,6142191167689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17460222123105,17505754676283), powerIntervalFromScaled (5709/4000:ℚ) (21410662742624,21486966716713)⟩,⟨powerIntervalFromScaled (30006103116324341/62500000000000000:ℚ) (3407361161707,3412799543946), powerIntervalFromScaled (963758615118550551/1000000000000000000:ℚ) (9472766062345,9473526105046)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (20727314158730,20798030127746), powerIntervalFromScaled (75400312139/51394944000:ℚ) (22709568253307,22796774593661)⟩,⟨powerIntervalFromScaled (376392072747775717/500000000000000000:ℚ) (6592343663659,6596413757524), powerIntervalFromScaled (253775528591786227/250000000000000000:ℚ) (10222038559666,10222371580330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20855085865515,20926838709377)⟩,⟨powerIntervalFromScaled (288158692259575717/500000000000000000:ℚ) (4454730162473,4460069128326), powerIntervalFromScaled (207027131484686227/250000000000000000:ℚ) (7582462530072,7585571483544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21410662742624,21486966716713), powerIntervalFromScaled (11937/8000:ℚ) (23547409839760,23641835695693)⟩,⟨powerIntervalFromScaled (410559501942475717/500000000000000000:ℚ) (7488743499492,7491952045186), powerIntervalFromScaled (274902056142586227/250000000000000000:ℚ) (11492603804027,11494975855367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (22709568253307,22796774593661), powerIntervalFromScaled (1963766233/1284873600:ℚ) (24788535977716,24893913245704)⟩,⟨powerIntervalFromScaled (443708378132836957/500000000000000000:ℚ) (8392439075473,8394618009893), powerIntervalFromScaled (1171026852511636511/1000000000000000000:ℚ) (12602549555108,12606874799060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20855085865515,20926838709377), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310)⟩,⟨powerIntervalFromScaled (350984258743236957/500000000000000000:ℚ) (5949814772746,5954392584788), powerIntervalFromScaled (974840893772236511/1000000000000000000:ℚ) (9633022823923,9633556329513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23547409839760,23641835695693), powerIntervalFromScaled (1557/1000:ℚ) (25792748942792,25907202338768)⟩,⟨powerIntervalFromScaled (485600457455486957/500000000000000000:ℚ) (9580292032970,9580900516750), powerIntervalFromScaled (1272355761818036511/1000000000000000000:ℚ) (14231926933112,14239379537597)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (24788535977716,24893913245704), powerIntervalFromScaled (27233662167/17131648000:ℚ) (26964773275420,27090052210524)⟩,⟨powerIntervalFromScaled (1021969578393676459/1000000000000000000:ℚ) (10323518031406,10324005649642), powerIntervalFromScaled (663616218753559753/500000000000000000:ℚ) (15140200709823,15149519222388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490)⟩,⟨powerIntervalFromScaled (827486098482476459/1000000000000000000:ℚ) (7574101662425,7577219570673), powerIntervalFromScaled (560898779601859753/500000000000000000:ℚ) (11833971879410,11836928358948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25792748942792,25907202338768), powerIntervalFromScaled (519/320:ℚ) (28147329181086,28283774495456)⟩,⟨powerIntervalFromScaled (1122390874901276459/1000000000000000000:ℚ) (11843143105175,11846115489779), powerIntervalFromScaled (723302333000159753/500000000000000000:ℚ) (17176362318383,17190151468656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (26964773275420,27090052210524), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28089536550890,28225430625092)⟩,⟨powerIntervalFromScaled (37475414591105343/31250000000000000:ℚ) (13049456855837,13054610316370), powerIntervalFromScaled (1367547669037996429/1000000000000000000:ℚ) (15818727001824,15829492593275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26008206177807,26124631158142)⟩,⟨powerIntervalFromScaled (31113833725861593/31250000000000000:ℚ) (9936130620235,9936224925202), powerIntervalFromScaled (1157467722342996429/1000000000000000000:ℚ) (12389332457584,12393270812906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28147329181086,28283774495456), powerIntervalFromScaled (26469/16000:ℚ) (29365781278248,29513977052569)⟩,⟨powerIntervalFromScaled (41170901796311593/31250000000000000:ℚ) (14977300654156,14986278407862), powerIntervalFromScaled (1496402311785696429/1000000000000000000:ℚ) (18049543282744,18065362244914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28089536550890,28225430625092), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29238817225376,29385777282610)⟩,⟨powerIntervalFromScaled (1268812080063188077/1000000000000000000:ℚ) (14173890538504,14181226788417), powerIntervalFromScaled (288647046592252601/200000000000000000:ℚ) (17117778881449,17131434173846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26008206177807,26124631158142), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253)⟩,⟨powerIntervalFromScaled (1060679042754888077/1000000000000000000:ℚ) (10901431176132,10902827039851), powerIntervalFromScaled (245699356045112601/200000000000000000:ℚ) (13518961629401,13525009677334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29365781278248,29513977052569), powerIntervalFromScaled (6747/4000:ℚ) (30611776813946,30772235361373)⟩,⟨powerIntervalFromScaled (1396436552798988077/1000000000000000000:ℚ) (16310712513039,16322554525531), powerIntervalFromScaled (316376208167512601/200000000000000000:ℚ) (19580005410548,19599531936466)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29238817225376,29385777282610), powerIntervalFromScaled (11523532303/6852659200:ℚ) (30412679704704,30571162464802)⟩,⟨powerIntervalFromScaled (669173577041335397/500000000000000000:ℚ) (15326323198997,15336034235362), powerIntervalFromScaled (1518908660356956177/1000000000000000000:ℚ) (18448666826047,18465434704122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068)⟩,⟨powerIntervalFromScaled (562819674795235397/500000000000000000:ℚ) (11893396626323,11896456349511), powerIntervalFromScaled (1299498480083556177/1000000000000000000:ℚ) (14678941557965,14687302046413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30611776813946,30772235361373), powerIntervalFromScaled (27507/16000:ℚ) (31885390771831,32058631263723)⟩,⟨powerIntervalFromScaled (737821556469835397/500000000000000000:ℚ) (17683869655139,17698830742074), powerIntervalFromScaled (1667655540249056177/1000000000000000000:ℚ) (21154931818698,21178459409144)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (30412679704704,30571162464802), powerIntervalFromScaled (88001660863/51394944000:ℚ) (31611187374438,31781655352897)⟩,⟨powerIntervalFromScaled (175975960317421327/125000000000000000:ℚ) (16505673581486,16517948293196), powerIntervalFromScaled (398638853486513739/250000000000000000:ℚ) (19810279401745,19830379521376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055)⟩,⟨powerIntervalFromScaled (148814124218358827/125000000000000000:ℚ) (12910983352795,12915877722579), powerIntervalFromScaled (342615123340463739/250000000000000000:ℚ) (15868116024521,15878988659140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (31885390771831,32058631263723), powerIntervalFromScaled (14013/8000:ℚ) (33186696905388,33373245274284)⟩,⟨powerIntervalFromScaled (194384848656508827/125000000000000000:ℚ) (19095874841147,19114208629616), powerIntervalFromScaled (438428601521188739/250000000000000000:ℚ) (22773412422192,22801233459651)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (31611187374438,31781655352897), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32219702693202,32396338513977)⟩,⟨powerIntervalFromScaled (1502740618899688487/1000000000000000000:ℚ) (18161665192467,18177749411243), powerIntervalFromScaled (321613021129952027/200000000000000000:ℚ) (20056668840985,20077387103828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055), powerIntervalFromScaled (343386752729/205579776000:ℚ) (29977729560096,30131917441588)⟩,⟨powerIntervalFromScaled (1280847122212688487/1000000000000000000:ℚ) (14371299477721,14379032938075), powerIntervalFromScaled (276324599682172027/200000000000000000:ℚ) (16057836098082,16069122040843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33186696905388,33373245274284), powerIntervalFromScaled (56571/32000:ℚ) (33847757260223,34041158879434)⟩,⟨powerIntervalFromScaled (1660291571994688487/1000000000000000000:ℚ) (21018208461623,21041381603743), powerIntervalFromScaled (354509428439092027/200000000000000000:ℚ) (23132612104150,23161409657163)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32219702693202,32396338513977), powerIntervalFromScaled (179153658907/102789888000:ℚ) (32834402634206,33017324064455)⟩,⟨powerIntervalFromScaled (1538034981733914197/1000000000000000000:ℚ) (18790020020229,18807609663285), powerIntervalFromScaled (1645220192763336551/1000000000000000000:ℚ) (20739264386452,20761718492000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (29977729560096,30131917441588), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592)⟩,⟨powerIntervalFromScaled (1313837668423314197/1000000000000000000:ℚ) (14916859110533,14925711099341), powerIntervalFromScaled (1416427720777036551/1000000000000000000:ℚ) (16653955607910,16666561713235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (33847757260223,34041158879434), powerIntervalFromScaled (5709/3200:ℚ) (34515767780775,34716156626498)⟩,⟨powerIntervalFromScaled (1700840438436014197/1000000000000000000:ℚ) (21774538324912,21799688563933), powerIntervalFromScaled (1815103448967636551/1000000000000000000:ℚ) (23950833378330,23981886111920)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (32834402634206,33017324064455), powerIntervalFromScaled (72291530999/41115955200:ℚ) (33455294848697,33644620358564)⟩,⟨powerIntervalFromScaled (786653248961172017/500000000000000000:ℚ) (19424704600255,19443846555682), powerIntervalFromScaled (1682360672233843001/1000000000000000000:ℚ) (21428795591526,21453037104140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31167158268614,31333160451990)⟩,⟨powerIntervalFromScaled (673401228352422017/500000000000000000:ℚ) (15468394823733,15478407746188), powerIntervalFromScaled (1451214681576443001/1000000000000000000:ℚ) (17256618293698,17270591303721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (34515767780775,34716156626498), powerIntervalFromScaled (57609/32000:ℚ) (35190737358952,35398248226609)⟩,⟨powerIntervalFromScaled (870721506289622017/500000000000000000:ℚ) (22540320602945,22567512460597), powerIntervalFromScaled (1857723459038343001/1000000000000000000:ℚ) (24779271695573,24812650136115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (33455294848697,33644620358564), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34082386930283,34278235688334)⟩,⟨powerIntervalFromScaled (321710799730933547/200000000000000000:ℚ) (20065603372736,20086344135493), powerIntervalFromScaled (1719485240897666521/1000000000000000000:ℚ) (22125143937402,22151224022308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31167158268614,31333160451990), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534)⟩,⟨powerIntervalFromScaled (275948068129273547/200000000000000000:ℚ) (16025787926275,16037003816593), powerIntervalFromScaled (1485982601417666521/1000000000000000000:ℚ) (17865702919584,17881089198727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (35190737358952,35398248226609), powerIntervalFromScaled (3633/2000:ℚ) (35872674817410,36087443316150)⟩,⟨powerIntervalFromScaled (356419649936033547/200000000000000000:ℚ) (23315462566274,23344760409038), powerIntervalFromScaled (1900406003679266521/1000000000000000000:ℚ) (25617833037991,25653607568408)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34082386930283,34278235688334), powerIntervalFromScaled (367758329357/205579776000:ℚ) (34715686415865,34918178284585)⟩,⟨powerIntervalFromScaled (328755268886062991/200000000000000000:ℚ) (20712603515858,20734989188419), powerIntervalFromScaled (35131852570412657/20000000000000000:ℚ) (22828193600608,22856163024109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32381271711043,32559554333904)⟩,⟨powerIntervalFromScaled (282530040555442991/200000000000000000:ℚ) (16588922867874,16601383389656), powerIntervalFromScaled (30414604669050657/20000000000000000:ℚ) (18481091312616,18497936847579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (35872674817410,36087443316150), powerIntervalFromScaled (58647/32000:ℚ) (36561588910712,36783751457989)⟩,⟨powerIntervalFromScaled (364561026628602991/200000000000000000:ℚ) (24099874139812,24131342178707), powerIntervalFromScaled (38862998917220657/20000000000000000:ℚ) (26466425994336,26504666853472)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (34715686415865,34918178284585), powerIntervalFromScaled (185454333269/102789888000:ℚ) (35355200786546,35564456317912)⟩,⟨powerIntervalFromScaled (1678972423804516793/1000000000000000000:ℚ) (21365594807837,21389671100908), powerIntervalFromScaled (896840798186385851/500000000000000000:ℚ) (23537831320516,23567740450295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32381271711043,32559554333904), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782)⟩,⟨powerIntervalFromScaled (1445530953322316793/1000000000000000000:ℚ) (17157687064038,17171433510730), powerIntervalFromScaled (777728180979885851/500000000000000000:ℚ) (19102668197096,19121018596949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (36561588910712,36783751457989), powerIntervalFromScaled (29583/16000:ℚ) (37257488326453,37487182142690)⟩,⟨powerIntervalFromScaled (1863562673289216793/1000000000000000000:ℚ) (24893467761665,24927170052104), powerIntervalFromScaled (992977089425285851/500000000000000000:ℚ) (27324961624629,27365738906710)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (35355200786546,35564456317912), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36000937468513,36217077899627)⟩,⟨powerIntervalFromScaled (857070576104600657/500000000000000000:ℚ) (22024469499033,22050281732335), powerIntervalFromScaled (1830750935888658931/1000000000000000000:ℚ) (24253946276312,24285845081809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889)⟩,⟨powerIntervalFromScaled (739190764516000657/500000000000000000:ℚ) (17731970735124,17747044030577), powerIntervalFromScaled (1590159801014858931/1000000000000000000:ℚ) (19730321041851,19750221538232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (37257488326453,37487182142690), powerIntervalFromScaled (11937/6400:ℚ) (37960381686357,38197744789692)⟩,⟨powerIntervalFromScaled (952184953099950657/500000000000000000:ℚ) (25696158252426,25732158694134), powerIntervalFromScaled (2028817624895158931/1000000000000000000:ℚ) (28193353334641,28236736988809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36000937468513,36217077899627), powerIntervalFromScaled (3772093409/2055797760:ℚ) (36652903833907,36876051082691)⟩,⟨powerIntervalFromScaled (874640735422075307/500000000000000000:ℚ) (22689122193232,22716715296336), powerIntervalFromScaled (1867799467408741759/1000000000000000000:ℚ) (24976429972591,25010368025445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013)⟩,⟨powerIntervalFromScaled (755600446041125307/500000000000000000:ℚ) (18311666758047,18328107457147), powerIntervalFromScaled (1624839393240941759/1000000000000000000:ℚ) (20363939919202,20385435366601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (37960381686357,38197744789692), powerIntervalFromScaled (15051/8000:ℚ) (38670277547351,38915448748461)⟩,⟨powerIntervalFromScaled (972612946314275307/500000000000000000:ℚ) (26507862693999,26546225030986), powerIntervalFromScaled (2071739233985741759/1000000000000000000:ℚ) (29071516759300,29117576589213)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (36652903833907,36876051082691), powerIntervalFromScaled (252523006327/137053184000:ℚ) (36981225437112,37207922025548)⟩,⟨powerIntervalFromScaled (1799516887590371157/1000000000000000000:ℚ) (23650106557986,23680325519136), powerIntervalFromScaled (1871479855288336307/1000000000000000000:ℚ) (25048568072208,25082711460728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34565553212183,34766465260447)⟩,⟨powerIntervalFromScaled (1559112570995671157/1000000000000000000:ℚ) (19168491027408,19187002565717), powerIntervalFromScaled (1627334178778236307/1000000000000000000:ℚ) (20409765890913,20431377839927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (38670277547351,38915448748461), powerIntervalFromScaled (120927/64000:ℚ) (39027854072334,39276981622609)⟩,⟨powerIntervalFromScaled (2001254258934771157/1000000000000000000:ℚ) (27633943129081,27675643142027), powerIntervalFromScaled (2078385814994436307/1000000000000000000:ℚ) (29208266564423,29254746717678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (36981225437112,37207922025548), powerIntervalFromScaled (380359678081/205579776000:ℚ) (37311107201663,37541383862622)⟩,⟨powerIntervalFromScaled (1817224505953766057/1000000000000000000:ℚ) (23991850167514,24023017058037), powerIntervalFromScaled (1889825364948101291/1000000000000000000:ℚ) (25409135783735,25444310116629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34565553212183,34766465260447), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991)⟩,⟨powerIntervalFromScaled (1575657283460866057/1000000000000000000:ℚ) (19467242597000,19486489706026), powerIntervalFromScaled (1644493334585001291/1000000000000000000:ℚ) (20725841483044,20748261128376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (39027854072334,39276981622609), powerIntervalFromScaled (60723/32000:ℚ) (39387184402604,39640303299609)⟩,⟨powerIntervalFromScaled (2021887369475966057/1000000000000000000:ℚ) (28052366126675,28095323885883), powerIntervalFromScaled (2099717308646801291/1000000000000000000:ℚ) (29648523750253,29696363556091)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (37311107201663,37541383862622), powerIntervalFromScaled (763869693343/411159552000:ℚ) (37642550034248,37876437584521)⟩,⟨powerIntervalFromScaled (1834924601408577441/1000000000000000000:ℚ) (24335000001532,24367126008244), powerIntervalFromScaled (119260304120782273/62500000000000000:ℚ) (25771216306839,25807433569747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35203599077196,35411246254137)⟩,⟨powerIntervalFromScaled (1592193785048877441/1000000000000000000:ℚ) (19767307449714,19787300226214), powerIntervalFromScaled (103852858305882273/62500000000000000:ℚ) (21043329411196,21066567579156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (39387184402604,39640303299609), powerIntervalFromScaled (24393/12800:ℚ) (39748269590012,40005414928960)⟩,⟨powerIntervalFromScaled (2042532321502677441/1000000000000000000:ℚ) (28473021745059,28517253322528), powerIntervalFromScaled (132566412523526023/62500000000000000:ℚ) (30091152995679,30140369586762)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (37642550034248,37876437584521), powerIntervalFromScaled (63918335877/34263296000:ℚ) (37975554838334,38213084178374)⟩,⟨powerIntervalFromScaled (463154262374307193/250000000000000000:ℚ) (24679543637108,24712639898032), powerIntervalFromScaled (96324911095265927/50000000000000000:ℚ) (26134796931256,26172069060657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35203599077196,35411246254137), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687)⟩,⟨powerIntervalFromScaled (402180488448007193/250000000000000000:ℚ) (20068673048537,20089421543053), powerIntervalFromScaled (83939562001830927/50000000000000000:ℚ) (21362216868032,21386284338311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (39748269590012,40005414928960), powerIntervalFromScaled (30621/16000:ℚ) (40111110682551,40372317655990)⟩,⟨powerIntervalFromScaled (515797251268407193/250000000000000000:ℚ) (28895900347636,28941421795745), powerIntervalFromScaled (107121078483345927/50000000000000000:ℚ) (30536144556470,30586755047324)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (37975554838334,38213084178374), powerIntervalFromScaled (154034073541/82231910400:ℚ) (38310122514185,38551324627854)⟩,⟨powerIntervalFromScaled (935150863580956687/500000000000000000:ℚ) (25025468774648,25059546379077), powerIntervalFromScaled (972412649030842407/500000000000000000:ℚ) (26499865069332,26538203952582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35847865504483,36062368885781)⟩,⟨powerIntervalFromScaled (812620834551356687/500000000000000000:ℚ) (20371326993011,20392841209926), powerIntervalFromScaled (847964861927192407/500000000000000000:ℚ) (21682491181548,21707398687247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (40111110682551,40372317655990), powerIntervalFromScaled (123003/64000:ℚ) (40475708724387,40741012621895)⟩,⟨powerIntervalFromScaled (1041928655791806687/500000000000000000:ℚ) (29320992414944,29367819766458), powerIntervalFromScaled (1081897048732892407/500000000000000000:ℚ) (30983488804645,31035510291647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (38310122514185,38551324627854), powerIntervalFromScaled (386660352443/205579776000:ℚ) (38646253958894,38891159913206)⟩,⟨powerIntervalFromScaled (1887978512717412799/1000000000000000000:ℚ) (25372763235205,25407833223768), powerIntervalFromScaled (981572980549728441/500000000000000000:ℚ) (26866408253397,26905825728772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35847865504483,36062368885781), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929)⟩,⟨powerIntervalFromScaled (1641752811747212799/1000000000000000000:ℚ) (20675257016003,20697546913596), powerIntervalFromScaled (856530526835878441/500000000000000000:ℚ) (22004139811914,22029898039582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (40475708724387,40741012621895), powerIntervalFromScaled (61761/32000:ℚ) (40842064755885,41111500963767)⟩,⟨powerIntervalFromScaled (2104537133737612799/1000000000000000000:ℚ) (29748288541937,29796437810018), powerIntervalFromScaled (1092590033077778441/500000000000000000:ℚ) (31433176225806,31486625787173)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (38646253958894,38891159913206), powerIntervalFromScaled (258823680689/137053184000:ℚ) (38983950066404,39232591011273)⟩,⟨powerIntervalFromScaled (76225891433008097/40000000000000000:ℚ) (25721414957891,25757488322615), powerIntervalFromScaled (495365019797400489/250000000000000000:ℚ) (27234414133199,27274921989940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36498359878872,36719841222037)⟩,⟨powerIntervalFromScaled (66330210552768097/40000000000000000:ℚ) (20980450980560,21003526471063), powerIntervalFromScaled (432546275066500489/250000000000000000:ℚ) (22327150348393,22353769938066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (40842064755885,41111500963767), powerIntervalFromScaled (124041/64000:ℚ) (41210179813644,41483783814625)⟩,⟨powerIntervalFromScaled (85009134620972097/40000000000000000:ℚ) (30177779435339,30227266613556), powerIntervalFromScaled (551644839881200489/250000000000000000:ℚ) (31885197416528,31940092112310)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (38983950066404,39232591011273), powerIntervalFromScaled (48726336203/25697472000:ℚ) (39323211727529,39575618895522)⟩,⟨powerIntervalFromScaled (240413490933448093/125000000000000000:ℚ) (26071411997354,26108499681730), powerIntervalFromScaled (1999767521948477907/1000000000000000000:ℚ) (27603870473439,27645480451792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36498359878872,36719841222037), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436)⟩,⟨powerIntervalFromScaled (209343613589298093/125000000000000000:ℚ) (21286896876889,21310767826547), powerIntervalFromScaled (1747301735839877907/1000000000000000000:ℚ) (22651510506395,22679002051628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (41210179813644,41483783814625), powerIntervalFromScaled (1557/800:ℚ) (41580054930523,41857862303453)⟩,⟨powerIntervalFromScaled (268241362773948093/125000000000000000:ℚ) (30609455911104,30660296973445), powerIntervalFromScaled (2227991862741577907/1000000000000000000:ℚ) (32339543081882,32395899953949)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (39323211727529,39575618895522), powerIntervalFromScaled (782771716429/411159552000:ℚ) (39664039829982,39920244536067)⟩,⟨powerIntervalFromScaled (970480159961362401/500000000000000000:ℚ) (26422742521342,26460855420393), powerIntervalFromScaled (1009034080205011971/500000000000000000:ℚ) (27974765151363,28017488942627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37155089531789,37383671271910)⟩,⟨powerIntervalFromScaled (845616815553112401/500000000000000000:ℚ) (21594582819445,21619259048572), powerIntervalFromScaled (882205416997161971/500000000000000000:ℚ) (22977208124609,23005582172523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (41580054930523,41857862303453), powerIntervalFromScaled (125079/64000:ℚ) (41951691135673,42233737555222)⟩,⟨powerIntervalFromScaled (1083322320111062401/500000000000000000:ℚ) (31043308891950,31095519792833), powerIntervalFromScaled (1124708731162761971/500000000000000000:ℚ) (32796204032978,32854040105016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (39664039829982,39920244536067), powerIntervalFromScaled (26197401787/13705318400:ℚ) (40006435258395,40266468899697)⟩,⟨powerIntervalFromScaled (195860434674027287/100000000000000000:ℚ) (26775394808343,26814543768687), powerIntervalFromScaled (101818093349984587/50000000000000000:ℚ) (28347086154454,28390935401026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37155089531789,37383671271910), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719)⟩,⟨powerIntervalFromScaled (170770931692097287/100000000000000000:ℚ) (21903497044094,21928988327138), powerIntervalFromScaled (89075613485094587/50000000000000000:ℚ) (23304231162243,23333498213558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (41951691135673,42233737555222), powerIntervalFromScaled (62799/32000:ℚ) (42325089454560,42611410690929)⟩,⟨powerIntervalFromScaled (218736947730937287/100000000000000000:ℚ) (31479329404964,31532926079251), powerIntervalFromScaled (113542802306144587/50000000000000000:ℚ) (33255171184648,33314503462149)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (40006435258395,40266468899697), powerIntervalFromScaled (789072390791/411159552000:ℚ) (40350398894346,40614292949899)⟩,⟨powerIntervalFromScaled (494059973179526047/250000000000000000:ℚ) (27129357245306,27169553065227), powerIntervalFromScaled (1027324257754276601/500000000000000000:ℚ) (28720821578181,28765807873605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634)⟩,⟨powerIntervalFromScaled (431043963328851047/250000000000000000:ℚ) (22213627905412,22239943971010), powerIntervalFromScaled (899302959641026601/500000000000000000:ℚ) (23632567696370,23662738205453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (42325089454560,42611410690929), powerIntervalFromScaled (126117/64000:ℚ) (42700250909000,42990882827623)⟩,⟨powerIntervalFromScaled (552026328083651047/250000000000000000:ℚ) (31917508579294,31972506942306), powerIntervalFromScaled (1146153751640476601/500000000000000000:ℚ) (33716435553159,33777281023418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (40350398894346,40614292949899), powerIntervalFromScaled (198055681993/102789888000:ℚ) (40695931616377,40963717646883)⟩,⟨powerIntervalFromScaled (124616677742449679/62500000000000000:ℚ) (27484618325421,27525871754935), powerIntervalFromScaled (2072927981067382663/1000000000000000000:ℚ) (29095959623808,29142094512819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956)⟩,⟨powerIntervalFromScaled (108789570540818429/62500000000000000:ℚ) (22524963874031,22552114405076), powerIntervalFromScaled (1815691660374682663/1000000000000000000:ℚ) (23962205919318,23993290294227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (42700250909000,42990882827623), powerIntervalFromScaled (31659/16000:ℚ) (43077176517185,43372155078438)⟩,⟨powerIntervalFromScaled (139303252834037179/62500000000000000:ℚ) (32357837643914,32414253591442), powerIntervalFromScaled (2313771724222882663/1000000000000000000:ℚ) (34179988254009,34242363886118)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (40695931616377,40963717646883), powerIntervalFromScaled (265124355051/137053184000:ℚ) (41043034300018,41314743947604)⟩,⟨powerIntervalFromScaled (2011485087449176539/1000000000000000000:ℚ) (27841166645977,27883488386901), powerIntervalFromScaled (2091200140122807253/1000000000000000000:ℚ) (29472488596290,29519783574868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546)⟩,⟨powerIntervalFromScaled (1757081032483076539/1000000000000000000:ℚ) (22837493534109,22865488167815), powerIntervalFromScaled (1832769371917007253/1000000000000000000:ℚ) (24293134136204,24325142738726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (43077176517185,43372155078438), powerIntervalFromScaled (25431/12800:ℚ) (43455867293706,43755228552618)⟩,⟨powerIntervalFromScaled (2249609577529976539/1000000000000000000:ℚ) (32800307925461,32858157333785), powerIntervalFromScaled (2335248600624207253/1000000000000000000:ℚ) (34645820499794,34709743244642)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (41043034300018,41314743947604), powerIntervalFromScaled (399261701167/205579776000:ℚ) (41391707817813,41667372805790)⟩,⟨powerIntervalFromScaled (1014547255917132757/500000000000000000:ℚ) (28198990906269,28242391612293), powerIntervalFromScaled (2109464870413042337/1000000000000000000:ℚ) (29850396902216,29898863417634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852)⟩,⟨powerIntervalFromScaled (886759727758582757/500000000000000000:ℚ) (23151205580854,23180053908814), powerIntervalFromScaled (1849838934119242337/1000000000000000000:ℚ) (24625340762498,24658283908204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (43455867293706,43755228552618), powerIntervalFromScaled (63837/32000:ℚ) (43836324249588,44140104355551)⟩,⟨powerIntervalFromScaled (1135188905601532757/500000000000000000:ℚ) (33244910846115,33304209572016), powerIntervalFromScaled (2356738025389142337/1000000000000000000:ℚ) (35113923598141,35179410388405)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (41391707817813,41667372805790), powerIntervalFromScaled (9431455759/4837171200:ℚ) (41741953039335,42021605171964)⟩,⟨powerIntervalFromScaled (2046695006600519567/1000000000000000000:ℚ) (28558079905592,28602570182346), powerIntervalFromScaled (2127722050945056797/1000000000000000000:ℚ) (30229673047834,30279322498709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931)⟩,⟨powerIntervalFromScaled (1789948289609819567/1000000000000000000:ℚ) (23466088818150,23495800386407), powerIntervalFromScaled (1866900228441756797/1000000000000000000:ℚ) (24958814321697,24992702279980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (43836324249588,44140104355551), powerIntervalFromScaled (128193/64000:ℚ) (44218548392312,44526783588798)⟩,⟨powerIntervalFromScaled (2291156649778019567/1000000000000000000:ℚ) (33691637921578,33752401802359), powerIntervalFromScaled (2378239892628456797/1000000000000000000:ℚ) (35584288949709,35651356699858)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (41741953039335,42021605171964), powerIntervalFromScaled (33534336529/17131648000:ℚ) (42093770831215,42377441993464)⟩,⟨powerIntervalFromScaled (1032143231226448461/500000000000000000:ℚ) (28918422541280,28964012946405), powerIntervalFromScaled (2145971561971200007/1000000000000000000:ℚ) (30610305637099,30661149373445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479)⟩,⟨powerIntervalFromScaled (903183713868848461/500000000000000000:ℚ) (23782132156260,23812716465368), powerIntervalFromScaled (1883953137572700007/1000000000000000000:ℚ) (25293543443062,25328386437190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (44218548392312,44526783588798), powerIntervalFromScaled (16089/8000:ℚ) (44602540725842,44915267350119)⟩,⟨powerIntervalFromScaled (1155972998875298461/500000000000000000:ℚ) (34140480759104,34202725612602), powerIntervalFromScaled (2399754097636700007/1000000000000000000:ℚ) (36056908046237,36125573652528)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (42093770831215,42377441993464), powerIntervalFromScaled (807974413877/411159552000:ℚ) (42447162057158,42734884214472)⟩,⟨powerIntervalFromScaled (1040934385607406533/500000000000000000:ℚ) (29280007806794,29326708850016), powerIntervalFromScaled (27052666062095387/12500000000000000:ℚ) (30992283369816,31044332693094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852)⟩,⟨powerIntervalFromScaled (911388381989256533/500000000000000000:ℚ) (24099324609568,24130791114662), powerIntervalFromScaled (23762469317570387/12500000000000000:ℚ) (25629516859414,25665325066578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (44602540725842,44915267350119), powerIntervalFromScaled (129231/64000:ℚ) (44988302250655,45305556733503)⟩,⟨powerIntervalFromScaled (1166372880338756533/500000000000000000:ℚ) (34591431055560,34655172680166), powerIntervalFromScaled (30266006710884137/12500000000000000:ℚ) (36531772468655,36602052809132)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (42447162057158,42734884214472), powerIntervalFromScaled (405562375529/205579776000:ℚ) (42802127577967,43093932776031)⟩,⟨powerIntervalFromScaled (2099441825808991253/1000000000000000000:ℚ) (29642824789893,29690646933089), powerIntervalFromScaled (2182447102612224009/1000000000000000000:ℚ) (31375595039807,31428861202981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093)⟩,⟨powerIntervalFromScaled (1839176193493091253/1000000000000000000:ℚ) (24417655294447,24450013405306), powerIntervalFromScaled (1918033337018424009/1000000000000000000:ℚ) (25966723405024,26003506956384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (44988302250655,45305556733503), powerIntervalFromScaled (519/256:ℚ) (45375833963761,45697652829195)⟩,⟨powerIntervalFromScaled (2353555845158691253/1000000000000000000:ℚ) (35044480595600,35109734770277), powerIntervalFromScaled (2442819107928624009/1000000000000000000:ℚ) (37008873885252,37080785819751)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (42802127577967,43093932776031), powerIntervalFromScaled (271425029413/137053184000:ℚ) (43158668251564,43454588616072)⟩,⟨powerIntervalFromScaled (2117005520237872549/1000000000000000000:ℚ) (30006862670829,30055816328103), powerIntervalFromScaled (1100336449382075611/500000000000000000:ℚ) (31760229533159,31814723740747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956)⟩,⟨powerIntervalFromScaled (1855565612505172549/1000000000000000000:ℚ) (24737113427144,24770372508261), powerIntervalFromScaled (967530199326275611/500000000000000000:ℚ) (26305152013547,26342920994288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (45375833963761,45697652829195), powerIntervalFromScaled (130269/64000:ℚ) (45765136858736,46091556723725)⟩,⟨powerIntervalFromScaled (2374376158817272549/1000000000000000000:ℚ) (35499621249833,35566403734134), powerIntervalFromScaled (1232184854764725611/500000000000000000:ℚ) (37488204049909,37561764420053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (43158668251564,43454588616072), powerIntervalFromScaled (40871271271/20557977600:ℚ) (43516784933008,43816852669434)⟩,⟨powerIntervalFromScaled (33352496086952599/15625000000000000:ℚ) (30372110720612,30422206258367), powerIntervalFromScaled (88755622337719611/40000000000000000:ℚ) (32146175826492,32201909234623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933)⟩,⟨powerIntervalFromScaled (58498278696358323/31250000000000000:ℚ) (25057688321759,25091857692409), powerIntervalFromScaled (78083144707715611/40000000000000000:ℚ) (26644791716040,26683556165419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (45765136858736,46091556723725), powerIntervalFromScaled (32697/16000:ℚ) (46156211925741,46487269499937)⟩,⟨powerIntervalFromScaled (37425103285658849/15625000000000000:ℚ) (35956844973092,36025171507178), powerIntervalFromScaled (99437289659731611/40000000000000000:ℚ) (37969754800368,38044980429575)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (249/256:ℚ) (9421339865836,9423952251853)⟩ ![
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (43516784933008,43816852669434), powerIntervalFromScaled (546000396007/274106368000:ℚ) (43696434543103,43998588067408)⟩,⟨powerIntervalFromScaled (2161258821811589043/1000000000000000000:ℚ) (30930315544605,30982168808469), powerIntervalFromScaled (221888618776079619/100000000000000000:ℚ) (32146083054996,32201816164424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41052650272423,41324468816106)⟩,⟨powerIntervalFromScaled (1897468421038389043/1000000000000000000:ℚ) (25559836510313,25595443992431), powerIntervalFromScaled (195147426263059619/100000000000000000:ℚ) (26632706678277,26671435595947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (46156211925741,46487269499937), powerIntervalFromScaled (52419/25600:ℚ) (46352414332254,46685804556059)⟩,⟨powerIntervalFromScaled (2425201521084889043/1000000000000000000:ℚ) (36618479895575,36689056072477), powerIntervalFromScaled (248760783662589619/100000000000000000:ℚ) (38007257087301,38082612786892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9421339865836,9423952251853), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (43696434543103,43998588067408), powerIntervalFromScaled (820575762601/411159552000:ℚ) (43876478474521,44180725867888)⟩,⟨powerIntervalFromScaled (217006937090607743/100000000000000000:ℚ) (31115227025627,31167665874619), powerIntervalFromScaled (556986877864585029/250000000000000000:ℚ) (32338599897604,32394953724427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41052650272423,41324468816106), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273)⟩,⟨powerIntervalFromScaled (190569094383807743/100000000000000000:ℚ) (25722278315473,25758354173599), powerIntervalFromScaled (489983856574210029/250000000000000000:ℚ) (26802059336447,26841286916979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (46352414332254,46685804556059), powerIntervalFromScaled (131307/64000:ℚ) (46549060151552,46884792237011)⟩,⟨powerIntervalFromScaled (243566734982117743/100000000000000000:ℚ) (36850237236357,36921605642536), powerIntervalFromScaled (624588537092660029/250000000000000000:ℚ) (38248054543772,38324246718918)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (251/256:ℚ) (9584789419849,9586680158617)⟩ ![
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (43876478474521,44180725867888), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44056916833350,44363266186868)⟩,⟨powerIntervalFromScaled (2178877512645019527/1000000000000000000:ℚ) (31300437354081,31353464373904), powerIntervalFromScaled (1118503359406943997/500000000000000000:ℚ) (32531436174960,32588413459017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41401367219304,41677141981339)⟩,⟨powerIntervalFromScaled (1913910898610219527/1000000000000000000:ℚ) (25884995558514,25921542116929), powerIntervalFromScaled (984197149130493997/500000000000000000:ℚ) (26971706379066,27011435085541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (46549060151552,46884792237011), powerIntervalFromScaled (263133/128000:ℚ) (46746149506457,47084232677121)⟩,⟨powerIntervalFromScaled (2446135680348119527/1000000000000000000:ℚ) (37082513788653,37154678375893), powerIntervalFromScaled (1254551683919593997/500000000000000000:ℚ) (38489399580760,38566432398060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9584789419849,9586680158617), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44056916833350,44363266186868), powerIntervalFromScaled (137287683297/68526592000:ℚ) (44237749725503,44546209140156)⟩,⟨powerIntervalFromScaled (2187683234247233199/1000000000000000000:ℚ) (31485945218295,31539562988694), powerIntervalFromScaled (2246063795928648119/1000000000000000000:ℚ) (32724590545309,32782194020434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41401367219304,41677141981339), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009)⟩,⟨powerIntervalFromScaled (1922128272842633199/1000000000000000000:ℚ) (26047986935776,26085006513113), powerIntervalFromScaled (1976850864913948119/1000000000000000000:ℚ) (27141646473404,27181878763205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (46746149506457,47084232677121), powerIntervalFromScaled (65913/32000:ℚ) (46943682519583,47284126010495)⟩,⟨powerIntervalFromScaled (2456606501557933199/1000000000000000000:ℚ) (37315308574575,37388273292233), powerIntervalFromScaled (2519855482962548119/1000000000000000000:ℚ) (38731291210845,38809168834636)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (253/256:ℚ) (9749743608764,9750892971972)⟩ ![
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (44237749725503,44546209140156), powerIntervalFromScaled (330120507349/164463820800:ℚ) (44418977256716,44729554843368)⟩,⟨powerIntervalFromScaled (549121630748497383/250000000000000000:ℚ) (31671749311888,31725960406657), powerIntervalFromScaled (2255118728970897071/1000000000000000000:ℚ) (32918061672167,32976294066190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (41751655893906,42031418680786)⟩,⟨powerIntervalFromScaled (482585763521222383/250000000000000000:ℚ) (26211251149276,26248746058521), powerIntervalFromScaled (1985305112712697071/1000000000000000000:ℚ) (27311878292375,27352616617188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (46943682519583,47284126010495), powerIntervalFromScaled (264171/128000:ℚ) (47141659313334,47484472371012)⟩,⟨powerIntervalFromScaled (616769950600497383/250000000000000000:ℚ) (37548620621116,37622389416123), powerIntervalFromScaled (2530610481735297071/1000000000000000000:ℚ) (38973728451461,39052455043812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9749743608764,9750892971972), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (44418977256716,44729554843368), powerIntervalFromScaled (826876436963/411159552000:ℚ) (44600599532553,44913303411934)⟩,⟨powerIntervalFromScaled (441057473245717459/200000000000000000:ℚ) (31857848333727,31912655320708), powerIntervalFromScaled (566042876044173121/250000000000000000:ℚ) (33111848224296,33170712259049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (41751655893906,42031418680786), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980)⟩,⟨powerIntervalFromScaled (387711045989517459/200000000000000000:ℚ) (26374786906646,26412759455146), powerIntervalFromScaled (498439257045323121/250000000000000000:ℚ) (27482400514510,27523647320331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (47141659313334,47484472371012), powerIntervalFromScaled (26469/12800:ℚ) (47340080009910,47685271892328)⟩,⟨powerIntervalFromScaled (495511114378077459/200000000000000000:ℚ) (37782448960107,37857025776969), powerIntervalFromScaled (635342088054023121/250000000000000000:ℚ) (39216710324868,39296290045586)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (255/256:ℚ) (9916204224905,9916592342753)⟩ ![
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (44600599532553,44913303411934), powerIntervalFromScaled (32488298257/16123904000:ℚ) (44782616658407,45097454961098)⟩,⟨powerIntervalFromScaled (2214085751355386943/1000000000000000000:ℚ) (32044240987868,32099646428959), powerIntervalFromScaled (1136611053924034371/500000000000000000:ℚ) (33305948875631,33365447266953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42103517162777,42387299861699)⟩,⟨powerIntervalFromScaled (1946764788101386943/1000000000000000000:ℚ) (26538592921073,26577045410537), powerIntervalFromScaled (1001103298954084371/500000000000000000:ℚ) (27653211823863,27694969550998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (47340080009910,47685271892328), powerIntervalFromScaled (265209/128000:ℚ) (47538944731302,47886524707878)⟩,⟨powerIntervalFromScaled (2488033799091086943/1000000000000000000:ℚ) (38016792628160,38092181408959), powerIntervalFromScaled (1276064541263034371/500000000000000000:ℚ) (39460235858083,39540672864709)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9916204224905,9916592342753), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (44782616658407,45097454961098), powerIntervalFromScaled (6484584173/3212184000:ℚ) (44965028739494,45282009605916)⟩,⟨powerIntervalFromScaled (1111440832920237231/500000000000000000:ℚ) (32230925983534,32286932434694), powerIntervalFromScaled (456454105270657611/200000000000000000:ℚ) (33500362305256,33560497762991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42103517162777,42387299861699), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (977485858138737231/500000000000000000:ℚ) (26702667911263,26741602637770), powerIntervalFromScaled (402130761709477611/200000000000000000:ℚ) (27824310909994,27866581993065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (47538944731302,47886524707878), powerIntervalFromScaled (519/250:ℚ) (47738253599297,48088230950871)⟩,⟨powerIntervalFromScaled (1249257236564987231/500000000000000000:ℚ) (38251650666634,38327855351030), powerIntervalFromScaled (512578532169757611/200000000000000000:ℚ) (39704304082845,39785602530658)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T0Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T0Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T0Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T0Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T0Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T0Pack4Fast.wy smallRowParametersB4T0Pack4Fast.wz smallRowParametersB4T0Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T1Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5072194273129/8000000000000:ℚ),(4060778273129/8000000000000:ℚ),(251449/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (232871063/1606092000:ℚ) (157359142220,160427393869)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10596709566018657/20000000000000000:ℚ) (3937630657056,3943070487342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (21344188101,21963502347), powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10447023005936657/20000000000000000:ℚ) (3856287077196,3861733935977)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (157359142220,160427393869), powerIntervalFromScaled (882523/3212184:ℚ) (621856357871,629942373932)⟩,⟨powerIntervalFromScaled (91082055278353547/200000000000000000:ℚ) (3153392125421,3158787566780), powerIntervalFromScaled (701436499654756177/1000000000000000000:ℚ) (5943199451282,5947781974586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242)⟩,⟨powerIntervalFromScaled (80163568892153547/200000000000000000:ℚ) (2614618234084,2619818813436), powerIntervalFromScaled (668484881818656177/1000000000000000000:ℚ) (5538073151321,5542922941237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729), powerIntervalFromScaled (1066432811/3212184000:ℚ) (934191971663,944549668315)⟩,⟨powerIntervalFromScaled (84789909390693547/200000000000000000:ℚ) (2838977306983,2844277275858), powerIntervalFromScaled (684988215626756177/1000000000000000000:ℚ) (5739836239850,5744558215783)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (621856357871,629942373932), powerIntervalFromScaled (1090913437/3212184000:ℚ) (980907905246,991558486289)⟩,⟨powerIntervalFromScaled (616082576345288077/1000000000000000000:ℚ) (4912916234857,4918091073555), powerIntervalFromScaled (738198970741696429/1000000000000000000:ℚ) (6405783211122,6410010694356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852)⟩,⟨powerIntervalFromScaled (551698340088988077/1000000000000000000:ℚ) (4178318352638,4183722999176), powerIntervalFromScaled (683968259420596429/1000000000000000000:ℚ) (5727300134185,5732030361327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (934191971663,944549668315), powerIntervalFromScaled (79676453/200761500:ℚ) (1371186581363,1383917046858)⟩,⟨powerIntervalFromScaled (576846720288388077/1000000000000000000:ℚ) (4460734982182,4466072233412), powerIntervalFromScaled (706965409362496429/1000000000000000000:ℚ) (6012062347773,6016595297133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (980907905246,991558486289), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (654354797568376459/1000000000000000000:ℚ) (5367162385738,5372111946431), powerIntervalFromScaled (387758212965059753/500000000000000000:ℚ) (6886491418568,6890297568820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353)⟩,⟨powerIntervalFromScaled (580861859786776459/1000000000000000000:ℚ) (4506366755977,4511690587498), powerIntervalFromScaled (355722519802509753/500000000000000000:ℚ) (6068041345477,6072533134999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1371186581363,1383917046858), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (607148353045576459/1000000000000000000:ℚ) (4808733610054,4813951548889), powerIntervalFromScaled (368244279159209753/500000000000000000:ℚ) (6384017129685,6388262456193)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (561399637/1284873600:ℚ) (1686107272124,1700125902941)⟩,⟨powerIntervalFromScaled (350913670320436957/500000000000000000:ℚ) (5948059095216,5952638158668), powerIntervalFromScaled (381842034984338939/500000000000000000:ℚ) (6732874541119,6736820905560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143)⟩,⟨powerIntervalFromScaled (312028634510336957/500000000000000000:ℚ) (5006508237883,5011641566329), powerIntervalFromScaled (345218844222888939/500000000000000000:ℚ) (5806962451885,5811639558276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2197151755125,2212693042504)⟩,⟨powerIntervalFromScaled (325285313342286957/500000000000000000:ℚ) (5321681360431,5326656124182), powerIntervalFromScaled (358325889560088939/500000000000000000:ℚ) (6133313796911,6137756628581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1686107272124,1700125902941), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1966766015695,1981698435755)⟩,⟨powerIntervalFromScaled (706674553085086107/1000000000000000000:ℚ) (6008433423753,6012969014811), powerIntervalFromScaled (768404800728836511/1000000000000000000:ℚ) (6794030390430,6797921549636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451)⟩,⟨powerIntervalFromScaled (624821603415486107/1000000000000000000:ℚ) (5015508061572,5020637261081), powerIntervalFromScaled (690843065486836511/1000000000000000000:ℚ) (5811965781529,5816639497355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2197151755125,2212693042504), powerIntervalFromScaled (845802061/1606092000:ℚ) (2518960680363,2535166020418)⟩,⟨powerIntervalFromScaled (651327794618786107/1000000000000000000:ℚ) (5330771709510,5335741481752), powerIntervalFromScaled (717300352428736511/1000000000000000000:ℚ) (6141459972275,6145896621483)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1966766015695,1981698435755), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2270648700575,2286359927383)⟩,⟨powerIntervalFromScaled (353398368442125717/500000000000000000:ℚ) (6009957788314,6014492270096), powerIntervalFromScaled (768422779854614249/1000000000000000000:ℚ) (6794263641818,6798154588903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681)⟩,⟨powerIntervalFromScaled (310530701227225717/500000000000000000:ℚ) (4971282425545,4976431684117), powerIntervalFromScaled (686737236104514249/1000000000000000000:ℚ) (5761353455247,5766061174208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2518960680363,2535166020418), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2864398221342,2881103243965)⟩,⟨powerIntervalFromScaled (323661202613025717/500000000000000000:ℚ) (5282740230871,5287736116539), powerIntervalFromScaled (713203313387814249/1000000000000000000:ℚ) (6090058446967,6094533838076)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2270648700575,2286359927383), powerIntervalFromScaled (429021187/803046000:ℚ) (2597989439559,2614327541996)⟩,⟨powerIntervalFromScaled (87774427065249689/125000000000000000:ℚ) (5952636838515,5957212637440), powerIntervalFromScaled (190934946235886227/250000000000000000:ℚ) (6733595286731,6737541005329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530)⟩,⟨powerIntervalFromScaled (76597985046074689/125000000000000000:ℚ) (4874367117840,4879558289225), powerIntervalFromScaled (169532166717886227/250000000000000000:ℚ) (5655695044709,5660471620696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2864398221342,2881103243965), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515)⟩,⟨powerIntervalFromScaled (79819746433762189/125000000000000000:ℚ) (5178124021135,5183174538035), powerIntervalFromScaled (176091208216711227/250000000000000000:ℚ) (5979640545479,5984196981346)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2597989439559,2614327541996), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2949009801107,2965806674338)⟩,⟨powerIntervalFromScaled (43304673132305591/62500000000000000:ℚ) (5837062575697,5841719188295), powerIntervalFromScaled (9429510223349617/12500000000000000:ℚ) (6612612980098,6616665499404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3877446128389,3894569991676)⟩,⟨powerIntervalFromScaled (37499902398943091/62500000000000000:ℚ) (4725871969872,4731121805630), powerIntervalFromScaled (8312855832182117/12500000000000000:ℚ) (5496108518453,5500983538275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515), powerIntervalFromScaled (801675911/1284873600:ℚ) (3627000541854,3644149925675)⟩,⟨powerIntervalFromScaled (39065027811449341/62500000000000000:ℚ) (5018085807585,5023213820070), powerIntervalFromScaled (8634900407840867/12500000000000000:ℚ) (5811335837550,5816009980616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2949009801107,2965806674338), powerIntervalFromScaled (384895037/642436800:ℚ) (3323920186794,3340992248690)⟩,⟨powerIntervalFromScaled (678841719009011193/1000000000000000000:ℚ) (5664423104335,5669194102270), powerIntervalFromScaled (740294228788600251/1000000000000000000:ℚ) (6432478828019,6436684277454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3877446128389,3894569991676), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676)⟩,⟨powerIntervalFromScaled (582716819410411193/1000000000000000000:ℚ) (4527498130503,4532815515342), powerIntervalFromScaled (647450596060400251/1000000000000000000:ℚ) (5284275312798,5289270373854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (801675911/1284873600:ℚ) (3627000541854,3644149925675), powerIntervalFromScaled (527096249/803046000:ℚ) (4044561376282,4061626044102)⟩,⟨powerIntervalFromScaled (606778339467811193/1000000000000000000:ℚ) (4804434212716,4809653858889), powerIntervalFromScaled (672495154713900251/1000000000000000000:ℚ) (5586889417112,5591709265737)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3323920186794,3340992248690), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (154447857267425363/250000000000000000:ℚ) (4932924165189,4938090350056), powerIntervalFromScaled (738049924767850551/1000000000000000000:ℚ) (6403885568455,6408114611688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483)⟩,⟨powerIntervalFromScaled (128958915951850363/250000000000000000:ℚ) (3785915194641,3791366085358), powerIntervalFromScaled (641910145789350551/1000000000000000000:ℚ) (5218058355117,5223088383922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (4044561376282,4061626044102), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (134294759569050363/250000000000000000:ℚ) (4017967941893,4023398387393), powerIntervalFromScaled (665985805819050551/1000000000000000000:ℚ) (5507721475252,5512589560467)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (113127535704648207/500000000000000000:ℚ) (1129818686932,1133473825611), powerIntervalFromScaled (356534821438262769/500000000000000000:ℚ) (6088383733265,6092860375853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505)⟩,⟨powerIntervalFromScaled (55197092903948207/500000000000000000:ℚ) (394207424258,396100051434), powerIntervalFromScaled (305500950398112769/500000000000000000:ℚ) (4853582876885,4858782667171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505)⟩,⟨powerIntervalFromScaled (55197092903948207/500000000000000000:ℚ) (394207424258,396100051434), powerIntervalFromScaled (316188584618912769/500000000000000000:ℚ) (5104749063638,5109836034007)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4218517078093/10000000000000:ℚ) (2818388415604,2823680391512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2305051532597/5000000000000:ℚ) (3210451190203,3215858835091)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747), powerIntervalFromScaled (527096249/401523000:ℚ) (17902106067084,17950887324117)⟩,⟨powerIntervalFromScaled (10428843740424341/62500000000000000:ℚ) (722721813575,725539941608), powerIntervalFromScaled (610150675858950551/1000000000000000000:ℚ) (4843664544047,4848868400897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668)⟩,⟨powerIntervalFromScaled (17528994450880591/62500000000000000:ℚ) (1548372958112,1552657210278), powerIntervalFromScaled (717005145414050551/1000000000000000000:ℚ) (6137751702140,6142191167689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19614598415123,19676444026682)⟩,⟨powerIntervalFromScaled (19959924688330591/62500000000000000:ℚ) (1873412864806,1878066294930), powerIntervalFromScaled (782706346115450551/1000000000000000000:ℚ) (6980374026484,6984091981101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17902106067084,17950887324117), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506)⟩,⟨powerIntervalFromScaled (203335268821686957/500000000000000000:ℚ) (2670827537462,2676055603964), powerIntervalFromScaled (233440159887911227/250000000000000000:ℚ) (9043300204520,9044647368362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310)⟩,⟨powerIntervalFromScaled (256362292915786957/500000000000000000:ℚ) (3752459256381,3757911386613), powerIntervalFromScaled (257157505208011227/250000000000000000:ℚ) (10422241839850,10422881279975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19614598415123,19676444026682), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201)⟩,⟨powerIntervalFromScaled (288959886223636957/500000000000000000:ℚ) (4472915657148,4478249393541), powerIntervalFromScaled (281411598880286227/250000000000000000:ℚ) (11893505699441,11896565612537)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24065167368412,24164125214929)⟩,⟨powerIntervalFromScaled (733412604413676459/1000000000000000000:ℚ) (6344933092167,6349210182829), powerIntervalFromScaled (517319868973809753/500000000000000000:ℚ) (10511575914167,10512353934072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490)⟩,⟨powerIntervalFromScaled (827486098482476459/1000000000000000000:ℚ) (7574101662425,7577219570673), powerIntervalFromScaled (560898779601859753/500000000000000000:ℚ) (11833971879410,11836928358948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26063677745589,26180611694849)⟩,⟨powerIntervalFromScaled (923669855889676459/1000000000000000000:ℚ) (8900268571798,8901804645217), powerIntervalFromScaled (618144192969809753/500000000000000000:ℚ) (13644769483269,13651061396245)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24065167368412,24164125214929), powerIntervalFromScaled (252516587/160609200:ℚ) (26336115168935,26455556876100)⟩,⟨powerIntervalFromScaled (866375161815388077/1000000000000000000:ℚ) (8102082178879,8104608415726), powerIntervalFromScaled (1190560294138796429/1000000000000000000:ℚ) (12911734916896,12916630686957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253)⟩,⟨powerIntervalFromScaled (952765164828388077/1000000000000000000:ℚ) (9314642327540,9315621961633), powerIntervalFromScaled (1268843882054096429/1000000000000000000:ℚ) (14174411038469,14181748330340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26063677745589,26180611694849), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28431132594837,28570292997769)⟩,⟨powerIntervalFromScaled (1066226199533088077/1000000000000000000:ℚ) (10985062593364,10986593720730), powerIntervalFromScaled (1402033906305696429/1000000000000000000:ℚ) (16406588734955,16418643106013)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26336115168935,26455556876100), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27512571091162,27642992872204)⟩,⟨powerIntervalFromScaled (524038474219285397/500000000000000000:ℚ) (10712192393492,10713285717045), powerIntervalFromScaled (1226091701097156177/1000000000000000000:ℚ) (13480202596457,13486175864046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068)⟩,⟨powerIntervalFromScaled (562819674795235397/500000000000000000:ℚ) (11893396626323,11896456349511), powerIntervalFromScaled (1299498480083556177/1000000000000000000:ℚ) (14678941557965,14687302046413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28431132594837,28570292997769), powerIntervalFromScaled (10676873539/6424368000:ℚ) (29656049206383,29807079815418)⟩,⟨powerIntervalFromScaled (628789345514385397/500000000000000000:ℚ) (13990415016042,13997385754475), powerIntervalFromScaled (1442500395418556177/1000000000000000000:ℚ) (17105010898694,17118637056931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27512571091162,27642992872204), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28716453234344,28858356713285)⟩,⟨powerIntervalFromScaled (139724602648146327/125000000000000000:ℚ) (11772189067239,11775038676475), powerIntervalFromScaled (325556387496213739/250000000000000000:ℚ) (14724095861703,14732549193945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055)⟩,⟨powerIntervalFromScaled (148814124218358827/125000000000000000:ℚ) (12910983352795,12915877722579), powerIntervalFromScaled (342615123340463739/250000000000000000:ℚ) (15868116024521,15878988659140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (29656049206383,29807079815418), powerIntervalFromScaled (1360657997/803046000:ℚ) (30908526986757,31071941735273)⟩,⟨powerIntervalFromScaled (166518079088408827/125000000000000000:ℚ) (15222369284404,15231860669838), powerIntervalFromScaled (380896013045913739/250000000000000000:ℚ) (18531926372705,18548893828237)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28716453234344,28858356713285), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29947838552898,30101732366879)⟩,⟨powerIntervalFromScaled (1187710035848114197/1000000000000000000:ℚ) (12866471477447,12871283030989), powerIntervalFromScaled (275720898187992027/200000000000000000:ℚ) (16006462377854,16017636071494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592)⟩,⟨powerIntervalFromScaled (1255289953170514197/1000000000000000000:ℚ) (13953126108216,13960022997199), powerIntervalFromScaled (288274237742252027/200000000000000000:ℚ) (17085396550705,17098977980259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (30908526986757,31071941735273), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32188640626607,32364960283102)⟩,⟨powerIntervalFromScaled (1406917411089414197/1000000000000000000:ℚ) (16490383120470,16502623772067), powerIntervalFromScaled (320985456512452027/200000000000000000:ℚ) (19999355129741,20019929199818)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29947838552898,30101732366879), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31206802700776,31373202397908)⟩,⟨powerIntervalFromScaled (251561673814953547/200000000000000000:ℚ) (13994158754074,14001136915023), powerIntervalFromScaled (1455218876168243001/1000000000000000000:ℚ) (17326423810661,17340557190675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534)⟩,⟨powerIntervalFromScaled (263992147197613547/200000000000000000:ℚ) (15018823113807,15027887476362), powerIntervalFromScaled (1512219565730843001/1000000000000000000:ℚ) (18329754356524,18346238164738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32188640626607,32364960283102), powerIntervalFromScaled (226040897/128487360:ℚ) (33496463596693,33686215668507)⟩,⟨powerIntervalFromScaled (296377715289133547/200000000000000000:ℚ) (17793633590770,17808851014888), powerIntervalFromScaled (1686520203228143001/1000000000000000000:ℚ) (21506464042667,21530908975832)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31206802700776,31373202397908), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32493420078090,32672848018694)⟩,⟨powerIntervalFromScaled (1328084052295616793/1000000000000000000:ℚ) (15154435947637,15163784362067), powerIntervalFromScaled (30641192038630657/20000000000000000:ℚ) (18683162325496,18700493722574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782)⟩,⟨powerIntervalFromScaled (1384516333593216793/1000000000000000000:ℚ) (16107128466474,16118522340418), powerIntervalFromScaled (31659903948806657/20000000000000000:ℚ) (19600213648162,19619790350621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (33496463596693,33686215668507), powerIntervalFromScaled (11510435287/6424368000:ℚ) (34832068190179,35035786830314)⟩,⟨powerIntervalFromScaled (1557050141887316793/1000000000000000000:ℚ) (19131352222828,19149772801595), powerIntervalFromScaled (35367069661870657/20000000000000000:ℚ) (23052471432068,23081050392074)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32493420078090,32672848018694), powerIntervalFromScaled (22493621767/12848736000:ℚ) (33147121645875,33333261695944)⟩,⟨powerIntervalFromScaled (713981540681800657/500000000000000000:ℚ) (16853044403353,16866098533649), powerIntervalFromScaled (1542369315520358931/1000000000000000000:ℚ) (18867651857571,18885429682690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889)⟩,⟨powerIntervalFromScaled (739190764516000657/500000000000000000:ℚ) (17731970735124,17747044030577), powerIntervalFromScaled (1590159801014858931/1000000000000000000:ℚ) (19730321041851,19750221538232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (34832068190179,35035786830314), powerIntervalFromScaled (23229261011/12848736000:ℚ) (35510310875218,35721215158907)⟩,⟨powerIntervalFromScaled (830913946286250657/500000000000000000:ℚ) (21046709370206,21069956290631), powerIntervalFromScaled (1781164661816658931/1000000000000000000:ℚ) (23297569417817,23326818209434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (33147121645875,33333261695944), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33807763875209,34000749136284)⟩,⟨powerIntervalFromScaled (731949944290175307/500000000000000000:ℚ) (17478067565682,17492550768092), powerIntervalFromScaled (1580269272768041759/1000000000000000000:ℚ) (19550783359820,19570237382989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013)⟩,⟨powerIntervalFromScaled (755600446041125307/500000000000000000:ℚ) (18311666758047,18328107457147), powerIntervalFromScaled (1624839393240941759/1000000000000000000:ℚ) (20363939919202,20385435366601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (35510310875218,35721215158907), powerIntervalFromScaled (2929706431/1606092000:ℚ) (36195525562713,36413751479596)⟩,⟨powerIntervalFromScaled (850109405757325307/500000000000000000:ℚ) (21762879618287,21787999080605), powerIntervalFromScaled (1821569507099241759/1000000000000000000:ℚ) (24075942899865,24107344161216)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33807763875209,34000749136284), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34475355732718,34675320131497)⟩,⟨powerIntervalFromScaled (1499878349763466057/1000000000000000000:ℚ) (18111005596588,18126969837682), powerIntervalFromScaled (1618219665883236307/1000000000000000000:ℚ) (20242502761903,20263690226901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991)⟩,⟨powerIntervalFromScaled (1543988029038566057/1000000000000000000:ℚ) (18896670529339,18914518818714), powerIntervalFromScaled (1659494008632636307/1000000000000000000:ℚ) (21003417374441,21026552250561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (36195525562713,36413751479596), powerIntervalFromScaled (4729208377/2569747200:ℚ) (36887720975619,37113405321123)⟩,⟨powerIntervalFromScaled (1738654518513866057/1000000000000000000:ℚ) (22487460154974,22514509824963), powerIntervalFromScaled (1862028184845836307/1000000000000000000:ℚ) (24863442007228,24897059071633)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34475355732718,34675320131497), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35149906114514,35356984397261)⟩,⟨powerIntervalFromScaled (383974404836057193/250000000000000000:ℚ) (18751775354104,18769272466103), powerIntervalFromScaled (103513721700407273/62500000000000000:ℚ) (20942726018138,20965704042059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687)⟩,⟨powerIntervalFromScaled (394185487469757193/250000000000000000:ℚ) (19486879838463,19506175537252), powerIntervalFromScaled (105882658965569773/62500000000000000:ℚ) (21648648304864,21673466711056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (36887720975619,37113405321123), powerIntervalFromScaled (11927216161/6424368000:ℚ) (37586905770442,37820186140487)⟩,⟨powerIntervalFromScaled (444283535908582193/250000000000000000:ℚ) (23220370568894,23249407967020), powerIntervalFromScaled (118908732595569773/62500000000000000:ℚ) (25659985062893,25695881127046)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35149906114514,35356984397261), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35831423847393,36045751574421)⟩,⟨powerIntervalFromScaled (1571956872750312799/1000000000000000000:ℚ) (19400296179061,19419377859590), powerIntervalFromScaled (847133996359192407/500000000000000000:ℚ) (21651371496924,21676197069664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929)⟩,⟨powerIntervalFromScaled (1609461687073112799/1000000000000000000:ℚ) (20082194750427,20102977311097), powerIntervalFromScaled (864361959584592407/500000000000000000:ℚ) (22299529847433,22326075509187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (37586905770442,37820186140487), powerIntervalFromScaled (24062822759/12848736000:ℚ) (38293088538329,38534103324105)⟩,⟨powerIntervalFromScaled (1815656838343112799/1000000000000000000:ℚ) (23961532618784,23992615120175), powerIntervalFromScaled (971551583843392407/500000000000000000:ℚ) (26465492521008,26503730644639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35831423847393,36045751574421), powerIntervalFromScaled (367743343/200761500:ℚ) (36519917689982,36741631230236)⟩,⟨powerIntervalFromScaled (201006913195810593/125000000000000000:ℚ) (20056489757136,20077207569050), powerIntervalFromScaled (433091025271475489/250000000000000000:ℚ) (22368359850523,22395089834350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436)⟩,⟨powerIntervalFromScaled (205268286838823093/125000000000000000:ℚ) (20682517496790,20704826006009), powerIntervalFromScaled (440824270376475489/250000000000000000:ℚ) (22955961274308,22984277541808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (38293088538329,38534103324105), powerIntervalFromScaled (6067803299/3212184000:ℚ) (39006277806116,39255166188950)⟩,⟨powerIntervalFromScaled (231777721832510593/125000000000000000:ℚ) (24710870123502,24744054957961), powerIntervalFromScaled (495929399239325489/250000000000000000:ℚ) (27279886861543,27320529967134)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36519917689982,36741631230236), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37215396333878,37444632859590)⟩,⟨powerIntervalFromScaled (164419213274027287/100000000000000000:ℚ) (20720279991564,20742685362834), powerIntervalFromScaled (885253496381161971/500000000000000000:ℚ) (23093613894649,23122305023833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719)⟩,⟨powerIntervalFromScaled (167479484767847287/100000000000000000:ℚ) (21287752374330,21311625553880), powerIntervalFromScaled (898920499737611971/500000000000000000:ℚ) (23617843895535,23647973744262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (39006277806116,39255166188950), powerIntervalFromScaled (24479603633/12848736000:ℚ) (39726482037370,39983383983660)⟩,⟨powerIntervalFromScaled (189282814435367287/100000000000000000:ℚ) (25468308859831,25503653111901), powerIntervalFromScaled (1012191052584661971/500000000000000000:ℚ) (28103092492257,28146203364807)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37215396333878,37444632859590), powerIntervalFromScaled (9539263843/5139494400:ℚ) (37565757654381,37798807361996)⟩,⟨powerIntervalFromScaled (424284000066601047/250000000000000000:ℚ) (21705090330206,21730057377353), powerIntervalFromScaled (886549978359126601/500000000000000000:ℚ) (23143182954262,23172009371360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634)⟩,⟨powerIntervalFromScaled (431043963328851047/250000000000000000:ℚ) (22213627905412,22239943971010), powerIntervalFromScaled (899302959641026601/500000000000000000:ℚ) (23632567696370,23662738205453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (39726482037370,39983383983660), powerIntervalFromScaled (49167597703/25697472000:ℚ) (40089217392108,40350178851496)⟩,⟨powerIntervalFromScaled (487061142653901047/250000000000000000:ℚ) (26568153378477,26606692638655), powerIntervalFromScaled (1014118552834126601/500000000000000000:ℚ) (28181534802915,28224882715238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (37565757654381,37798807361996), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37917868404740,38154765886171)⟩,⟨powerIntervalFromScaled (107212669992668429/62500000000000000:ℚ) (22048222355125,22074097723034), powerIntervalFromScaled (1792032804996182663/1000000000000000000:ℚ) (23506138124994,23535959939202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956)⟩,⟨powerIntervalFromScaled (108789570540818429/62500000000000000:ℚ) (22524963874031,22552114405076), powerIntervalFromScaled (1815691660374682663/1000000000000000000:ℚ) (23962205919318,23993290294227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (40089217392108,40350178851496), powerIntervalFromScaled (2468799407/1284873600:ℚ) (40453709633390,40718765889621)⟩,⟨powerIntervalFromScaled (122984293353462179/62500000000000000:ℚ) (26958746471343,26998436838989), powerIntervalFromScaled (2048432805341182663/1000000000000000000:ℚ) (28593613012337,28638211472596)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37917868404740,38154765886171), powerIntervalFromScaled (48113100089/25697472000:ℚ) (38271729653037,38512509599142)⟩,⟨powerIntervalFromScaled (1733678766285476539/1000000000000000000:ℚ) (22393234608013,22420031282301), powerIntervalFromScaled (1810976705276607253/1000000000000000000:ℚ) (23871094695601,23901925801606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546)⟩,⟨powerIntervalFromScaled (1757081032483076539/1000000000000000000:ℚ) (22837493534109,22865488167815), powerIntervalFromScaled (1832769371917007253/1000000000000000000:ℚ) (24293134136204,24325142738726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (40453709633390,40718765889621), powerIntervalFromScaled (49584378577/25697472000:ℚ) (40819959801810,41089146235373)⟩,⟨powerIntervalFromScaled (1987262889150476539/1000000000000000000:ℚ) (27351347560013,27392203437885), powerIntervalFromScaled (2068640368899707253/1000000000000000000:ℚ) (29007828962581,29053693363848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (38271729653037,38512509599142), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38627342463364,38872039663626)⟩,⟨powerIntervalFromScaled (875982023568082757/500000000000000000:ℚ) (22740118296128,22767849245362), powerIntervalFromScaled (1829931556196642337/1000000000000000000:ℚ) (24238043782809,24269898059363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852)⟩,⟨powerIntervalFromScaled (886759727758582757/500000000000000000:ℚ) (23151205580854,23180053908814), powerIntervalFromScaled (1849838934119242337/1000000000000000000:ℚ) (24625340762498,24658283908204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (40819959801810,41089146235373), powerIntervalFromScaled (24896384507/12848736000:ℚ) (41187968934192,41461321022017)⟩,⟨powerIntervalFromScaled (1003393531006732757/500000000000000000:ℚ) (27745947996988,27787983769559), powerIntervalFromScaled (2088859692035742337/1000000000000000000:ℚ) (29424173901374,29471319619637)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38627342463364,38872039663626), powerIntervalFromScaled (48529880963/25697472000:ℚ) (38984707895859,39233357238070)⟩,⟨powerIntervalFromScaled (1770258471155619567/1000000000000000000:ℚ) (23088864739877,23117542915584), powerIntervalFromScaled (1848897257555656797/1000000000000000000:ℚ) (24606976615235,24639867925136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931)⟩,⟨powerIntervalFromScaled (1789948289609819567/1000000000000000000:ℚ) (23466088818150,23495800386407), powerIntervalFromScaled (1866900228441756797/1000000000000000000:ℚ) (24958814321697,24992702279980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (41187968934192,41461321022017), powerIntervalFromScaled (50001159451/25697472000:ℚ) (41557738063620,41835291378776)⟩,⟨powerIntervalFromScaled (2026321118238419567/1000000000000000000:ℚ) (28142539236609,28185769270073), powerIntervalFromScaled (2109090671626256797/1000000000000000000:ℚ) (29842639177500,29891081571654)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (38984707895859,39233357238070), powerIntervalFromScaled (243691357/128487360:ℚ) (39343827006731,39596463476680)⟩,⟨powerIntervalFromScaled (894280974052648461/500000000000000000:ℚ) (23439465370049,23469103706713), powerIntervalFromScaled (1867873710292800007/1000000000000000000:ℚ) (24977884530639,25011826720724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479)⟩,⟨powerIntervalFromScaled (903183713868848461/500000000000000000:ℚ) (23782132156260,23812716465368), powerIntervalFromScaled (1883953137572700007/1000000000000000000:ℚ) (25293543443062,25328386437190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (41557738063620,41835291378776), powerIntervalFromScaled (784524217/401523000:ℚ) (41929268219466,42211058430866)⟩,⟨powerIntervalFromScaled (1022932482440698461/500000000000000000:ℚ) (28541112832749,28585551475037), powerIntervalFromScaled (2129333205711400007/1000000000000000000:ℚ) (30263216238524,30312970650369)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39343827006731,39596463476680), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39704700848301,39961359529459)⟩,⟨powerIntervalFromScaled (903437194383206533/500000000000000000:ℚ) (23791911725077,23822523140152), powerIntervalFromScaled (23585760205829137/12500000000000000:ℚ) (25350758973304,25385765874440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852)⟩,⟨powerIntervalFromScaled (911388381989256533/500000000000000000:ℚ) (24099324609568,24130791114662), powerIntervalFromScaled (23762469317570387/12500000000000000:ℚ) (25629516859414,25665325066578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (41929268219466,42211058430866), powerIntervalFromScaled (2016717613/1027898880:ℚ) (42302560427418,42588623299519)⟩,⟨powerIntervalFromScaled (1032709255019956533/500000000000000000:ℚ) (28941660436560,28987322017349), powerIntervalFromScaled (26869839918404137/12500000000000000:ℚ) (30685896628580,30736978382816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39704700848301,39961359529459), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40067330469023,40328046542236)⟩,⟨powerIntervalFromScaled (1825195704923291253/1000000000000000000:ℚ) (24146195448484,24177792842400), powerIntervalFromScaled (1905858479232724009/1000000000000000000:ℚ) (25725591491488,25761676918562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093)⟩,⟨powerIntervalFromScaled (1839176193493091253/1000000000000000000:ℚ) (24417655294447,24450013405306), powerIntervalFromScaled (1918033337018424009/1000000000000000000:ℚ) (25966723405024,26003506956384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (42302560427418,42588623299519), powerIntervalFromScaled (25313165381/12848736000:ℚ) (42677615709512,42967987102023)⟩,⟨powerIntervalFromScaled (2084981662834991253/1000000000000000000:ℚ) (29344173794318,29391072625048), powerIntervalFromScaled (2169852535211424009/1000000000000000000:ℚ) (31110671986266,31163096390490)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40067330469023,40328046542236), powerIntervalFromScaled (49363442711/25697472000:ℚ) (40431716913523,40696525656702)⟩,⟨powerIntervalFromScaled (1843525809343472549/1000000000000000000:ℚ) (24502308286337,24534904542505), powerIntervalFromScaled (962433301413575611/500000000000000000:ℚ) (26102373734976,26139551486893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956)⟩,⟨powerIntervalFromScaled (1855565612505172549/1000000000000000000:ℚ) (24737113427144,24770372508261), powerIntervalFromScaled (967530199326275611/500000000000000000:ℚ) (26305152013547,26342920994288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (42677615709512,42967987102023), powerIntervalFromScaled (50834721199/25697472000:ℚ) (43054435084155,43349150951745)⟩,⟨powerIntervalFromScaled (2104554333392372549/1000000000000000000:ℚ) (29748644745321,29796795119209), powerIntervalFromScaled (1095064566165725611/500000000000000000:ℚ) (31537534042569,31591316387271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (40431716913523,40696525656702), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40797861222622,41066798010442)⟩,⟨powerIntervalFromScaled (58183269242527073/31250000000000000:ℚ) (24860242084833,24893850069658), powerIntervalFromScaled (77755403701751611/40000000000000000:ℚ) (26481097452708,26519381312378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933)⟩,⟨powerIntervalFromScaled (58498278696358323/31250000000000000:ℚ) (25057688321759,25091857692409), powerIntervalFromScaled (78083144707715611/40000000000000000:ℚ) (26644791716040,26683556165419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (43054435084155,43349150951745), powerIntervalFromScaled (12760777909/6424368000:ℚ) (43433019566156,43732115958164)⟩,⟨powerIntervalFromScaled (66379263525752073/31250000000000000:ℚ) (30155065219851,30204481411902), powerIntervalFromScaled (88416675492639611/40000000000000000:ℚ) (31966474618872,32021630177438)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40797861222622,41066798010442), powerIntervalFromScaled (9956044717/5139494400:ℚ) (41165764433371,41438864736964)⟩,⟨powerIntervalFromScaled (188021203885797743/100000000000000000:ℚ) (25219988787951,25254621350838), powerIntervalFromScaled (196291385471639619/100000000000000000:ℚ) (26861754490474,26901158224811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273)⟩,⟨powerIntervalFromScaled (188831400912337743/100000000000000000:ℚ) (25379369388273,25414458322582), powerIntervalFromScaled (196908788264729619/100000000000000000:ℚ) (26985631639008,27025401550407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (43433019566156,43732115958164), powerIntervalFromScaled (51251502073/25697472000:ℚ) (43813370166753,44116883226898)⟩,⟨powerIntervalFromScaled (214372787321137743/100000000000000000:ℚ) (30563427237212,30614123504239), powerIntervalFromScaled (223071570370979619/100000000000000000:ℚ) (32397485625012,32454029653719)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (41165764433371,41438864736964), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41535427579078,41812726965734)⟩,⟨powerIntervalFromScaled (1898567994249333199/1000000000000000000:ℚ) (25581540435184,25617210408554), powerIntervalFromScaled (990976398350243997/500000000000000000:ℚ) (27244336788711,27284874148628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009)⟩,⟨powerIntervalFromScaled (1904672784329533199/1000000000000000000:ℚ) (25702146130649,25738163857660), powerIntervalFromScaled (993044041563993997/500000000000000000:ℚ) (27327661002545,27368446323524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (43813370166753,44116883226898), powerIntervalFromScaled (5145989251/2569747200:ℚ) (44195487893640,44503453859739)⟩,⟨powerIntervalFromScaled (2163328567587533199/1000000000000000000:ℚ) (30973722903818,31025713484455), powerIntervalFromScaled (1125512743050493997/500000000000000000:ℚ) (32830559057425,32888506795444)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41535427579078,41812726965734), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41906851689338,42188385822207)⟩,⟨powerIntervalFromScaled (383386479692957459/200000000000000000:ℚ) (25944889159350,25981609358643), powerIntervalFromScaled (2001001826854797071/1000000000000000000:ℚ) (27628836380348,27670521100754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980)⟩,⟨powerIntervalFromScaled (384204228839637459/200000000000000000:ℚ) (26026008144967,26062963848713), powerIntervalFromScaled (2003079109832097071/1000000000000000000:ℚ) (27670869118503,27712679750852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (44195487893640,44503453859739), powerIntervalFromScaled (51668282947/25697472000:ℚ) (44579373750992,44891828954673)⟩,⟨powerIntervalFromScaled (436587685984197459/200000000000000000:ℚ) (31385944411346,31439243526064), powerIntervalFromScaled (2271346140101397071/1000000000000000000:ℚ) (33265686997295,33325053666691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41906851689338,42188385822207), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (967652584466787231/500000000000000000:ℚ) (26310027184465,26347810408159), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (968679495000537231/500000000000000000:ℚ) (26350945117647,26388847937220), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (44579373750992,44891828954673), powerIntervalFromScaled (6484584173/3212184000:ℚ) (44965028739494,45282009605916)⟩,⟨powerIntervalFromScaled (1101278687549487231/500000000000000000:ℚ) (31800084034935,31854705886062), powerIntervalFromScaled (1145838786164934371/500000000000000000:ℚ) (33702861608820,33763662414553)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T1Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T1Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (739617643/2141456000:ℚ) (1017046781537,1027916763627)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (21344188101,21963502347), powerIntervalFromScaled (51813019/171316480:ℚ) (764496452899,773693729655)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10360407625040657/20000000000000000:ℚ) (3809465681580,3814915436913)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1017046781537,1027916763627), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1890544135915,1905248082234)⟩,⟨powerIntervalFromScaled (65575941112313547/200000000000000000:ℚ) (1947210567998,1951935593928), powerIntervalFromScaled (615467735723056177/1000000000000000000:ℚ) (4905723773036,4910901693165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242)⟩,⟨powerIntervalFromScaled (80163568892153547/200000000000000000:ℚ) (2614618234084,2619818813436), powerIntervalFromScaled (668484881818656177/1000000000000000000:ℚ) (5538073151321,5542922941237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (764496452899,773693729655), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1588949525601,1602602694676)⟩,⟨powerIntervalFromScaled (71628848863473547/200000000000000000:ℚ) (2216531219946,2221483445460), powerIntervalFromScaled (640722768586856177/1000000000000000000:ℚ) (5203901999159,5208939342756)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1890544135915,1905248082234), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2436541723295,2452596291658)⟩,⟨powerIntervalFromScaled (469978795808388077/1000000000000000000:ℚ) (3302507466536,3307931643825), powerIntervalFromScaled (611330192937296429/1000000000000000000:ℚ) (4857409809024,4862608022223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852)⟩,⟨powerIntervalFromScaled (551698340088988077/1000000000000000000:ℚ) (4178318352638,4183722999176), powerIntervalFromScaled (683968259420596429/1000000000000000000:ℚ) (5727300134185,5732030361327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1588949525601,1602602694676), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2122766903550,2138124523711)⟩,⟨powerIntervalFromScaled (501425972603088077/1000000000000000000:ℚ) (3631755117266,3637208017923), powerIntervalFromScaled (641489653968696429/1000000000000000000:ℚ) (5213043693460,5218076319924)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2436541723295,2452596291658), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2737450283671,2753995553284)⟩,⟨powerIntervalFromScaled (523096425293676459/1000000000000000000:ℚ) (3864362847208,3869809120963), powerIntervalFromScaled (297289946975879293/500000000000000000:ℚ) (4663381825956,4668654295830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1880920742969,1895594835757)⟩,⟨powerIntervalFromScaled (608936497046376459/1000000000000000000:ℚ) (4829528319198,4834737919979), powerIntervalFromScaled (338035944715779293/500000000000000000:ℚ) (5630543247811,5635335786542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2122766903550,2138124523711), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2420839541513,2436863925281)⟩,⟨powerIntervalFromScaled (554809588093976459/1000000000000000000:ℚ) (4212937920392,4218335788471), powerIntervalFromScaled (312978687963129293/500000000000000000:ℚ) (5028890969001,5034013984503)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2737450283671,2753995553284), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046)⟩,⟨powerIntervalFromScaled (528990517224459007/1000000000000000000:ℚ) (3928420127032,3933860879076), powerIntervalFromScaled (299931094043809753/500000000000000000:ℚ) (4724297399355,4729547820522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1880920742969,1895594835757), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353)⟩,⟨powerIntervalFromScaled (618763268793759007/1000000000000000000:ℚ) (4944314398767,4949475603426), powerIntervalFromScaled (342757571078909753/500000000000000000:ℚ) (5746316021644,5751033716718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2420839541513,2436863925281), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2739947747733,2756496420504)⟩,⟨powerIntervalFromScaled (560747747578659007/1000000000000000000:ℚ) (4279265091437,4284648798850), powerIntervalFromScaled (315761631151709753/500000000000000000:ℚ) (5094638216152,5099730087792)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3395849029080,3412950659749)⟩,⟨powerIntervalFromScaled (265272432480036957/500000000000000000:ℚ) (3945368655482,3950807686709), powerIntervalFromScaled (300404699989188939/500000000000000000:ℚ) (4735247268028,4740493602076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143)⟩,⟨powerIntervalFromScaled (312028634510336957/500000000000000000:ℚ) (5006508237883,5011641566329), powerIntervalFromScaled (345218844222888939/500000000000000000:ℚ) (5806962451885,5811639558276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2739947747733,2756496420504), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3080274120227,3097191232017)⟩,⟨powerIntervalFromScaled (281060403866636957/500000000000000000:ℚ) (4294648599264,4300028803964), powerIntervalFromScaled (316265855320388939/500000000000000000:ℚ) (5106579622663,5111665702490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3395849029080,3412950659749), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3753624325767,3770770523679)⟩,⟨powerIntervalFromScaled (527767344292686107/1000000000000000000:ℚ) (3915099060762,3920541089329), powerIntervalFromScaled (597430625033236511/1000000000000000000:ℚ) (4696225270690,4701485998111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451)⟩,⟨powerIntervalFromScaled (624821603415486107/1000000000000000000:ℚ) (5015508061572,5020637261081), powerIntervalFromScaled (690843065486836511/1000000000000000000:ℚ) (5811965781529,5816639497355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3080274120227,3097191232017), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3441992759825,3459109617202)⟩,⟨powerIntervalFromScaled (558933434940386107/1000000000000000000:ℚ) (4258964858103,4264353062338), powerIntervalFromScaled (628988115918536511/1000000000000000000:ℚ) (5064657976981,5069764206778)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3753624325767,3770770523679), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4130630712860,4147652282267)⟩,⟨powerIntervalFromScaled (260333750697925717/500000000000000000:ℚ) (3838062945920,3843511032769), powerIntervalFromScaled (589736948847414249/1000000000000000000:ℚ) (4607754562654,4613046138215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681)⟩,⟨powerIntervalFromScaled (310530701227225717/500000000000000000:ℚ) (4971282425545,4976431684117), powerIntervalFromScaled (686737236104514249/1000000000000000000:ℚ) (5761353455247,5766061174208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3441992759825,3459109617202), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3825270086688,3842405637528)⟩,⟨powerIntervalFromScaled (275596082934875717/500000000000000000:ℚ) (4172694646451,4178100354086), powerIntervalFromScaled (620900105441614249/1000000000000000000:ℚ) (4969388121263,4974538226045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4130630712860,4147652282267), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4526997068516,4543715137333)⟩,⟨powerIntervalFromScaled (63657082123537189/125000000000000000:ℚ) (3715277474012,3720730463249), powerIntervalFromScaled (144435395928761227/250000000000000000:ℚ) (4470892228105,4476226551781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530)⟩,⟨powerIntervalFromScaled (76597985046074689/125000000000000000:ℚ) (4874367117840,4879558289225), powerIntervalFromScaled (169532166717886227/250000000000000000:ℚ) (5655695044709,5660471620696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3825270086688,3842405637528), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4230265541851,4247226819204)⟩,⟨powerIntervalFromScaled (67363186100149689/125000000000000000:ℚ) (4036929902171,4042357783767), powerIntervalFromScaled (152069411583061227/250000000000000000:ℚ) (4821863078708,4827075768478)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4526997068516,4543715137333), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5378302118325,5393839352400)⟩,⟨powerIntervalFromScaled (28129468894418091/62500000000000000:ℚ) (3099299395006,3104681855165), powerIntervalFromScaled (582495502047700251/1000000000000000000:ℚ) (4524975268220,4530293430416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676)⟩,⟨powerIntervalFromScaled (34951957067693091/62500000000000000:ℚ) (4262295688724,4267683164936), powerIntervalFromScaled (686063913650000251/1000000000000000000:ℚ) (5753066912427,5757780136032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4230265541851,4247226819204), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5106017272249,5122005452016)⟩,⟨powerIntervalFromScaled (29828430771818091/62500000000000000:ℚ) (3377798577136,3383233444750), powerIntervalFromScaled (612168654714200251/1000000000000000000:ℚ) (4867188194604,4872382357840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5378302118325,5393839352400), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144)⟩,⟨powerIntervalFromScaled (100477897335325363/250000000000000000:ℚ) (2625093614771,2630299451365), powerIntervalFromScaled (532611731614750551/1000000000000000000:ℚ) (3967941623126,3973378195102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483)⟩,⟨powerIntervalFromScaled (128958915951850363/250000000000000000:ℚ) (3785915194641,3791366085358), powerIntervalFromScaled (641910145789350551/1000000000000000000:ℚ) (5218058355117,5223088383922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5106017272249,5122005452016), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6070405133568,6084515003640)⟩,⟨powerIntervalFromScaled (106415393347925363/250000000000000000:ℚ) (2855815030266,2861121371302), powerIntervalFromScaled (559840216222350551/1000000000000000000:ℚ) (4269106935726,4274492911200)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (248420855489962769/500000000000000000:ℚ) (3583140731400,3588592274585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505)⟩,⟨powerIntervalFromScaled (55197092903948207/500000000000000000:ℚ) (394207424258,396100051434), powerIntervalFromScaled (305500950398112769/500000000000000000:ℚ) (4853582876885,4858782667171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6070405133568,6084515003640), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (260324743321712769/500000000000000000:ℚ) (3837868099566,3843316198854)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16646192766721,16685879442261)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5408979442261/10000000000000:ℚ) (4058848756107,4064273509656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4218517078093/10000000000000:ℚ) (2818388415604,2823680391512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17050619603594,17093187771120)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72703597139/125000000000:ℚ) (4515099525888,4520420710998)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16646192766721,16685879442261), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20055760563649,20121088374988)⟩,⟨powerIntervalFromScaled (24918419638924341/62500000000000000:ℚ) (2594322002106,2599512218234), powerIntervalFromScaled (827170780946050551/1000000000000000000:ℚ) (7569867224674,7572989662941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668)⟩,⟨powerIntervalFromScaled (17528994450880591/62500000000000000:ℚ) (1548372958112,1552657210278), powerIntervalFromScaled (717005145414050551/1000000000000000000:ℚ) (6137751702140,6142191167689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17050619603594,17093187771120), powerIntervalFromScaled (12041662493/8565824000:ℚ) (20727314158730,20798030127746)⟩,⟨powerIntervalFromScaled (27446087369380591/62500000000000000:ℚ) (2989449879773,2994801647007), powerIntervalFromScaled (894864956221850551/1000000000000000000:ℚ) (8495995568321,8498047013694)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20055760563649,20121088374988), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21887877161223,21968144641194)⟩,⟨powerIntervalFromScaled (342814392993725717/500000000000000000:ℚ) (5747713840872,5752430611061), powerIntervalFromScaled (233059779780111227/250000000000000000:ℚ) (9021686976926,9023062902471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20855085865515,20926838709377)⟩,⟨powerIntervalFromScaled (288158692259575717/500000000000000000:ℚ) (4454730162473,4460069128326), powerIntervalFromScaled (207027131484686227/250000000000000000:ℚ) (7582462530072,7585571483544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (20727314158730,20798030127746), powerIntervalFromScaled (75400312139/51394944000:ℚ) (22709568253307,22796774593661)⟩,⟨powerIntervalFromScaled (376392072747775717/500000000000000000:ℚ) (6592343663659,6596413757524), powerIntervalFromScaled (253775528591786227/250000000000000000:ℚ) (10222038559666,10222371580330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21887877161223,21968144641194), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201)⟩,⟨powerIntervalFromScaled (402623823528636957/500000000000000000:ℚ) (7277316616383,7280743430717), powerIntervalFromScaled (1071857268461336511/1000000000000000000:ℚ) (11070166344051,11071836087534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20855085865515,20926838709377), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310)⟩,⟨powerIntervalFromScaled (350984258743236957/500000000000000000:ℚ) (5949814772746,5954392584788), powerIntervalFromScaled (974840893772236511/1000000000000000000:ℚ) (9633022823923,9633556329513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (22709568253307,22796774593661), powerIntervalFromScaled (1963766233/1284873600:ℚ) (24788535977716,24893913245704)⟩,⟨powerIntervalFromScaled (443708378132836957/500000000000000000:ℚ) (8392439075473,8394618009893), powerIntervalFromScaled (1171026852511636511/1000000000000000000:ℚ) (12602549555108,12606874799060)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25809216751735,25923820541017)⟩,⟨powerIntervalFromScaled (923669855889676459/1000000000000000000:ℚ) (8900268571798,8901804645217), powerIntervalFromScaled (605304635278209753/500000000000000000:ℚ) (13231543373216,13237040846947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490)⟩,⟨powerIntervalFromScaled (827486098482476459/1000000000000000000:ℚ) (7574101662425,7577219570673), powerIntervalFromScaled (560898779601859753/500000000000000000:ℚ) (11833971879410,11836928358948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (24788535977716,24893913245704), powerIntervalFromScaled (27233662167/17131648000:ℚ) (26964773275420,27090052210524)⟩,⟨powerIntervalFromScaled (1021969578393676459/1000000000000000000:ℚ) (10323518031406,10324005649642), powerIntervalFromScaled (663616218753559753/500000000000000000:ℚ) (15140200709823,15149519222388)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25809216751735,25923820541017), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26843454991771,26967602026839)⟩,⟨powerIntervalFromScaled (16932150227294859/15625000000000000:ℚ) (11249182554492,11251147042065), powerIntervalFromScaled (1241764809212696429/1000000000000000000:ℚ) (13733416133518,13739880914907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26008206177807,26124631158142)⟩,⟨powerIntervalFromScaled (31113833725861593/31250000000000000:ℚ) (9936130620235,9936224925202), powerIntervalFromScaled (1157467722342996429/1000000000000000000:ℚ) (12389332457584,12393270812906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (26964773275420,27090052210524), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28089536550890,28225430625092)⟩,⟨powerIntervalFromScaled (37475414591105343/31250000000000000:ℚ) (13049456855837,13054610316370), powerIntervalFromScaled (1367547669037996429/1000000000000000000:ℚ) (15818727001824,15829492593275)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26843454991771,26967602026839), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27899367212652,28033451371315)⟩,⟨powerIntervalFromScaled (1144203924151288077/1000000000000000000:ℚ) (12181880415619,12185447576663), powerIntervalFromScaled (261600528366352601/200000000000000000:ℚ) (14819897132216,14828548126636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26008206177807,26124631158142), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253)⟩,⟨powerIntervalFromScaled (1060679042754888077/1000000000000000000:ℚ) (10901431176132,10902827039851), powerIntervalFromScaled (245699356045112601/200000000000000000:ℚ) (13518961629401,13525009677334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28089536550890,28225430625092), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29238817225376,29385777282610)⟩,⟨powerIntervalFromScaled (1268812080063188077/1000000000000000000:ℚ) (14173890538504,14181226788417), powerIntervalFromScaled (288647046592252601/200000000000000000:ℚ) (17117778881449,17131434173846)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27899367212652,28033451371315), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28977008192348,29121428337056)⟩,⟨powerIntervalFromScaled (602201076405135397/500000000000000000:ℚ) (13132266073564,13137575519227), powerIntervalFromScaled (1373935247582356177/1000000000000000000:ℚ) (15927096859892,15938097625829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068)⟩,⟨powerIntervalFromScaled (562819674795235397/500000000000000000:ℚ) (11893396626323,11896456349511), powerIntervalFromScaled (1299498480083556177/1000000000000000000:ℚ) (14678941557965,14687302046413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29238817225376,29385777282610), powerIntervalFromScaled (11523532303/6852659200:ℚ) (30412679704704,30571162464802)⟩,⟨powerIntervalFromScaled (669173577041335397/500000000000000000:ℚ) (15326323198997,15336034235362), powerIntervalFromScaled (1518908660356956177/1000000000000000000:ℚ) (18448666826047,18465434704122)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28977008192348,29121428337056), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29523993855679,29673733106566)⟩,⟨powerIntervalFromScaled (5033285281088601/3906250000000000:ℚ) (14497625135934,14505614897170), powerIntervalFromScaled (345940797328238739/250000000000000000:ℚ) (16094292890394,16105658637777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068), powerIntervalFromScaled (337086078367/205579776000:ℚ) (28812922826824,28955756797773)⟩,⟨powerIntervalFromScaled (37962296700055683/31250000000000000:ℚ) (13298600082934,13304225186912), powerIntervalFromScaled (327991389608413739/250000000000000000:ℚ) (14885727960966,14894515314994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (30412679704704,30571162464802), powerIntervalFromScaled (348856306271/205579776000:ℚ) (31008848968076,31173266163753)⟩,⟨powerIntervalFromScaled (11188188931205327/7812500000000000:ℚ) (16924421630201,16937637239943), powerIntervalFromScaled (383429123757913739/250000000000000000:ℚ) (18712773150162,18730176017741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29523993855679,29673733106566), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30076431873397,30231591785746)⟩,⟨powerIntervalFromScaled (164867387204608827/125000000000000000:ℚ) (15001795022077,15010823846236), powerIntervalFromScaled (1415890391793496409/1000000000000000000:ℚ) (16644700168816,16657285531659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (28812922826824,28955756797773), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055)⟩,⟨powerIntervalFromScaled (155978999343921327/125000000000000000:ℚ) (13831837947791,13838495656095), powerIntervalFromScaled (1346801827924396409/1000000000000000000:ℚ) (15468384243082,15478397142981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348856306271/205579776000:ℚ) (31008848968076,31173266163753), powerIntervalFromScaled (88001660863/51394944000:ℚ) (31611187374438,31781655352897)⟩,⟨powerIntervalFromScaled (183428076109571327/125000000000000000:ℚ) (17539758563923,17554384640205), powerIntervalFromScaled (1570896748508596409/1000000000000000000:ℚ) (19381130312240,19400164696001)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30076431873397,30231591785746), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30634328862227,30795011596302)⟩,⟨powerIntervalFromScaled (1349265068795588487/1000000000000000000:ℚ) (15509851456610,15519952836117), powerIntervalFromScaled (289586482776452027/200000000000000000:ℚ) (17199464964063,17213306983536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055), powerIntervalFromScaled (343386752729/205579776000:ℚ) (29977729560096,30131917441588)⟩,⟨powerIntervalFromScaled (1280847122212688487/1000000000000000000:ℚ) (14371299477721,14379032938075), powerIntervalFromScaled (276324599682172027/200000000000000000:ℚ) (16057836098082,16069122040843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (31611187374438,31781655352897), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32219702693202,32396338513977)⟩,⟨powerIntervalFromScaled (1502740618899688487/1000000000000000000:ℚ) (18161665192467,18177749411243), powerIntervalFromScaled (321613021129952027/200000000000000000:ℚ) (20056668840985,20077387103828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30634328862227,30795011596302), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31197691389990,31363999707182)⟩,⟨powerIntervalFromScaled (1379497598636414197/1000000000000000000:ℚ) (16021657248703,16032864116914), powerIntervalFromScaled (1479887757036036551/1000000000000000000:ℚ) (17758445746779,17773580885031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (29977729560096,30131917441588), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592)⟩,⟨powerIntervalFromScaled (1313837668423314197/1000000000000000000:ℚ) (14916859110533,14925711099341), powerIntervalFromScaled (1416427720777036551/1000000000000000000:ℚ) (16653955607910,16666561713235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32219702693202,32396338513977), powerIntervalFromScaled (179153658907/102789888000:ℚ) (32834402634206,33017324064455)⟩,⟨powerIntervalFromScaled (1538034981733914197/1000000000000000000:ℚ) (18790020020229,18807609663285), powerIntervalFromScaled (1645220192763336551/1000000000000000000:ℚ) (20739264386452,20761718492000)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31197691389990,31363999707182), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31766525976380,31938563235413)⟩,⟨powerIntervalFromScaled (704817686750372017/500000000000000000:ℚ) (16537078368407,16549423101560), powerIntervalFromScaled (1511754959918743001/1000000000000000000:ℚ) (18321504099259,18337968240912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31167158268614,31333160451990)⟩,⟨powerIntervalFromScaled (673401228352422017/500000000000000000:ℚ) (15468394823733,15478407746188), powerIntervalFromScaled (1451214681576443001/1000000000000000000:ℚ) (17256618293698,17270591303721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (32834402634206,33017324064455), powerIntervalFromScaled (72291530999/41115955200:ℚ) (33455294848697,33644620358564)⟩,⟨powerIntervalFromScaled (786653248961172017/500000000000000000:ℚ) (19424704600255,19443846555682), powerIntervalFromScaled (1682360672233843001/1000000000000000000:ℚ) (21428795591526,21453037104140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31766525976380,31938563235413), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32340839093718,32518709246908)⟩,⟨powerIntervalFromScaled (287935422284593547/200000000000000000:ℚ) (17055983789764,17069498209031), powerIntervalFromScaled (1543532596755066521/1000000000000000000:ℚ) (18888504565089,18906333018851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31167158268614,31333160451990), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534)⟩,⟨powerIntervalFromScaled (275948068129273547/200000000000000000:ℚ) (16025787926275,16037003816593), powerIntervalFromScaled (1485982601417666521/1000000000000000000:ℚ) (17865702919584,17881089198727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (33455294848697,33644620358564), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34082386930283,34278235688334)⟩,⟨powerIntervalFromScaled (321710799730933547/200000000000000000:ℚ) (20065603372736,20086344135493), powerIntervalFromScaled (1719485240897666521/1000000000000000000:ℚ) (22125143937402,22151224022308)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32340839093718,32518709246908), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32630052111324,32810877878197)⟩,⟨powerIntervalFromScaled (5933783008078921/4000000000000000:ℚ) (17821034493236,17836316065325), powerIntervalFromScaled (30917251757636657/20000000000000000:ℚ) (18930293424984,18948223441636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534), powerIntervalFromScaled (9451011543/5482127360:ℚ) (32075425761107,32250594262336)⟩,⟨powerIntervalFromScaled (5705897576092521/4000000000000000:ℚ) (16827308960332,16840304978490), powerIntervalFromScaled (29796684525914657/20000000000000000:ℚ) (17933589517788,17949135247432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34082386930283,34278235688334), powerIntervalFromScaled (732366321533/411159552000:ℚ) (34398260278708,34597415566087)⟩,⟨powerIntervalFromScaled (6630402142704921/4000000000000000:ℚ) (20968315509029,20991359635193), powerIntervalFromScaled (34490327133416657/20000000000000000:ℚ) (22220055542809,22246388770926)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32630052111324,32810877878197), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32920637167696,33104444757260)⟩,⟨powerIntervalFromScaled (299708572506882991/200000000000000000:ℚ) (18087384045643,18103292415551), powerIntervalFromScaled (312306296108672889/200000000000000000:ℚ) (19212078210195,19230696637744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/5482127360:ℚ) (32075425761107,32250594262336), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32381271711043,32559554333904)⟩,⟨powerIntervalFromScaled (288616045502542991/200000000000000000:ℚ) (17115085372022,17128734517153), powerIntervalFromScaled (301408487641552889/200000000000000000:ℚ) (18237887971451,18254153105210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (732366321533/411159552000:ℚ) (34398260278708,34597415566087), powerIntervalFromScaled (367758329357/205579776000:ℚ) (34715686415865,34918178284585)⟩,⟨powerIntervalFromScaled (335072735854562991/200000000000000000:ℚ) (21298346333570,21322247130984), powerIntervalFromScaled (348580966655172889/200000000000000000:ℚ) (22568047532730,22595314045935)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32920637167696,33104444757260), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33212595058879,33399410753312)⟩,⟨powerIntervalFromScaled (60544616988739411/40000000000000000:ℚ) (18354548472881,18371091417321), powerIntervalFromScaled (788588519956385851/500000000000000000:ℚ) (19494758651260,19514073853405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32381271711043,32559554333904), powerIntervalFromScaled (715126540087/411159552000:ℚ) (32688664323501,32870090556333)⟩,⟨powerIntervalFromScaled (58387155162127411/40000000000000000:ℚ) (17404280711513,17418593451843), powerIntervalFromScaled (762122510107435851/500000000000000000:ℚ) (18543706514191,18560702252309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (34715686415865,34918178284585), powerIntervalFromScaled (49244466393/27410636800:ℚ) (35034666275155,35240524863279)⟩,⟨powerIntervalFromScaled (67724813981415411/40000000000000000:ℚ) (21629887560747,21654656608664), powerIntervalFromScaled (880644225454735851/500000000000000000:ℚ) (22917658778583,22945870957078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33212595058879,33399410753312), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33505926578090,33695776732516)⟩,⟨powerIntervalFromScaled (1528663288105916793/1000000000000000000:ℚ) (18622512355583,18639697582155), powerIntervalFromScaled (1592799101260943433/1000000000000000000:ℚ) (19778318896527,19798339166188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (32688664323501,32870090556333), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782)⟩,⟨powerIntervalFromScaled (1476270214568116793/1000000000000000000:ℚ) (17694881216627,17709867973796), powerIntervalFromScaled (1541441825387543433/1000000000000000000:ℚ) (18851031126445,18868768622351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49244466393/27410636800:ℚ) (35034666275155,35240524863279), powerIntervalFromScaled (185454333269/102789888000:ℚ) (35355200786546,35564456317912)⟩,⟨powerIntervalFromScaled (1710870409733516793/1000000000000000000:ℚ) (21962925672342,21988574500770), powerIntervalFromScaled (1779667059800543433/1000000000000000000:ℚ) (23268875482597,23298045657155)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33505926578090,33695776732516), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33800632515742,33993543558011)⟩,⟨powerIntervalFromScaled (308737260787583927/200000000000000000:ℚ) (18891260431008,18909095578345), powerIntervalFromScaled (1608397501727058931/1000000000000000000:ℚ) (20062743250055,20083476809494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782), powerIntervalFromScaled (721427214449/411159552000:ℚ) (33308093357541,33495895626505)⟩,⟨powerIntervalFromScaled (298570820321263927/200000000000000000:ℚ) (17986873292590,18002544441691), powerIntervalFromScaled (1558632708576458931/1000000000000000000:ℚ) (19159847954080,19178338314403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (35355200786546,35564456317912), powerIntervalFromScaled (744967670257/411159552000:ℚ) (35677290876603,35889973660554)⟩,⟨powerIntervalFromScaled (345722744956703927/200000000000000000:ℚ) (22297447298621,22323987388371), powerIntervalFromScaled (1798040511981358931/1000000000000000000:ℚ) (23621683994290,23651824446285)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33800632515742,33993543558011), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34096713659468,34292712089931)⟩,⟨powerIntervalFromScaled (779342162564400657/500000000000000000:ℚ) (19160777589590,19179270227506), powerIntervalFromScaled (1623972080280229437/1000000000000000000:ℚ) (20348016168214,20369471169159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (33308093357541,33495895626505), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889)⟩,⟨powerIntervalFromScaled (754715204654350657/500000000000000000:ℚ) (18280243507649,18296609377268), powerIntervalFromScaled (1575817526376029437/1000000000000000000:ℚ) (19470143304125,19489397588715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (35677290876603,35889973660554), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36000937468513,36217077899627)⟩,⟨powerIntervalFromScaled (873175080607450657/500000000000000000:ℚ) (22633439214800,22660881997541), powerIntervalFromScaled (1816408661249829437/1000000000000000000:ℚ) (23976070806996,24007193768431)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34096713659468,34292712089931), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34394170794136,34593283185431)⟩,⟨powerIntervalFromScaled (786828603115914787/500000000000000000:ℚ) (19431048871590,19450206501224), powerIntervalFromScaled (1639522677682741759/1000000000000000000:ℚ) (20634122256417,20656306780184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889), powerIntervalFromScaled (242575962937/137053184000:ℚ) (33933720470365,34128017779480)⟩,⟨powerIntervalFromScaled (762999504187214787/500000000000000000:ℚ) (18574978588832,18592049461095), powerIntervalFromScaled (1592996137087641759/1000000000000000000:ℚ) (19781903640645,19801932862591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36000937468513,36217077899627), powerIntervalFromScaled (751268344619/411159552000:ℚ) (36326141482111,36545770039935)⟩,⟨powerIntervalFromScaled (882039793568164787/500000000000000000:ℚ) (22970888337608,22999245195924), powerIntervalFromScaled (1834771363133141759/1000000000000000000:ℚ) (24332022554515,24364140208050)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34394170794136,34593283185431), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34693004701876,34895257698707)⟩,⟨powerIntervalFromScaled (794302401703225307/500000000000000000:ℚ) (19702059463868,19721889517838), powerIntervalFromScaled (33100982729078847/20000000000000000:ℚ) (20921046265945,20943968323564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (33933720470365,34128017779480), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013)⟩,⟨powerIntervalFromScaled (771279885514675307/500000000000000000:ℚ) (18871065417893,18888851528508), powerIntervalFromScaled (32203368013690847/20000000000000000:ℚ) (20095115580774,20115930706432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (36326141482111,36545770039935), powerIntervalFromScaled (3772093409/2055797760:ℚ) (36652903833907,36876051082691)⟩,⟨powerIntervalFromScaled (890900936101975307/500000000000000000:ℚ) (23309781722004,23339063989446), powerIntervalFromScaled (37062569497046847/20000000000000000:ℚ) (24689526007873,24722650486862)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34693004701876,34895257698707), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34993216162098,35198636481019)⟩,⟨powerIntervalFromScaled (1603526974387271157/1000000000000000000:ℚ) (19973794696779,19994304539331), powerIntervalFromScaled (1670551300835436307/1000000000000000000:ℚ) (21208773090892,21232440623238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34565553212183,34766465260447)⟩,⟨powerIntervalFromScaled (1559112570995671157/1000000000000000000:ℚ) (19168491027408,19187002565717), powerIntervalFromScaled (1627334178778236307/1000000000000000000:ℚ) (20409765890913,20431377839927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (36652903833907,36876051082691), powerIntervalFromScaled (252523006327/137053184000:ℚ) (36981225437112,37207922025548)⟩,⟨powerIntervalFromScaled (1799516887590371157/1000000000000000000:ℚ) (23650106557986,23680325519136), powerIntervalFromScaled (1871479855288336307/1000000000000000000:ℚ) (25048568072208,25082711460728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34993216162098,35198636481019), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35294805951512,35503420380713)⟩,⟨powerIntervalFromScaled (1618423578452366057/1000000000000000000:ℚ) (20246240041149,20267436968309), powerIntervalFromScaled (1686029016757201291/1000000000000000000:ℚ) (21497287765207,21521708643127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34565553212183,34766465260447), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991)⟩,⟨powerIntervalFromScaled (1575657283460866057/1000000000000000000:ℚ) (19467242597000,19486489706026), powerIntervalFromScaled (1644493334585001291/1000000000000000000:ℚ) (20725841483044,20748261128376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (36981225437112,37207922025548), powerIntervalFromScaled (380359678081/205579776000:ℚ) (37311107201663,37541383862622)⟩,⟨powerIntervalFromScaled (1817224505953766057/1000000000000000000:ℚ) (23991850167514,24023017058037), powerIntervalFromScaled (1889825364948101291/1000000000000000000:ℚ) (25409135783735,25444310116629)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35294805951512,35503420380713), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35597774844148,35809610243243)⟩,⟨powerIntervalFromScaled (1633294476393477441/1000000000000000000:ℚ) (20519381105363,20541272345092), powerIntervalFromScaled (106342633237794773/62500000000000000:ℚ) (21786575459834,21811757484278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35203599077196,35411246254137)⟩,⟨powerIntervalFromScaled (1592193785048877441/1000000000000000000:ℚ) (19767307449714,19787300226214), powerIntervalFromScaled (103852858305882273/62500000000000000:ℚ) (21043329411196,21066567579156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (37311107201663,37541383862622), powerIntervalFromScaled (763869693343/411159552000:ℚ) (37642550034248,37876437584521)⟩,⟨powerIntervalFromScaled (1834924601408577441/1000000000000000000:ℚ) (24335000001532,24367126008244), powerIntervalFromScaled (119260304120782273/62500000000000000:ℚ) (25771216306839,25807433569747)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35597774844148,35809610243243), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35902123611377,36117206911190)⟩,⟨powerIntervalFromScaled (412034882621807193/250000000000000000:ℚ) (20793203632560,20815796344907), powerIntervalFromScaled (85845524759345927/50000000000000000:ℚ) (22076621479943,22102572382100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35203599077196,35411246254137), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687)⟩,⟨powerIntervalFromScaled (402180488448007193/250000000000000000:ℚ) (20068673048537,20089421543053), powerIntervalFromScaled (83939562001830927/50000000000000000:ℚ) (21362216868032,21386284338311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (37642550034248,37876437584521), powerIntervalFromScaled (63918335877/34263296000:ℚ) (37975554838334,38213084178374)⟩,⟨powerIntervalFromScaled (463154262374307193/250000000000000000:ℚ) (24679543637108,24712639898032), powerIntervalFromScaled (96324911095265927/50000000000000000:ℚ) (26134796931256,26172069060657)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35902123611377,36117206911190), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36207853021931,36426211224287)⟩,⟨powerIntervalFromScaled (831479302233106687/500000000000000000:ℚ) (21067693497897,21090994775158), powerIntervalFromScaled (866156978852492407/500000000000000000:ℚ) (22367411262256,22394138703685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35847865504483,36062368885781)⟩,⟨powerIntervalFromScaled (812620834551356687/500000000000000000:ℚ) (20371326993011,20392841209926), powerIntervalFromScaled (847964861927192407/500000000000000000:ℚ) (21682491181548,21707398687247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (37975554838334,38213084178374), powerIntervalFromScaled (154034073541/82231910400:ℚ) (38310122514185,38551324627854)⟩,⟨powerIntervalFromScaled (935150863580956687/500000000000000000:ℚ) (25025468774648,25059546379077), powerIntervalFromScaled (972412649030842407/500000000000000000:ℚ) (26499865069332,26538203952582)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36207853021931,36426211224287), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36514963841920,36736624019437)⟩,⟨powerIntervalFromScaled (1677751563492012799/1000000000000000000:ℚ) (21342836705924,21366853572793), powerIntervalFromScaled (873846185861278441/500000000000000000:ℚ) (22658930372456,22686441945223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35847865504483,36062368885781), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929)⟩,⟨powerIntervalFromScaled (1641752811747212799/1000000000000000000:ℚ) (20675257016003,20697546913596), powerIntervalFromScaled (856530526835878441/500000000000000000:ℚ) (22004139811914,22029898039582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (38310122514185,38551324627854), powerIntervalFromScaled (386660352443/205579776000:ℚ) (38646253958894,38891159913206)⟩,⟨powerIntervalFromScaled (1887978512717412799/1000000000000000000:ℚ) (25372763235205,25407833223768), powerIntervalFromScaled (981572980549728441/500000000000000000:ℚ) (26866408253397,26905825728772)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36514963841920,36736624019437), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36823456834855,37048446130735)⟩,⟨powerIntervalFromScaled (67700730965112097/40000000000000000:ℚ) (21618619388020,21643358801755), powerIntervalFromScaled (440761397783950489/250000000000000000:ℚ) (22951164502672,22979467729488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36498359878872,36719841222037)⟩,⟨powerIntervalFromScaled (66330210552768097/40000000000000000:ℚ) (20980450980560,21003526471063), powerIntervalFromScaled (432546275066500489/250000000000000000:ℚ) (22327150348393,22353769938066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (38646253958894,38891159913206), powerIntervalFromScaled (258823680689/137053184000:ℚ) (38983950066404,39232591011273)⟩,⟨powerIntervalFromScaled (76225891433008097/40000000000000000:ℚ) (25721414957891,25757488322615), powerIntervalFromScaled (495365019797400489/250000000000000000:ℚ) (27234414133199,27274921989940)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (223/256:ℚ) (7432578934401,7442843396126)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36823456834855,37048446130735), powerIntervalFromScaled (757540266731/411159552000:ℚ) (36978221884067,37204885939831)⟩,⟨powerIntervalFromScaled (857666838273883553/500000000000000000:ℚ) (22046922193705,22072794104826), powerIntervalFromScaled (1762694226379377907/1000000000000000000:ℚ) (22944463321733,22972748332962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36498359878872,36719841222037), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (36661957449517,36885202387256)⟩,⟨powerIntervalFromScaled (841411990474733553/500000000000000000:ℚ) (21437442264436,21461706402768), powerIntervalFromScaled (1730725871121877907/1000000000000000000:ℚ) (22337375215336,22364022185369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (38983950066404,39232591011273), powerIntervalFromScaled (311218484263/164463820800:ℚ) (39153385147210,39403905294414)⟩,⟨powerIntervalFromScaled (965691499851333553/500000000000000000:ℚ) (26231942573296,26269497832343), powerIntervalFromScaled (1982596161837677907/1000000000000000000:ℚ) (27257295008238,27297870905112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7432578934401,7442843396126), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (36978221884067,37204885939831), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37133332761663,37361678389487)⟩,⟨powerIntervalFromScaled (215341888654235593/125000000000000000:ℚ) (22186437702058,22212681197348), powerIntervalFromScaled (1770313345095233631/1000000000000000000:ℚ) (23089913333625,23118594369281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (36661957449517,36885202387256), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436)⟩,⟨powerIntervalFromScaled (211388583222360593/125000000000000000:ℚ) (21592245083932,21616915170008), powerIntervalFromScaled (1739241609590133631/1000000000000000000:ℚ) (22498586148097,22525665730204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311218484263/164463820800:ℚ) (39153385147210,39403905294414), powerIntervalFromScaled (48726336203/25697472000:ℚ) (39323211727529,39575618895522)⟩,⟨powerIntervalFromScaled (242531429443523093/125000000000000000:ℚ) (26408605046594,26446676556365), powerIntervalFromScaled (1991707395698733631/1000000000000000000:ℚ) (27441017067559,27482140326847)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (225/256:ℚ) (7576637139742,7586423153258)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37133332761663,37361678389487), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37288789562357,37518823583185)⟩,⟨powerIntervalFromScaled (865064961798274299/500000000000000000:ℚ) (22326107154384,22352723950962), powerIntervalFromScaled (888963032560911971/500000000000000000:ℚ) (23235532277898,23264611163222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (36990322162245,37217117287940)⟩,⟨powerIntervalFromScaled (849695565683324299/500000000000000000:ℚ) (21747359429442,21772437935913), powerIntervalFromScaled (873877717798661971/500000000000000000:ℚ) (22660128300697,22687643107224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (39323211727529,39575618895522), powerIntervalFromScaled (520797698559/274106368000:ℚ) (39493429918228,39747731935755)⟩,⟨powerIntervalFromScaled (974558910091574299/500000000000000000:ℚ) (26585602502614,26624193005301), powerIntervalFromScaled (1000408450189411971/500000000000000000:ℚ) (27625095472908,27666768991779)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7576637139742,7586423153258), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37288789562357,37518823583185), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37444592380708,37676321624232)⟩,⟨powerIntervalFromScaled (868759051702762401/500000000000000000:ℚ) (22465928858607,22492920665186), powerIntervalFromScaled (892766184405817201/500000000000000000:ℚ) (23381318416084,23410796967734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (36990322162245,37217117287940), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37155089531789,37383671271910)⟩,⟨powerIntervalFromScaled (853835681697162401/500000000000000000:ℚ) (21902783827406,21928273221166), powerIntervalFromScaled (878133666789717201/500000000000000000:ℚ) (22822000171228,22849952808744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (520797698559/274106368000:ℚ) (39493429918228,39747731935755), powerIntervalFromScaled (782771716429/411159552000:ℚ) (39664039829982,39920244536067)⟩,⟨powerIntervalFromScaled (978991069496312401/500000000000000000:ℚ) (26762933472821,26802045704542), powerIntervalFromScaled (1004962329997567201/500000000000000000:ℚ) (27809528726192,27851755395721)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (227/256:ℚ) (7722175500705,7731465256919)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37444592380708,37676321624232), powerIntervalFromScaled (763473121471/411159552000:ℚ) (37600741311112,37834172615769)⟩,⟨powerIntervalFromScaled (1744899632513301289/1000000000000000000:ℚ) (22605901130033,22633269646931), powerIntervalFromScaled (89656611930344587/50000000000000000:ℚ) (23527270017090,23557150043149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37155089531789,37383671271910), powerIntervalFromScaled (507204286141/274106368000:ℚ) (37320247061422,37550623110268)⟩,⟨powerIntervalFromScaled (1715949347621401289/1000000000000000000:ℚ) (22058516811724,22084419553913), powerIntervalFromScaled (88238864402839587/50000000000000000:ℚ) (22984200265200,23012593334502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (39664039829982,39920244536067), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (39835041573273,40093156817202)⟩,⟨powerIntervalFromScaled (1966844377440701289/1000000000000000000:ℚ) (26940596495497,26980233186302), powerIntervalFromScaled (100951532937509587/50000000000000000:ℚ) (27994315336099,28037098041276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7722175500705,7731465256919), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (37600741311112,37834172615769), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37757236447811,37992376660761)⟩,⟨powerIntervalFromScaled (175227449485327287/100000000000000000:ℚ) (22746022291257,22773769210409), powerIntervalFromScaled (360145131407419571/200000000000000000:ℚ) (23673385357096,23703668657084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (37320247061422,37550623110268), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719)⟩,⟨powerIntervalFromScaled (172422506988427287/100000000000000000:ℚ) (22214556923661,22240875469671), powerIntervalFromScaled (354657056726579571/200000000000000000:ℚ) (23146727095455,23175563191564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (39835041573273,40093156817202), powerIntervalFromScaled (26197401787/13705318400:ℚ) (40006435258395,40266468899697)⟩,⟨powerIntervalFromScaled (197570452106937287/100000000000000000:ℚ) (27118590115663,27158753989535), powerIntervalFromScaled (405626976186139571/200000000000000000:ℚ) (28179453818031,28222795437761)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (229/256:ℚ) (7869195983439,7877971520021)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37757236447811,37992376660761), powerIntervalFromScaled (766439548841/411159552000:ℚ) (37914077884886,38150933862008)⟩,⟨powerIntervalFromScaled (1759642674439851851/1000000000000000000:ℚ) (22886290672116,22914417677082), powerIntervalFromScaled (904156303359726601/500000000000000000:ℚ) (23819662719515,23850351084393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719), powerIntervalFromScaled (305582706557/164463820800:ℚ) (37651733053649,37885720844751)⟩,⟨powerIntervalFromScaled (1732498516095551851/1000000000000000000:ℚ) (22370902711769,22397639511246), powerIntervalFromScaled (890895652496876601/500000000000000000:ℚ) (23309579182082,23338860894254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (40006435258395,40266468899697), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (40178220995449,40440180903887)⟩,⟨powerIntervalFromScaled (1984562555498251851/1000000000000000000:ℚ) (27296912885016,27337606659880), powerIntervalFromScaled (1018618655453676601/500000000000000000:ℚ) (28364942694040,28408846101145)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7869195983439,7877971520021), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (37914077884886,38150933862008), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38071265716265,38309844322137)⟩,⟨powerIntervalFromScaled (441751038841801047/250000000000000000:ℚ) (23026704609609,23055213375584), powerIntervalFromScaled (1815893070357267409/1000000000000000000:ℚ) (23966100394908,23997195607090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (37651733053649,37885720844751), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634)⟩,⟨powerIntervalFromScaled (435192418060876047/250000000000000000:ℚ) (22527552731811,22554710228660), powerIntervalFromScaled (1790295336906967409/1000000000000000000:ℚ) (23472755052343,23502484964064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (40178220995449,40440180903887), powerIntervalFromScaled (789072390791/411159552000:ℚ) (40350398894346,40614292949899)⟩,⟨powerIntervalFromScaled (498354616605876047/250000000000000000:ℚ) (27475563361859,27516789749582), powerIntervalFromScaled (2046337933133467409/1000000000000000000:ℚ) (28550780492751,28595248553977)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (231/256:ℚ) (8017700539421,8025943741789)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38071265716265,38309844322137), powerIntervalFromScaled (256468658737/137053184000:ℚ) (38228800035717,38469108143609)⟩,⟨powerIntervalFromScaled (1774358921808696259/1000000000000000000:ℚ) (23167262447836,23196154641661), powerIntervalFromScaled (1823467030739982663/1000000000000000000:ℚ) (24112696680936,24144200514297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (37984781042300,38222411478423)⟩,⟨powerIntervalFromScaled (1749038524390696259/1000000000000000000:ℚ) (22684505546664,22712086179051), powerIntervalFromScaled (1798797364221382663/1000000000000000000:ℚ) (23636253240594,23666433929589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (40350398894346,40614292949899), powerIntervalFromScaled (527098372921/274106368000:ℚ) (40522969064811,40788805157658)⟩,⟨powerIntervalFromScaled (2002272239616796259/1000000000000000000:ℚ) (27654540111022,27696301817420), powerIntervalFromScaled (2055436732144882663/1000000000000000000:ℚ) (28736965749313,28782001325327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8017700539421,8025943741789), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (38228800035717,38469108143609), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38386680936856,38628725428714)⟩,⟨powerIntervalFromScaled (111356684876018429/62500000000000000:ℚ) (23307962537933,23337239818105), powerIntervalFromScaled (1831034470741433251/1000000000000000000:ℚ) (24259449882276,24291364102162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (37984781042300,38222411478423), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956)⟩,⟨powerIntervalFromScaled (109831566167162179/62500000000000000:ℚ) (22841759726269,22869765926628), powerIntervalFromScaled (1807297371865633251/1000000000000000000:ℚ) (23800072288199,23830706326431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (40522969064811,40788805157658), powerIntervalFromScaled (198055681993/102789888000:ℚ) (40695931616377,40963717646883)⟩,⟨powerIntervalFromScaled (125695241307855929/62500000000000000:ℚ) (27833841703822,27876141428662), powerIntervalFromScaled (2064533692558333251/1000000000000000000:ℚ) (28923497005309,28969102950709)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (233/256:ℚ) (8167691105695,8175383707986)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38386680936856,38628725428714), powerIntervalFromScaled (772372403581/411159552000:ℚ) (38544908513141,38788696279578)⟩,⟨powerIntervalFromScaled (894524124159863383/500000000000000000:ℚ) (23448803238008,23478467254691), powerIntervalFromScaled (1838595373320207253/1000000000000000000:ℚ) (24406358310581,24438684673816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956), powerIntervalFromScaled (513504960503/274106368000:ℚ) (38319391927556,38560695994860)⟩,⟨powerIntervalFromScaled (882784630652863383/500000000000000000:ℚ) (22999313847533,23027748042567), powerIntervalFromScaled (1815795344848407253/1000000000000000000:ℚ) (23964210743472,23995300697147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (40695931616377,40963717646883), powerIntervalFromScaled (12700766345/6578552832:ℚ) (40869286658393,41139030537093)⟩,⟨powerIntervalFromScaled (1009986658135913383/500000000000000000:ℚ) (28013466717973,28056307154980), powerIntervalFromScaled (2073628799071707253/1000000000000000000:ℚ) (29110372808718,29156551972029)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8167691105695,8175383707986), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (38544908513141,38788696279578), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38703482857878,38949020798157)⟩,⟨powerIntervalFromScaled (1796382777125576539/1000000000000000000:ℚ) (23589782913071,23619835308104), powerIntervalFromScaled (369229944303516109/200000000000000000:ℚ) (24553420284387,24586160539285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (38319391927556,38560695994860), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546)⟩,⟨powerIntervalFromScaled (1773831118567076539/1000000000000000000:ℚ) (23157166494252,23186031104940), powerIntervalFromScaled (364858253651296109/200000000000000000:ℚ) (24128667161582,24160215591149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (40869286658393,41139030537093), powerIntervalFromScaled (265124355051/137053184000:ℚ) (41043034300018,41314743947604)⟩,⟨powerIntervalFromScaled (2028820591650776539/1000000000000000000:ℚ) (28193413737534,28236797574392), powerIntervalFromScaled (416544407292456109/200000000000000000:ℚ) (29297591713827,29344346937511)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (235/256:ℚ) (8319169605100,8326293191129)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38703482857878,38949020798157), powerIntervalFromScaled (775338830951/411159552000:ℚ) (38862404064218,39109699086243)⟩,⟨powerIntervalFromScaled (1803710528917373799/1000000000000000000:ℚ) (23730899934990,23761342341899), powerIntervalFromScaled (1853697498458342337/1000000000000000000:ℚ) (24700634129091,24733790015461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (38655566606419,38900575374215)⟩,⟨powerIntervalFromScaled (1782090616814273799/1000000000000000000:ℚ) (23315316257057,23344613698655), powerIntervalFromScaled (1832785127255542337/1000000000000000000:ℚ) (24293440104502,24325449564661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (41043034300018,41314743947604), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (41217174650229,41490857997532)⟩,⟨powerIntervalFromScaled (2037665673131373799/1000000000000000000:ℚ) (28373681352845,28417611271205), powerIntervalFromScaled (2091813389587242337/1000000000000000000:ℚ) (29485152281197,29532486401651)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8319169605100,8326293191129), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (38862404064218,39109699086243), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39021672225157,39270731245461)⟩,⟨powerIntervalFromScaled (905515744127132757/500000000000000000:ℚ) (23872152682414,23902986726423), powerIntervalFromScaled (18612386873485781/10000000000000000:ℚ) (24847998176851,24881571426012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (38655566606419,38900575374215), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852)⟩,⟨powerIntervalFromScaled (895173871237182757/500000000000000000:ℚ) (23473761733325,23503494415373), powerIntervalFromScaled (18412769070876781/10000000000000000:ℚ) (24458528140910,24491001180609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (41217174650229,41490857997532), powerIntervalFromScaled (399261701167/205579776000:ℚ) (41391707817813,41667372805790)⟩,⟨powerIntervalFromScaled (1023254273427682757/500000000000000000:ℚ) (28554268160471,28598746835955), powerIntervalFromScaled (21009028433814781/10000000000000000:ℚ) (29673053077568,29720968925130)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (237/256:ℚ) (8472137946499,8478673950693)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39021672225157,39270731245461), powerIntervalFromScaled (259435086107/137053184000:ℚ) (39181287433539,39432117377271)⟩,⟨powerIntervalFromScaled (1818345639770001083/1000000000000000000:ℚ) (24013539540710,24044766838747), powerIntervalFromScaled (1868773271475756797/1000000000000000000:ℚ) (24995510766551,25029503101334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852), powerIntervalFromScaled (91359778249/48371712000:ℚ) (38993305972746,39242050593236)⟩,⟨powerIntervalFromScaled (1798602482044901083/1000000000000000000:ℚ) (23632501527108,23662671853432), powerIntervalFromScaled (1849766593072256797/1000000000000000000:ℚ) (24623929846145,24656869008586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (41391707817813,41667372805790), powerIntervalFromScaled (533399047283/274106368000:ℚ) (41566633911375,41844288491096)⟩,⟨powerIntervalFromScaled (2055349199035601083/1000000000000000000:ℚ) (28735172763121,28780202865322), powerIntervalFromScaled (2109990382858256797/1000000000000000000:ℚ) (29861292675830,29909793074782)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8472137946499,8478673950693), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (39181287433539,39432117377271), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39341249782058,39593857582970)⟩,⟨powerIntervalFromScaled (1825652968173119567/1000000000000000000:ℚ) (24155058901915,24186681062628), powerIntervalFromScaled (1876301234208254269/1000000000000000000:ℚ) (25143170243741,25177583378503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (38993305972746,39242050593236), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931)⟩,⟨powerIntervalFromScaled (1806854822093819567/1000000000000000000:ℚ) (23791534249067,23822144617783), powerIntervalFromScaled (1858254170604354269/1000000000000000000:ℚ) (24789643802118,24823051624761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (41566633911375,41844288491096), powerIntervalFromScaled (9431455759/4837171200:ℚ) (41741953039335,42021605171964)⟩,⟨powerIntervalFromScaled (2064187615956719567/1000000000000000000:ℚ) (28916393769610,28961977962102), powerIntervalFromScaled (2119075993107654269/1000000000000000000:ℚ) (30049869654944,30098957423513)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (239/256:ℚ) (8626598024993,8632527733327)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39341249782058,39593857582970), powerIntervalFromScaled (781271685691/411159552000:ℚ) (39501559363254,39755951963688)⟩,⟨powerIntervalFromScaled (1832953458246247537/1000000000000000000:ℚ) (24296709164680,24328727788444), powerIntervalFromScaled (1883822558993600007/1000000000000000000:ℚ) (25290974960560,25325810601194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931), powerIntervalFromScaled (103961126973/54821273600:ℚ) (39332610917266,39585122625296)⟩,⟨powerIntervalFromScaled (1815104749258747537/1000000000000000000:ℚ) (23950858516404,23981911319926), powerIntervalFromScaled (1866739625154400007/1000000000000000000:ℚ) (24955668597254,24989547611818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (41741953039335,42021605171964), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (41917665309931,42199322966713)⟩,⟨powerIntervalFromScaled (2073023783973947537/1000000000000000000:ℚ) (29097929794792,29144070735130), powerIntervalFromScaled (2128159659296100007/1000000000000000000:ℚ) (30238782599887,30288460550250)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8626598024993,8632527733327), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (39501559363254,39755951963688), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39662216269515,39918400620394)⟩,⟨powerIntervalFromScaled (920123547422398461/500000000000000000:ℚ) (24438488734199,24470905413127), powerIntervalFromScaled (1891337229358964383/1000000000000000000:ℚ) (25438923275705,25474183119643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (39332610917266,39585122625296), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479)⟩,⟨powerIntervalFromScaled (911676125122998461/500000000000000000:ℚ) (24110472952788,24141970577825), powerIntervalFromScaled (1875222942267464383/1000000000000000000:ℚ) (25122002826420,25156355558887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (41917665309931,42199322966713), powerIntervalFromScaled (33534336529/17131648000:ℚ) (42093770831215,42377441993464)⟩,⟨powerIntervalFromScaled (1040928844756248461/500000000000000000:ℚ) (29279779459498,29326479799227), powerIntervalFromScaled (2137241366665964383/1000000000000000000:ℚ) (30428030101600,30478301039889)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (241/256:ℚ) (8782551722138,8787856273045)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39662216269515,39918400620394), powerIntervalFromScaled (784238113061/411159552000:ℚ) (39823220593081,40081203653895)⟩,⟨powerIntervalFromScaled (369506772579297679/200000000000000000:ℚ) (24580396022155,24613212340106), powerIntervalFromScaled (23735565361374137/12500000000000000:ℚ) (25587013554358,25622699290588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39673482327606,39929792440420)⟩,⟨powerIntervalFromScaled (366319462366037679/200000000000000000:ℚ) (24270376188287,24302321015855), powerIntervalFromScaled (23546301344530387/12500000000000000:ℚ) (25288645090858,25323474061474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (42093770831215,42377441993464), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (42270269711061,42555962370141)⟩,⟨powerIntervalFromScaled (418137863813297679/200000000000000000:ℚ) (29461941390475,29509203775130), powerIntervalFromScaled (26829013756681637/12500000000000000:ℚ) (30617610756927,30668477483228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8782551722138,8787856273045), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (39823220593081,40081203653895), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39984572426038,40244361164832)⟩,⟨powerIntervalFromScaled (927406873700706533/500000000000000000:ℚ) (24722429446675,24755646979270), powerIntervalFromScaled (953173270664709939/500000000000000000:ℚ) (25735244168128,25771357477199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39673482327606,39929792440420), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852)⟩,⟨powerIntervalFromScaled (919919960426956533/500000000000000000:ℚ) (24430566859312,24462961264732), powerIntervalFromScaled (946091553365709939/500000000000000000:ℚ) (25455593998117,25490901721401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (42270269711061,42555962370141), powerIntervalFromScaled (807974413877/411159552000:ℚ) (42447162057158,42734884214472)⟩,⟨powerIntervalFromScaled (1049759329599706533/500000000000000000:ℚ) (29644414220346,29692241289459), powerIntervalFromScaled (1077699423146709939/500000000000000000:ℚ) (30807523168556,30858988476916)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (243/256:ℚ) (8940000906155,8944661291429)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39984572426038,40244361164832), powerIntervalFromScaled (262401513477/137053184000:ℚ) (40146271860327,40407873253689)⟩,⟨powerIntervalFromScaled (1862086733430643099/1000000000000000000:ℚ) (24864587432265,24898207746891), powerIntervalFromScaled (1913841150378024009/1000000000000000000:ℚ) (25883613495015,25920156049045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40015921088314,40276061005302)⟩,⟨powerIntervalFromScaled (1848080064226743099/1000000000000000000:ℚ) (24591043608541,24623889961446), powerIntervalFromScaled (1900659925539324009/1000000000000000000:ℚ) (25622848161998,25658637146737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (42447162057158,42734884214472), powerIntervalFromScaled (107939944329/54821273600:ℚ) (42624447977017,42914207643989)⟩,⟨powerIntervalFromScaled (2108345696542643099/1000000000000000000:ℚ) (29827196587538,29875590974642), powerIntervalFromScaled (2164474589408024009/1000000000000000000:ℚ) (30997765944967,31049832623397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8940000906155,8944661291429), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (40146271860327,40407873253689), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40308318987736,40571740020785)⟩,⟨powerIntervalFromScaled (1869352806125891253/1000000000000000000:ℚ) (25006868409756,25040893065579), powerIntervalFromScaled (384265807978461361/200000000000000000:ℚ) (26032119919333,26069093382021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40015921088314,40276061005302), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093)⟩,⟨powerIntervalFromScaled (1856317728924591253/1000000000000000000:ℚ) (24751805084856,24785105749196), powerIntervalFromScaled (381826909964621361/200000000000000000:ℚ) (25790406202484,25826678951741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (42624447977017,42914207643989), powerIntervalFromScaled (405562375529/205579776000:ℚ) (42802127577967,43093932776031)⟩,⟨powerIntervalFromScaled (2117170417794891253/1000000000000000000:ℚ) (30010287136228,30059251468862), powerIntervalFromScaled (434709663083381361/200000000000000000:ℚ) (31188337700379,31241008530855)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (245/256:ℚ) (9098947432130,9102944497817)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40308318987736,40571740020785), powerIntervalFromScaled (790170967801/411159552000:ℚ) (40470713899906,40735961566281)⟩,⟨powerIntervalFromScaled (1876611950699274727/1000000000000000000:ℚ) (25149270816258,25183701364235), powerIntervalFromScaled (964405096892525611/500000000000000000:ℚ) (26180761831676,26218167858311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093), powerIntervalFromScaled (526106309227/274106368000:ℚ) (40359928080881,40623929283340)⟩,⟨powerIntervalFromScaled (1864552901989674727/1000000000000000000:ℚ) (24912849943289,24946607277334), powerIntervalFromScaled (958803482745475611/500000000000000000:ℚ) (25958266745674,25995025756793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (42802127577967,43093932776031), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (42980200967159,43274059727741)⟩,⟨powerIntervalFromScaled (2125992809722374727/1000000000000000000:ℚ) (30193684516306,30243221416017), powerIntervalFromScaled (1091310004965525611/500000000000000000:ℚ) (31379237054695,31432514813164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9098947432130,9102944497817), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (40470713899906,40735961566281), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40633456688329,40900537990177)⟩,⟨powerIntervalFromScaled (1883864152431772549/1000000000000000000:ℚ) (25291793095091,25326631077979), powerIntervalFromScaled (193628459604383203/100000000000000000:ℚ) (26329537628851,26367377866321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (40359928080881,40623929283340), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956)⟩,⟨powerIntervalFromScaled (1872785570529272549/1000000000000000000:ℚ) (25074176844946,25108393201290), powerIntervalFromScaled (192607715852173203/100000000000000000:ℚ) (26126428423726,26163676188331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (42980200967159,43274059727741), powerIntervalFromScaled (271425029413/137053184000:ℚ) (43158668251564,43454588616072)⟩,⟨powerIntervalFromScaled (2134812859157072549/1000000000000000000:ℚ) (30377387383292,30427499465644), powerIntervalFromScaled (219168965863333203/100000000000000000:ℚ) (31570462633447,31624350089830)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (247/256:ℚ) (9259393142218,9262707589490)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40633456688329,40900537990177), powerIntervalFromScaled (793137395171/411159552000:ℚ) (40796547444352,41065469392313)⟩,⟨powerIntervalFromScaled (189110939667370219/100000000000000000:ℚ) (25434433695753,25469680648118), powerIntervalFromScaled (77750089229235611/40000000000000000:ℚ) (26478445713836,26516721800636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40705504183768,40973398234652)⟩,⟨powerIntervalFromScaled (188101572171570219/100000000000000000:ℚ) (25235784456960,25270462182527), powerIntervalFromScaled (77381804598591611/40000000000000000:ℚ) (26294889874802,26332628878802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (43158668251564,43454588616072), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (43337529537975,43635519557780)⟩,⟨powerIntervalFromScaled (214363055299720219/100000000000000000:ℚ) (30561394398314,30612084272888), powerIntervalFromScaled (88030289891103611/40000000000000000:ℚ) (31762013067743,31816512985936)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9259393142218,9262707589490), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (40796547444352,41065469392313), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40959986259171,41230755872371)⟩,⟨powerIntervalFromScaled (29661682325683849/15625000000000000:ℚ) (25577191073860,25612848522089), powerIntervalFromScaled (975606540991159179/500000000000000000:ℚ) (26627484495724,26666198061968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40705504183768,40973398234652), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933)⟩,⟨powerIntervalFromScaled (29519427231021349/15625000000000000:ℚ) (25397671452419,25432812888465), powerIntervalFromScaled (971505410469259179/500000000000000000:ℚ) (26463649742994,26501882466584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (43337529537975,43635519557780), powerIntervalFromScaled (40871271271/20557977600:ℚ) (43516784933008,43816852669434)⟩,⟨powerIntervalFromScaled (67263933693939573/31250000000000000:ℚ) (30745704228033,30796974498435), powerIntervalFromScaled (1104911380844309179/500000000000000000:ℚ) (31953886994224,32009002132103)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (249/256:ℚ) (9421339865836,9423952251853)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40959986259171,41230755872371), powerIntervalFromScaled (265367940847/137053184000:ℚ) (41123773223839,41396397529875)⟩,⟨powerIntervalFromScaled (1905578954427889043/1000000000000000000:ℚ) (25720063691082,25756133153395), powerIntervalFromScaled (195866713400749619/100000000000000000:ℚ) (26776652389675,26815805057102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41052650272423,41324468816106)⟩,⟨powerIntervalFromScaled (1897468421038389043/1000000000000000000:ℚ) (25559836510313,25595443992431), powerIntervalFromScaled (195147426263059619/100000000000000000:ℚ) (26632706678277,26671435595947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (43516784933008,43816852669434), powerIntervalFromScaled (546000396007/274106368000:ℚ) (43696434543103,43998588067408)⟩,⟨powerIntervalFromScaled (2161258821811589043/1000000000000000000:ℚ) (30930315544605,30982168808469), powerIntervalFromScaled (221888618776079619/100000000000000000:ℚ) (32146083054996,32201816164424)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9421339865836,9423952251853), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (41123773223839,41396397529875), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41287908429261,41562394464190)⟩,⟨powerIntervalFromScaled (191280323897967743/100000000000000000:ℚ) (25863050015120,25899533001575), powerIntervalFromScaled (491528592772135029/250000000000000000:ℚ) (26925947816869,26965541198856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41052650272423,41324468816106), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273)⟩,⟨powerIntervalFromScaled (190569094383807743/100000000000000000:ℚ) (25722278315473,25758354173599), powerIntervalFromScaled (489983856574210029/250000000000000000:ℚ) (26802059336447,26841286916979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (43696434543103,43998588067408), powerIntervalFromScaled (820575762601/411159552000:ℚ) (43876478474521,44180725867888)⟩,⟨powerIntervalFromScaled (217006937090607743/100000000000000000:ℚ) (31115227025627,31167665874619), powerIntervalFromScaled (556986877864585029/250000000000000000:ℚ) (32338599897604,32394953724427)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (251/256:ℚ) (9584789419849,9586680158617)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41287908429261,41562394464190), powerIntervalFromScaled (799070249911/411159552000:ℚ) (41452391966197,41728746774525)⟩,⟨powerIntervalFromScaled (1920020508119019527/1000000000000000000:ℚ) (26006148519632,26043046532142), powerIntervalFromScaled (986777388789793997/500000000000000000:ℚ) (27075369204450,27115404906019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41401367219304,41677141981339)⟩,⟨powerIntervalFromScaled (1913910898610219527/1000000000000000000:ℚ) (25884995558514,25921542116929), powerIntervalFromScaled (984197149130493997/500000000000000000:ℚ) (26971706379066,27011435085541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (43876478474521,44180725867888), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44056916833350,44363266186868)⟩,⟨powerIntervalFromScaled (2178877512645019527/1000000000000000000:ℚ) (31300437354081,31353464373904), powerIntervalFromScaled (1118503359406943997/500000000000000000:ℚ) (32531436174960,32588413459017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9584789419849,9586680158617), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (41452391966197,41728746774525), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41617223925262,41895454559932)⟩,⟨powerIntervalFromScaled (1927230747531933199/1000000000000000000:ℚ) (26149357684197,26186672216535), powerIntervalFromScaled (1980988337906248119/1000000000000000000:ℚ) (27224914985486,27265394603313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41401367219304,41677141981339), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009)⟩,⟨powerIntervalFromScaled (1922128272842633199/1000000000000000000:ℚ) (26047986935776,26085006513113), powerIntervalFromScaled (1976850864913948119/1000000000000000000:ℚ) (27141646473404,27181878763205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44056916833350,44363266186868), powerIntervalFromScaled (137287683297/68526592000:ℚ) (44237749725503,44546209140156)⟩,⟨powerIntervalFromScaled (2187683234247233199/1000000000000000000:ℚ) (31485945218295,31539562988694), powerIntervalFromScaled (2246063795928648119/1000000000000000000:ℚ) (32724590545309,32782194020434)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41617223925262,41895454559932), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41947933471516,42229936951388)⟩,⟨powerIntervalFromScaled (385022406616637459/200000000000000000:ℚ) (26107250057673,26144441999770), powerIntervalFromScaled (2005156939772897071/1000000000000000000:ℚ) (27712933211424,27754869944750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980)⟩,⟨powerIntervalFromScaled (384204228839637459/200000000000000000:ℚ) (26026008144967,26062963848713), powerIntervalFromScaled (2003079109832097071/1000000000000000000:ℚ) (27670869118503,27712679750852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (44237749725503,44546209140156), powerIntervalFromScaled (826876436963/411159552000:ℚ) (44600599532553,44913303411934)⟩,⟨powerIntervalFromScaled (437432922621457459/200000000000000000:ℚ) (31475009919316,31528592821001), powerIntervalFromScaled (2273493585827497071/1000000000000000000:ℚ) (33311776595979,33371294059442)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41947933471516,42229936951388), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (969706673575687231/500000000000000000:ℚ) (26391893919655,26429916519969), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (968679495000537231/500000000000000000:ℚ) (26350945117647,26388847937220), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (44600599532553,44913303411934), powerIntervalFromScaled (6484584173/3212184000:ℚ) (44965028739494,45282009605916)⟩,⟨powerIntervalFromScaled (1102339976627537231/500000000000000000:ℚ) (31844993111532,31899758883747), powerIntervalFromScaled (1145838786164934371/500000000000000000:ℚ) (33702861608820,33763662414553)⟩⟩])

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T1Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T1Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T1Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T1Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T1Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T1Pack4Fast.wy smallRowParametersB4T1Pack4Fast.wz smallRowParametersB4T1Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4506235273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4171619273129/8000000000000:ℚ)):ℝ)*|v|^p+(((74789/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5072194273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4060778273129/8000000000000:ℚ)):ℝ)*|v|^p+(((251449/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB4T0Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB4T1Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
