-- Prove2me | solution 1 for Hlawka310.small_row_band_1_packet_17_18_19_20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:53:45.518557+00:00
-- url     : https://prove2.me/submissions/cabc59aa-5e51-463e-90f9-286f8e63b0b4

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

def smallRowParametersB1T17Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9264338273129/8000000000000:ℚ),(5736434273129/8000000000000:ℚ),(-245389/500000:ℚ)⟩

private def firstL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (85987307/1606092000:ℚ) (20172862532,20772123204)⟩,⟨powerIntervalFromScaled (1008643126487231/500000000000000000:ℚ) (1065138708,1080019156), powerIntervalFromScaled (1060793486069542591/1000000000000000000:ℚ) (10907390583498,10908829745883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (912866259338042591/1000000000000000000:ℚ) (8742643590295,8744425563256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (3978399/1070728000:ℚ) (70544287,74603907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1060793486069542591/1000000000000000000:ℚ) (10907390583498,10908829745883)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (20172862532,20772123204), powerIntervalFromScaled (477677323/3212184000:ℚ) (175933492763,179318535218)⟩,⟨powerIntervalFromScaled (848532123599790937/1000000000000000000:ℚ) (7849857808279,7852740654938), powerIntervalFromScaled (42803522939577879/40000000000000000:ℚ) (11048330507363,11050003763987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345)⟩,⟨powerIntervalFromScaled (738279175787090937/1000000000000000000:ℚ) (6393901412761,6398240097355), powerIntervalFromScaled (41720878346753879/40000000000000000:ℚ) (10639529874274,10640531800900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (70544287,74603907), powerIntervalFromScaled (1507084079/6424368000:ℚ) (462435314398,469189107712)⟩,⟨powerIntervalFromScaled (819545066350390937/1000000000000000000:ℚ) (7457823499816,7461142110631), powerIntervalFromScaled (42720152269613879/40000000000000000:ℚ) (11016674980333,11018295419231)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (175933492763,179318535218), powerIntervalFromScaled (1605006583/6424368000:ℚ) (528457887791,535838507474)⟩,⟨powerIntervalFromScaled (40543756827556441/40000000000000000:ℚ) (10200701366483,10201009279260), powerIntervalFromScaled (109636764908583667/100000000000000000:ℚ) (11449947149389,11452302360428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410)⟩,⟨powerIntervalFromScaled (34228989635812441/40000000000000000:ℚ) (7948129531819,7950898435713), powerIntervalFromScaled (98701814037823667/100000000000000000:ℚ) (9809245975190,9809532521558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (462435314398,469189107712), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1080166329389,1091565100340)⟩,⟨powerIntervalFromScaled (38320850456092441/40000000000000000:ℚ) (9387462241530,9388362276197), powerIntervalFromScaled (106771746692233667/100000000000000000:ℚ) (11012328369581,11013941566891)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (528457887791,535838507474), powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255)⟩,⟨powerIntervalFromScaled (250975971582004207/250000000000000000:ℚ) (10057506284086,10057593888244), powerIntervalFromScaled (537422105610562769/500000000000000000:ℚ) (11120674912415,11122469394224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (458894169442962769/500000000000000000:ℚ) (8812212660933,8813902857775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1080166329389,1091565100340), powerIntervalFromScaled (747574441/1606092000:ℚ) (1976578808714,1991752150010)⟩,⟨powerIntervalFromScaled (228624326963129207/250000000000000000:ℚ) (8765677317216,8767428996414), powerIntervalFromScaled (509836683530662769/500000000000000000:ℚ) (10290871367460,10291319580598)⟩⟩])))

private theorem firstLChecked : firstL.check smallRowParametersB1T17Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1858021658126,1872831243137)⟩,⟨powerIntervalFromScaled (9404068756863/10000000000000:ℚ) (9134173434170,9135428165407), powerIntervalFromScaled (258270557763295793/250000000000000000:ℚ) (10490647479762,10491410802071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (51477517/75580800:ℚ) (4429930830765,4446977008708)⟩,⟨powerIntervalFromScaled (1707480747823/2500000000000:ℚ) (5700853570769,5705714745510), powerIntervalFromScaled (206657237266570793/250000000000000000:ℚ) (7553032028941,7556247620765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1976578808714,1991752150010), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3161493275144,3178712583270)⟩,⟨powerIntervalFromScaled (809818741673/1000000000000:ℚ) (7327734580918,7331190970677), powerIntervalFromScaled (236012399068770793/250000000000000000:ℚ) (9186371623683,9187554119133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1858021658126,1872831243137), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2850432268466,2867357881686)⟩,⟨powerIntervalFromScaled (85468321346926333/100000000000000000:ℚ) (7933874959614,7936660505885), powerIntervalFromScaled (40096002510043559/40000000000000000:ℚ) (10035341663705,10035395443233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4429930830765,4446977008708), powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553)⟩,⟨powerIntervalFromScaled (54586813598256333/100000000000000000:ℚ) (4097177498866,4102726143252), powerIntervalFromScaled (29808365819487559/40000000000000000:ℚ) (6482559415798,6486822773399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3161493275144,3178712583270), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4642741067447,4659574733743)⟩,⟨powerIntervalFromScaled (67546152826356333/100000000000000000:ℚ) (5608446965730,5613368477020), powerIntervalFromScaled (34882116041971559/40000000000000000:ℚ) (8172672165584,8175173847779)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2850432268466,2867357881686), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4068927971438,4086223126956)⟩,⟨powerIntervalFromScaled (31149873045414121/40000000000000000:ℚ) (6917120428304,6920988448847), powerIntervalFromScaled (197001861069407717/200000000000000000:ℚ) (9779834072745,9780164303843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7687582278288,7697124378563)⟩,⟨powerIntervalFromScaled (16706268038986121/40000000000000000:ℚ) (2761296444350,2766691306589), powerIntervalFromScaled (135192538505207717/200000000000000000:ℚ) (5614581426140,5619499003056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4642741067447,4659574733743), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6426870624559,6440286979054)⟩,⟨powerIntervalFromScaled (21733617637022121/40000000000000000:ℚ) (4069244185861,4074797280773), powerIntervalFromScaled (161155685089787717/200000000000000000:ℚ) (7273912437123,7277424810826)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4068927971438,4086223126956), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5518129172796,5533626283632)⟩,⟨powerIntervalFromScaled (357650197979189041/500000000000000000:ℚ) (6102751032555,6107323842005), powerIntervalFromScaled (982023225734609063/1000000000000000000:ℚ) (9736166585044,9736561427114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7687582278288,7697124378563), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (150583048209889041/500000000000000000:ℚ) (1705276249110,1709857395408), powerIntervalFromScaled (620157795049609063/1000000000000000000:ℚ) (4944951320345,4950235831638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6426870624559,6440286979054), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8519528474243,8525969746491)⟩,⟨powerIntervalFromScaled (208033024836239041/500000000000000000:ℚ) (2745809914547,2751197988605), powerIntervalFromScaled (746228960422509063/1000000000000000000:ℚ) (6495639435901,6499891524100)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB1T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5518129172796,5533626283632), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6330521216001,6344188449373)⟩,⟨powerIntervalFromScaled (752692757995857409/1000000000000000000:ℚ) (6578740131917,6582919693745), powerIntervalFromScaled (910802618494688269/1000000000000000000:ℚ) (8713528719662,8715348852696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10753374938272,10757077313205)⟩,⟨powerIntervalFromScaled (311403871612657409/1000000000000000000:ℚ) (1791402622811,1796080915342), powerIntervalFromScaled (495270107997688269/1000000000000000000:ℚ) (3549911513792,3555492110445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8519528474243,8525969746491), powerIntervalFromScaled (25310114221/25697472000:ℚ) (9683131985468,9684602822950)⟩,⟨powerIntervalFromScaled (418651320638157409/1000000000000000000:ℚ) (2770994249729,2776393295636), powerIntervalFromScaled (610662688349988269/1000000000000000000:ℚ) (4833764125049,4839096724100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6330521216001,6344188449373), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7202061280639,7213220127998)⟩,⟨powerIntervalFromScaled (739372014665068637/1000000000000000000:ℚ) (6407856471180,6412183421944), powerIntervalFromScaled (912946259306807793/1000000000000000000:ℚ) (8743772898253,8745553388098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10753374938272,10757077313205), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725)⟩,⟨powerIntervalFromScaled (270528912192368637/1000000000000000000:ℚ) (1455863461559,1460124718749), powerIntervalFromScaled (470660887079707793/1000000000000000000:ℚ) (3293013178414,3298565721977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/25697472000:ℚ) (9683131985468,9684602822950), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10921128160473,10925689806203)⟩,⟨powerIntervalFromScaled (368125046844568637/1000000000000000000:ℚ) (2292482177754,2297609409090), powerIntervalFromScaled (577685182360107793/1000000000000000000:ℚ) (4453984302212,4459451345148)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7202061280639,7213220127998), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8133183024645,8141114161893)⟩,⟨powerIntervalFromScaled (182481378300727681/250000000000000000:ℚ) (6287552802298,6291979384413), powerIntervalFromScaled (22974287445405549/25000000000000000:ℚ) (8828961938253,8830629914800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13090805698402,13107525759063)⟩,⟨powerIntervalFromScaled (58321088371477681/250000000000000000:ℚ) (1170321901235,1174136115888), powerIntervalFromScaled (11249736495548049/25000000000000000:ℚ) (3082075416337,3087582282072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10921128160473,10925689806203), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12236035473167,12247743605708)⟩,⟨powerIntervalFromScaled (79815642205352681/250000000000000000:ℚ) (1858433637636,1863183170114), powerIntervalFromScaled (13676620245820549/25000000000000000:ℚ) (4110423239149,4115969672070)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8133183024645,8141114161893), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9124298113408,9128243250165)⟩,⟨powerIntervalFromScaled (724440376273932853/1000000000000000000:ℚ) (6218035415697,6222517983640), powerIntervalFromScaled (928938355789462537/1000000000000000000:ℚ) (8970461934995,8971940279872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13090805698402,13107525759063), powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658)⟩,⟨powerIntervalFromScaled (199760998824632853/1000000000000000000:ℚ) (931106127470,934464738686), powerIntervalFromScaled (433176088413762537/1000000000000000000:ℚ) (2913852367591,2919307169296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12236035473167,12247743605708), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13629790893212,13649809255639)⟩,⟨powerIntervalFromScaled (272283775726532853/1000000000000000000:ℚ) (1469804481610,1474085236149), powerIntervalFromScaled (518653110937262537/1000000000000000000:ℚ) (3799685024730,3805265818598)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9124298113408,9128243250165), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174962024125,10175798474433)⟩,⟨powerIntervalFromScaled (722911353381056577/1000000000000000000:ℚ) (6198701264131,6203199194047), powerIntervalFromScaled (188580196578122393/200000000000000000:ℚ) (9169902300663,9171107636233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15671107509617,15704507927965)⟩,⟨powerIntervalFromScaled (170040408027856577/1000000000000000000:ℚ) (734319236763,737233453335), powerIntervalFromScaled (84057149893422393/200000000000000000:ℚ) (2786954085715,2792359904721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13629790893212,13649809255639), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15102839260160,15132379321808)⟩,⟨powerIntervalFromScaled (227253268643556577/1000000000000000000:ℚ) (1126000647293,1129736564066), powerIntervalFromScaled (98470340982042393/200000000000000000:ℚ) (3519122828397,3524701592001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174962024125,10175798474433), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11281608812489,11288058215975)⟩,⟨powerIntervalFromScaled (725015671404635721/1000000000000000000:ℚ) (6225314904504,6229791664895), powerIntervalFromScaled (480496154271510723/500000000000000000:ℚ) (9430403957993,9431242824669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15671107509617,15704507927965), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219)⟩,⟨powerIntervalFromScaled (144196537980235721/1000000000000000000:ℚ) (575910807504,578409497358), powerIntervalFromScaled (205688879996910723/500000000000000000:ℚ) (2700328175686,2705695544809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15102839260160,15132379321808), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16655606086798,16695925205054)⟩,⟨powerIntervalFromScaled (184228972496735721/1000000000000000000:ℚ) (826392434658,829523419167), powerIntervalFromScaled (234102292469760723/500000000000000000:ℚ) (3267713956385,3273262130026)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11281608812489,11288058215975), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11857506859081,11867085300834)⟩,⟨powerIntervalFromScaled (79064465594801747/100000000000000000:ℚ) (7073449608231,7077165151220), powerIntervalFromScaled (45785692589159231/50000000000000000:ℚ) (8782870078334,8784599085990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17767102543004,17815566064054)⟩,⟨powerIntervalFromScaled (19579657962601747/100000000000000000:ℚ) (903998495862,907299983787), powerIntervalFromScaled (16928448529519231/50000000000000000:ℚ) (2026427693046,2031339916486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16655606086798,16695925205054), powerIntervalFromScaled (22311859659/17131648000:ℚ) (17462012033873,17508206064735)⟩,⟨powerIntervalFromScaled (22653257955791747/100000000000000000:ℚ) (1120741350177,1124467801944), powerIntervalFromScaled (18915706217614231/50000000000000000:ℚ) (2386616711415,2391808489997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11857506859081,11867085300834), powerIntervalFromScaled (950273073/856582400:ℚ) (12448507155647,12461435273860)⟩,⟨powerIntervalFromScaled (199207439123440657/250000000000000000:ℚ) (7155160105626,7158793860593), powerIntervalFromScaled (926061726326383617/1000000000000000000:ℚ) (8929548043437,8931081569014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17767102543004,17815566064054), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454)⟩,⟨powerIntervalFromScaled (46979271608590657/250000000000000000:ℚ) (850892028955,854077989665), powerIntervalFromScaled (335102157934083617/1000000000000000000:ℚ) (1995918179112,2000802480997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22311859659/17131648000:ℚ) (17462012033873,17508206064735), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18288499260249,18340898994721)⟩,⟨powerIntervalFromScaled (52220846101915657/250000000000000000:ℚ) (994451178551,997938657046), powerIntervalFromScaled (365611208847183617/1000000000000000000:ℚ) (2269445405141,2274555955854)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12448507155647,12461435273860), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13054648048751,13071150583687)⟩,⟨powerIntervalFromScaled (804062420724635139/1000000000000000000:ℚ) (7251091706607,7254627635745), powerIntervalFromScaled (468730183604879789/500000000000000000:ℚ) (9092021613495,9093334347984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19241496872941,19301273204364)⟩,⟨powerIntervalFromScaled (181050158656935139/1000000000000000000:ℚ) (805461596381,808544739409), powerIntervalFromScaled (166326966594829789/500000000000000000:ℚ) (1974462551080,1979326793912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18288499260249,18340898994721), powerIntervalFromScaled (69902006347/51394944000:ℚ) (19135116240887,19194057753741)⟩,⟨powerIntervalFromScaled (191771703719235139/1000000000000000000:ℚ) (876742339496,879985145218), powerIntervalFromScaled (176730578374779789/500000000000000000:ℚ) (2159163974367,2164189690400)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13054648048751,13071150583687), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (812349023860992541/1000000000000000000:ℚ) (7361506058102,7364927013826), powerIntervalFromScaled (474957597562562769/500000000000000000:ℚ) (9270623145030,9271688100258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19241496872941,19301273204364), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (165615156353062769/500000000000000000:ℚ) (1962020630672,1966873079549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69902006347/51394944000:ℚ) (19135116240887,19194057753741), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (170934187955762769/500000000000000000:ℚ) (2055601802607,2060540073095)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T17Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T17Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (677240727509942591/1000000000000000000:ℚ) (5630234866479,5635142357955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (824323071453442591/1000000000000000000:ℚ) (7521998040755,7525247413318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (677240727509942591/1000000000000000000:ℚ) (5630234866479,5635142357955)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4378853597109,4395943696428)⟩,⟨powerIntervalFromScaled (426869607478790937/1000000000000000000:ℚ) (2851541563682,2856973384522), powerIntervalFromScaled (303388958587560959/500000000000000000:ℚ) (4788508608358,4793859674829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223)⟩,⟨powerIntervalFromScaled (536232399599290937/1000000000000000000:ℚ) (3991024139459,3996588143270), powerIntervalFromScaled (368871257972660959/500000000000000000:ℚ) (6387052091695,6391396518522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5417923205677,5433608585490)⟩,⟨powerIntervalFromScaled (323103118572590937/1000000000000000000:ℚ) (1891478505535,1896261798466), powerIntervalFromScaled (265142754450410959/500000000000000000:ℚ) (3925958135818,3931529444557)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4378853597109,4395943696428), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4684916764643,4701702788551)⟩,⟨powerIntervalFromScaled (103031437790252283/200000000000000000:ℚ) (3761995971971,3767578373027), powerIntervalFromScaled (37126582161789339/62500000000000000:ℚ) (4640913874340,4646320631085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657)⟩,⟨powerIntervalFromScaled (122187946468132283/200000000000000000:ℚ) (4836996765628,4842328020882), powerIntervalFromScaled (43963037387458089/62500000000000000:ℚ) (5953800077417,5958484585189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5417923205677,5433608585490), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5873795404129,5888556151436)⟩,⟨powerIntervalFromScaled (79294370532552283/200000000000000000:ℚ) (2557358880048,2562653500169), powerIntervalFromScaled (30632397108239339/62500000000000000:ℚ) (3495619656153,3501196745650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4684916764643,4701702788551), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778)⟩,⟨powerIntervalFromScaled (528960554737823191/1000000000000000000:ℚ) (3911508484490,3917081194512), powerIntervalFromScaled (23980767388189879/40000000000000000:ℚ) (4704316041124,4709699733992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (609322605185623191/1000000000000000000:ℚ) (4818137407326,4823476456088), powerIntervalFromScaled (27814492270529879/40000000000000000:ℚ) (5853689707950,5858446123359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5873795404129,5888556151436), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715)⟩,⟨powerIntervalFromScaled (394511600544123191/1000000000000000000:ℚ) (2538744026921,2544028296641), powerIntervalFromScaled (19225252830245879/40000000000000000:ℚ) (3396347359471,3401914714100)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5164544035923,5180666161283)⟩,⟨powerIntervalFromScaled (21964446212320441/40000000000000000:ℚ) (4133105648632,4138648144361), powerIntervalFromScaled (291266049334360369/500000000000000000:ℚ) (4509174538745,4514624998035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4444060905095,4461094441084)⟩,⟨powerIntervalFromScaled (24842733093116441/40000000000000000:ℚ) (4955656257661,4960935937743), powerIntervalFromScaled (331489644586410369/500000000000000000:ℚ) (5456357118175,5461372892759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6594190010957,6607154603132)⟩,⟨powerIntervalFromScaled (16258492444924441/40000000000000000:ℚ) (2652905852086,2658250394613), powerIntervalFromScaled (223903945301160369/500000000000000000:ℚ) (3060077162441,3065578028319)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5164544035923,5180666161283), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5329915383464,5345758921786)⟩,⟨powerIntervalFromScaled (5474599706413507/10000000000000000:ℚ) (4114800212308,4120345900226), powerIntervalFromScaled (289402593697434951/500000000000000000:ℚ) (4466718006956,4472181315207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4444060905095,4461094441084), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469)⟩,⟨powerIntervalFromScaled (6105468530730507/10000000000000000:ℚ) (4832412726895,4837745886745), powerIntervalFromScaled (325426750238834951/500000000000000000:ℚ) (5309904112724,5315004585121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6594190010957,6607154603132), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6844120772844,6856373505828)⟩,⟨powerIntervalFromScaled (3963985122371507/10000000000000000:ℚ) (2556661641100,2561955877252), powerIntervalFromScaled (217920294945734951/500000000000000000:ℚ) (2940308652296,2945772597383)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5329915383464,5345758921786), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5668931041155,5684128723115)⟩,⟨powerIntervalFromScaled (263149635995315363/500000000000000000:ℚ) (3882536956489,3888112231905), powerIntervalFromScaled (58096946001573667/100000000000000000:ℚ) (4491357423082,4496813348649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469), powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067)⟩,⟨powerIntervalFromScaled (285121321297715363/500000000000000000:ℚ) (4369665266461,4375155638951), powerIntervalFromScaled (64414906277763667/100000000000000000:ℚ) (5229481089733,5234625479112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6844120772844,6856373505828), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7358743447935,7369396890151)⟩,⟨powerIntervalFromScaled (178886227643515363/500000000000000000:ℚ) (2198093647688,2203150265091), powerIntervalFromScaled (42954892107773667/100000000000000000:ℚ) (2877961436176,2883403250624)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5668931041155,5684128723115), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6019009337898,6033439933439)⟩,⟨powerIntervalFromScaled (127582132377404207/250000000000000000:ℚ) (3710137970157,3715721645345), powerIntervalFromScaled (139409645361002679/250000000000000000:ℚ) (4228057424153,4233581400984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5789309538415,5804254620319)⟩,⟨powerIntervalFromScaled (133311765205404207/250000000000000000:ℚ) (3958318023229,3963885901681), powerIntervalFromScaled (150415970995277679/250000000000000000:ℚ) (4729141970561,4734516278537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7358743447935,7369396890151), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7893114810366,7901928527698)⟩,⟨powerIntervalFromScaled (80869917520929207/250000000000000000:ℚ) (1894728498984,1899515064695), powerIntervalFromScaled (97164335191502679/250000000000000000:ℚ) (2483412175784,2488664450495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6019009337898,6033439933439), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (121267557603523653/250000000000000000:ℚ) (3442681612744,3448254051057), powerIntervalFromScaled (262894533105212769/500000000000000000:ℚ) (3876990618362,3882566347583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5789309538415,5804254620319), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (121267557603523653/250000000000000000:ℚ) (3442681612744,3448254051057), powerIntervalFromScaled (274379523079362769/500000000000000000:ℚ) (4129199889294,4134743076464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7893114810366,7901928527698), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (69759735374298653/250000000000000000:ℚ) (1523865788445,1528220268461), powerIntervalFromScaled (169189259481812769/500000000000000000:ℚ) (2024747772744,2029658477000)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7135991458685,7147358641319)⟩,⟨powerIntervalFromScaled (4129541358681/10000000000000:ℚ) (2715593546808,2720967993917), powerIntervalFromScaled (125922172679895793/250000000000000000:ℚ) (3639207712704,3644791347290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7653346058210,7663006996445)⟩,⟨powerIntervalFromScaled (722778600711/2000000000000:ℚ) (2230924672476,2236006536046), powerIntervalFromScaled (125922172679895793/250000000000000000:ℚ) (3639207712704,3644791347290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9615495379670,9617273920652)⟩,⟨powerIntervalFromScaled (414906519837/2500000000000:ℚ) (708511432547,711361829006), powerIntervalFromScaled (74244034497070793/250000000000000000:ℚ) (1670423371154,1674963346102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7135991458685,7147358641319), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283)⟩,⟨powerIntervalFromScaled (34689086130956333/100000000000000000:ℚ) (2100268323028,2105245257540), powerIntervalFromScaled (18984123307807559/40000000000000000:ℚ) (3333747579902,3339306540902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7653346058210,7663006996445), powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488)⟩,⟨powerIntervalFromScaled (23605120458906333/100000000000000000:ℚ) (1190838237439,1194687826734), powerIntervalFromScaled (16914704909707559/40000000000000000:ℚ) (2812225472692,2817641733133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9615495379670,9617273920652), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869)⟩,⟨powerIntervalFromScaled (5503144415096333/100000000000000000:ℚ) (139233596837,140139141361), powerIntervalFromScaled (9066107623867559/40000000000000000:ℚ) (1121617322007,1125345352833)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8353838312127,8360928841357)⟩,⟨powerIntervalFromScaled (14051050187810121/40000000000000000:ℚ) (2139520580471,2144530300836), powerIntervalFromScaled (430927374984476809/1000000000000000000:ℚ) (2891584427047,2897031250530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9793907223112,9794869319064)⟩,⟨powerIntervalFromScaled (8315288276982121/40000000000000000:ℚ) (987433804623,990907316585), powerIntervalFromScaled (319648560343976809/1000000000000000000:ℚ) (1861746314948,1866499271811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11510637527315,11518314927781)⟩,⟨powerIntervalFromScaled (1421505842114121/40000000000000000:ℚ) (73082138007,73629394989), powerIntervalFromScaled (138626850962676809/1000000000000000000:ℚ) (543425413684,545831224263)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8353838312127,8360928841357), powerIntervalFromScaled (355453673/377904000:ℚ) (8782359627713,8787740054991)⟩,⟨powerIntervalFromScaled (21543457512585661/62500000000000000:ℚ) (2080704719345,2085664898612), powerIntervalFromScaled (86933740196187717/200000000000000000:ℚ) (2928663298322,2934123263429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9793907223112,9794869319064), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886)⟩,⟨powerIntervalFromScaled (10407071231991911/62500000000000000:ℚ) (711978306001,714837357675), powerIntervalFromScaled (58132361976487717/200000000000000000:ℚ) (1618338915284,1622815297874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11510637527315,11518314927781), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12181611838601,12193010294541)⟩,⟨powerIntervalFromScaled (260518515398161/62500000000000000:ℚ) (3104394177,3142660949), powerIntervalFromScaled (23797755892427717/200000000000000000:ℚ) (433867579737,435937208466)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8782359627713,8787740054991), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9222221144275,9225744060756)⟩,⟨powerIntervalFromScaled (173044309122989041/500000000000000000:ℚ) (2093113026083,2098083864664), powerIntervalFromScaled (11163474326504219/25000000000000000:ℚ) (3047305127135,3052802399560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780)⟩,⟨powerIntervalFromScaled (65505915321789041/500000000000000000:ℚ) (500004906879,502281925636), powerIntervalFromScaled (6702372118121719/25000000000000000:ℚ) (1436597886819,1440831865830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12181611838601,12193010294541), powerIntervalFromScaled (567930197/503872000:ℚ) (12872612373157,12888027055071)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2665343799284219/25000000000000000:ℚ) (369029599985,370880979338)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9222221144275,9225744060756), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9446414320091,9448952264634)⟩,⟨powerIntervalFromScaled (378257166280670783/1000000000000000000:ℚ) (2386087111585,2391278543000), powerIntervalFromScaled (108359226306617317/250000000000000000:ℚ) (2916438665445,2921894377003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11782599972674,11791763739195)⟩,⟨powerIntervalFromScaled (143976018824570783/1000000000000000000:ℚ) (574613128751,577108162920), powerIntervalFromScaled (54674920476092317/250000000000000000:ℚ) (1064093956551,1067716047065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12872612373157,12888027055071), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13225640554857,13243175975070)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17099445584567317/250000000000000000:ℚ) (191835613124,192989437399)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9446414320091,9448952264634), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (386441330299587341/1000000000000000000:ℚ) (2462569959196,2467809699249), powerIntervalFromScaled (444274590869309063/1000000000000000000:ℚ) (3024556164981,3030046835541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11782599972674,11791763739195), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (132449450401187341/1000000000000000000:ℚ) (508112862884,510414352288), powerIntervalFromScaled (210656025611009063/1000000000000000000:ℚ) (1006914951417,1010427051107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13225640554857,13243175975070), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66351967392709063/1000000000000000000:ℚ) (183438579557,184554426935)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903344847025,9903798567467)⟩,⟨powerIntervalFromScaled (396731746186457409/1000000000000000000:ℚ) (2559830149821,2565126128546), powerIntervalFromScaled (114304358523587401/250000000000000000:ℚ) (3155320883626,3160846018939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12631905598731,12645900679353)⟩,⟨powerIntervalFromScaled (122521534997857409/1000000000000000000:ℚ) (452986874550,455117937236), powerIntervalFromScaled (51056566034862401/250000000000000000:ℚ) (961945046587,965367187166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13946788184821,13968794136417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16548294892762401/250000000000000000:ℚ) (182791905346,183904804085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903344847025,9903798567467), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10135443559366,10136089820227)⟩,⟨powerIntervalFromScaled (40908201824016059/100000000000000000:ℚ) (2678146137868,2683502988411), powerIntervalFromScaled (472281051071788269/1000000000000000000:ℚ) (3309734714560,3315289984441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12631905598731,12645900679353), powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785)⟩,⟨powerIntervalFromScaled (11420929598436059/100000000000000000:ℚ) (408427020339,410412905162), powerIntervalFromScaled (199424975901188269/1000000000000000000:ℚ) (928798518999,932152314652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13946788184821,13968794136417), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14314921569532,14339278813205)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67936717292188269/1000000000000000000:ℚ) (189932641835,191077909598)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10135443559366,10136089820227), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10369907650641,10371692953132)⟩,⟨powerIntervalFromScaled (423524732151668637/1000000000000000000:ℚ) (2818668962870,2824087830329), powerIntervalFromScaled (489544870204950773/1000000000000000000:ℚ) (3489592650091,3495169271740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13512361492254,13531652448080)⟩,⟨powerIntervalFromScaled (107528782656868637/1000000000000000000:ℚ) (373707410433,375575082395), powerIntervalFromScaled (196265942421850773/1000000000000000000:ℚ) (907194414636,910502700783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14314921569532,14339278813205), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14688103830139,14714890703936)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71597069188350773/1000000000000000000:ℚ) (205206715652,206419866347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10369907650641,10371692953132), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10607194204432,10610157965661)⟩,⟨powerIntervalFromScaled (440121576852143613/1000000000000000000:ℚ) (2982975939873,2988453871361), powerIntervalFromScaled (509007615842807793/1000000000000000000:ℚ) (3695992219456,3701576052001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13512361492254,13531652448080), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820)⟩,⟨powerIntervalFromScaled (102495177236243613/1000000000000000000:ℚ) (348211008901,349988766923), powerIntervalFromScaled (194762231681507793/1000000000000000000:ℚ) (896968376755,900254849986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14688103830139,14714890703936), powerIntervalFromScaled (1040238779/856582400:ℚ) (15066341745204,15095637318597)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (77187997893007793/1000000000000000000:ℚ) (229256776766,230573347503)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10607194204432,10610157965661), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10847306551765,10851488542606)⟩,⟨powerIntervalFromScaled (114722018782902681/250000000000000000:ℚ) (3172329048766,3177858055171), powerIntervalFromScaled (265318682699000371/500000000000000000:ℚ) (3929798281370,3935369204125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644)⟩,⟨powerIntervalFromScaled (24780721256952681/250000000000000000:ℚ) (331456838150,333173976758), powerIntervalFromScaled (97463134484550371/500000000000000000:ℚ) (898082105835,901370963298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15066341745204,15095637318597), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15449642020540,15481526087479)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42361305660400371/500000000000000000:ℚ) (262991762154,264446997964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10847306551765,10851488542606), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11090247992197,11095688334337)⟩,⟨powerIntervalFromScaled (95967806581858551/200000000000000000:ℚ) (3388098550759,3393664900176), powerIntervalFromScaled (13861174267590549/25000000000000000:ℚ) (4192438081253,4197969388033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224)⟩,⟨powerIntervalFromScaled (19485122224118551/200000000000000000:ℚ) (323125556687,324812075320), powerIntervalFromScaled (4919247440900549/25000000000000000:ℚ) (910629909895,913945484799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15449642020540,15481526087479), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15838011290848,15872564362958)⟩,⟨powerIntervalFromScaled (430286009438551/200000000000000000:ℚ) (1171161835,1187352572), powerIntervalFromScaled (2355335595653049/25000000000000000:ℚ) (307546165197,309174540529)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11090247992197,11095688334337), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11336021794437,11342760957479)⟩,⟨powerIntervalFromScaled (502988605542532853/1000000000000000000:ℚ) (3631754725749,3637338235031), powerIntervalFromScaled (23217949557902259/40000000000000000:ℚ) (4485425231992,4490882953790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987)⟩,⟨powerIntervalFromScaled (97416426191732853/1000000000000000000:ℚ) (323080657116,324767009850), powerIntervalFromScaled (8012177263594259/40000000000000000:ℚ) (934841999411,938208388299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15838011290848,15872564362958), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16231456121303,16268759421227)⟩,⟨powerIntervalFromScaled (10388759167732853/1000000000000000000:ℚ) (11927418688,12049818576), powerIntervalFromScaled (4226896363298259/40000000000000000:ℚ) (364237093405,366071687058)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11336021794437,11342760957479), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11584631196958,11592709995574)⟩,⟨powerIntervalFromScaled (528350355200612367/1000000000000000000:ℚ) (3904859550251,3910432877889), powerIntervalFromScaled (608654478810262537/1000000000000000000:ℚ) (4810352462126,4815694695356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585)⟩,⟨powerIntervalFromScaled (99107823399512367/1000000000000000000:ℚ) (331382606815,333099474020), powerIntervalFromScaled (205540700970262537/1000000000000000000:ℚ) (971084441484,974525118720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16231456121303,16268759421227), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953)⟩,⟨powerIntervalFromScaled (20609508362712367/1000000000000000000:ℚ) (32737653832,33022999262), powerIntervalFromScaled (119111046123662537/1000000000000000000:ℚ) (434524848350,436596609971)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11584631196958,11592709995574), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11836079408578,11845538999720)⟩,⟨powerIntervalFromScaled (555937300852356577/1000000000000000000:ℚ) (4209058557793,4214586501188), powerIntervalFromScaled (639075540896325831/1000000000000000000:ℚ) (5168884633276,5174060875840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142)⟩,⟨powerIntervalFromScaled (102511767910156577/1000000000000000000:ℚ) (348294089130,350072144643), powerIntervalFromScaled (212489092138425831/1000000000000000000:ℚ) (1019855965354,1023393380928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17033598384839,17076648619899)⟩,⟨powerIntervalFromScaled (32826338834456577/1000000000000000000:ℚ) (65014516632,65512983256), powerIntervalFromScaled (134540359683925831/1000000000000000000:ℚ) (519979845524,522316796710)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11836079408578,11845538999720), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12090369609036,12101251489191)⟩,⟨powerIntervalFromScaled (73220245261756879/125000000000000000:ℚ) (4546073059507,4551511859398), powerIntervalFromScaled (134344570674722393/200000000000000000:ℚ) (5562752134195,5567702631355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142), powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270)⟩,⟨powerIntervalFromScaled (13454967535769379/125000000000000000:ℚ) (374275933704,376145579712), powerIntervalFromScaled (44231916578842393/200000000000000000:ℚ) (1081782054447,1085437212554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17033598384839,17076648619899), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17442308614142,17488356946476)⟩,⟨powerIntervalFromScaled (5881427045694379/125000000000000000:ℚ) (110524927188,111282724320), powerIntervalFromScaled (30394191149502393/200000000000000000:ℚ) (622256450659,624882858062)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12090369609036,12101251489191), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12347504949542,12359850952041)⟩,⟨powerIntervalFromScaled (617836397798035721/1000000000000000000:ℚ) (4917692845053,4922989499476), powerIntervalFromScaled (706606953551994499/1000000000000000000:ℚ) (5993744720003,5998399821701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893)⟩,⟨powerIntervalFromScaled (114502774712835721/1000000000000000000:ℚ) (409974880871,411965928285), powerIntervalFromScaled (231561773651294499/1000000000000000000:ℚ) (1157606928200,1161398945790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17442308614142,17488356946476), powerIntervalFromScaled (67647347827/51394944000:ℚ) (17856119998847,17905250431254)⟩,⟨powerIntervalFromScaled (63296449876735721/1000000000000000000:ℚ) (171124697979,172183786575), powerIntervalFromScaled (171413053041394499/1000000000000000000:ℚ) (743073059305,746008607509)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12347504949542,12359850952041), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12607488553320,12621340845692)⟩,⟨powerIntervalFromScaled (130434448074525861/200000000000000000:ℚ) (5325769435354,5330861025152), powerIntervalFromScaled (371869008000660723/500000000000000000:ℚ) (6463705833423,6467985364381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863)⟩,⟨powerIntervalFromScaled (24622298571105861/200000000000000000:ℚ) (456205474166,458346756635), powerIntervalFromScaled (121852457584110723/500000000000000000:ℚ) (1248184091384,1252129737689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (17856119998847,17905250431254), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18275038778447,18327335993424)⟩,⟨powerIntervalFromScaled (16314545119885861/200000000000000000:ℚ) (248707860188,250105240377), powerIntervalFromScaled (96438255535410723/500000000000000000:ℚ) (884197273980,887456256391)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12607488553320,12621340845692), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12870323516125,12885724597498)⟩,⟨powerIntervalFromScaled (68878072628161747/100000000000000000:ℚ) (5772209919922,5777022947393), powerIntervalFromScaled (39156293885004231/50000000000000000:ℚ) (6974527420004,6978340063607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18385629608662,18438770520398)⟩,⟨powerIntervalFromScaled (13347613399161747/100000000000000000:ℚ) (513928810773,516247731895), powerIntervalFromScaled (12879896666389231/50000000000000000:ℚ) (1354466113835,1358579333427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18275038778447,18327335993424), powerIntervalFromScaled (23047498903/17131648000:ℚ) (18699071131361,18754620485207)⟩,⟨powerIntervalFromScaled (10189113751071747/100000000000000000:ℚ) (345190535993,346957457864), powerIntervalFromScaled (10818542759369231/50000000000000000:ℚ) (1047435006948,1051025545406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12870323516125,12885724597498), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13136012906756,13153005605303)⟩,⟨powerIntervalFromScaled (181918180837365657/250000000000000000:ℚ) (6258971382187,6263421124090), powerIntervalFromScaled (824780060621983617/1000000000000000000:ℚ) (7528145230873,7531387927554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18385629608662,18438770520398), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345)⟩,⟨powerIntervalFromScaled (36401645486315657/250000000000000000:ℚ) (584230637552,586752659925), powerIntervalFromScaled (273249451368283617/1000000000000000000:ℚ) (1477494221046,1481785644080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (18699071131361,18754620485207), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19128223176193,19187110693229)⟩,⟨powerIntervalFromScaled (31065553639215657/250000000000000000:ℚ) (462504442581,464665625954), powerIntervalFromScaled (241905299098383617/1000000000000000000:ℚ) (1234622503507,1238545801890)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13136012906756,13153005605303), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13404559767546,13423187237976)⟩,⟨powerIntervalFromScaled (768858755295735139/1000000000000000000:ℚ) (6788055895447,6792045771215), powerIntervalFromScaled (434354896049429789/500000000000000000:ℚ) (8126534593547,8129091954150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19455189149610,19516650898277)⟩,⟨powerIntervalFromScaled (159512389265635139/1000000000000000000:ℚ) (668300629975,671048720084), powerIntervalFromScaled (145333904953579789/500000000000000000:ℚ) (1618388154894,1622864598792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19128223176193,19187110693229), powerIntervalFromScaled (4155155623/3023232000:ℚ) (19562500972947,19624813339845)⟩,⟨powerIntervalFromScaled (148696145108835139/1000000000000000000:ℚ) (602593843988,605166730775), powerIntervalFromScaled (134744382577579789/500000000000000000:ℚ) (1447620495823,1451870129472)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13404559767546,13423187237976), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (812349023860992541/1000000000000000000:ℚ) (7361506058102,7364927013826), powerIntervalFromScaled (457462011622812769/500000000000000000:ℚ) (8771706622934,8773450357290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19455189149610,19516650898277), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (154930542519612769/500000000000000000:ℚ) (1778336631192,1783000598163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4155155623/3023232000:ℚ) (19562500972947,19624813339845), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (175202799011892541/1000000000000000000:ℚ) (767413941511,770407985997), powerIntervalFromScaled (149564951352762769/500000000000000000:ℚ) (1688309895958,1692871136577)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T17Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T17Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T17Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T17Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T17Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T17Pack4Fast.wy smallRowParametersB1T17Pack4Fast.wz smallRowParametersB1T17Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T18Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9010792273129/8000000000000:ℚ),(7446720273129/8000000000000:ℚ),(-651007/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (85987307/1606092000:ℚ) (20172862532,20772123204)⟩,⟨powerIntervalFromScaled (1008643126487231/500000000000000000:ℚ) (1065138708,1080019156), powerIntervalFromScaled (1060793486069542591/1000000000000000000:ℚ) (10907390583498,10908829745883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (912866259338042591/1000000000000000000:ℚ) (8742643590295,8744425563256)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (20172862532,20772123204), powerIntervalFromScaled (477677323/3212184000:ℚ) (175933492763,179318535218)⟩,⟨powerIntervalFromScaled (848532123599790937/1000000000000000000:ℚ) (7849857808279,7852740654938), powerIntervalFromScaled (42803522939577879/40000000000000000:ℚ) (11048330507363,11050003763987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168), powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148)⟩,⟨powerIntervalFromScaled (693814994806790937/1000000000000000000:ℚ) (5834501022844,5839270926167), powerIntervalFromScaled (39821120741601879/40000000000000000:ℚ) (9934155865188,9934255402918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (249889025002,254275770437), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345)⟩,⟨powerIntervalFromScaled (738279175787090937/1000000000000000000:ℚ) (6393901412761,6398240097355), powerIntervalFromScaled (41720878346753879/40000000000000000:ℚ) (10639529874274,10640531800900)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (175933492763,179318535218), powerIntervalFromScaled (853453743/4282912000:ℚ) (327200962797,332521832016)⟩,⟨powerIntervalFromScaled (41357023529388441/40000000000000000:ℚ) (10503253595189,10504036996575), powerIntervalFromScaled (538833120855434951/500000000000000000:ℚ) (11163671578088,11165538447596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2028823896707,2044146732133)⟩,⟨powerIntervalFromScaled (34510523928920441/40000000000000000:ℚ) (8044673360900,8047328532831), powerIntervalFromScaled (462020940062784951/500000000000000000:ℚ) (8900856020553,8902428073852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1269428579839,1281848013345), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599)⟩,⟨powerIntervalFromScaled (36003427199056441/40000000000000000:ℚ) (8562832161547,8564847442188), powerIntervalFromScaled (484158366501634951/500000000000000000:ℚ) (9536535494065,9537221914851)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790)⟩ ![
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (327200962797,332521832016), powerIntervalFromScaled (1154074879/5139494400:ℚ) (421487609324,427830434908)⟩,⟨powerIntervalFromScaled (525964550405665363/500000000000000000:ℚ) (10773515627806,10774734996096), powerIntervalFromScaled (1072936165546759093/1000000000000000000:ℚ) (11091633936960,11093379669448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2028823896707,2044146732133), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2197819558802,2213583174658)⟩,⟨powerIntervalFromScaled (436676913418165363/500000000000000000:ℚ) (8190648666522,8193128547896), powerIntervalFromScaled (902773872155759093/1000000000000000000:ℚ) (8600552789811,8602519597537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1656811962371,1670920914599), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1871013644886,1885864798225)⟩,⟨powerIntervalFromScaled (453062832239815363/500000000000000000:ℚ) (8647659643459,8649565564733), powerIntervalFromScaled (939975065589359093/1000000000000000000:ℚ) (9127992175428,9129255430889)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (421487609324,427830434908), powerIntervalFromScaled (1605006583/6424368000:ℚ) (528457887791,535838507474)⟩,⟨powerIntervalFromScaled (105165957940130849/100000000000000000:ℚ) (10769453470534,10770666209038), powerIntervalFromScaled (107181223742973667/100000000000000000:ℚ) (11074538839397,11076255929463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2197819558802,2213583174658), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2373973574464,2390131242861)⟩,⟨powerIntervalFromScaled (86623030586260849/100000000000000000:ℚ) (8092369994888,8094968329437), powerIntervalFromScaled (89417904248193667/100000000000000000:ℚ) (8480137937602,8482258602192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1871013644886,1885864798225), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410)⟩,⟨powerIntervalFromScaled (89379039960770849/100000000000000000:ℚ) (8474705905383,8476833449826), powerIntervalFromScaled (92685963387353667/100000000000000000:ℚ) (8940890541105,8942408797410)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (528457887791,535838507474), powerIntervalFromScaled (3859665103/12848736000:ℚ) (781090113605,790540726893)⟩,⟨powerIntervalFromScaled (258654612541054207/250000000000000000:ℚ) (10513613806798,10514413727211), powerIntervalFromScaled (267921474195102679/250000000000000000:ℚ) (11072617709623,11074331583391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2373973574464,2390131242861), powerIntervalFromScaled (232871063/428291200:ℚ) (2747880953969,2764675412560)⟩,⟨powerIntervalFromScaled (209301245399379207/250000000000000000:ℚ) (7695896157463,7698953761052), powerIntervalFromScaled (221783582028277679/250000000000000000:ℚ) (8381848449153,8384092782204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2099016611143,2114530305410), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2596782942467,2613351011144)⟩,⟨powerIntervalFromScaled (213084355434779207/250000000000000000:ℚ) (7901800091860,7904622943927), powerIntervalFromScaled (228657506111302679/250000000000000000:ℚ) (8767552402994,8769301612056)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (781090113605,790540726893), powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255)⟩,⟨powerIntervalFromScaled (253668564182223653/250000000000000000:ℚ) (10216706259377,10217038986817), powerIntervalFromScaled (524790494319862769/500000000000000000:ℚ) (10738141987156,10739303700959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2747880953969,2764675412560), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (201910799167173653/250000000000000000:ℚ) (7298737704262,7302224330278), powerIntervalFromScaled (426450952301662769/500000000000000000:ℚ) (7909514654719,7912328552079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2596782942467,2613351011144), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (201910799167173653/250000000000000000:ℚ) (7298737704262,7302224330278), powerIntervalFromScaled (434005852876762769/500000000000000000:ℚ) (8116911049713,8119479973982)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1858021658126,1872831243137)⟩,⟨powerIntervalFromScaled (9404068756863/10000000000000:ℚ) (9134173434170,9135428165407), powerIntervalFromScaled (258270557763295793/250000000000000000:ℚ) (10490647479762,10491410802071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (698613189/1070728000:ℚ) (4044475002548,4061781707004)⟩,⟨powerIntervalFromScaled (1803779573249/2500000000000:ℚ) (6181021575110,6185533472456), powerIntervalFromScaled (206657237266570793/250000000000000000:ℚ) (7553032028941,7556247620765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (51477517/75580800:ℚ) (4429930830765,4446977008708)⟩,⟨powerIntervalFromScaled (1707480747823/2500000000000:ℚ) (5700853570769,5705714745510), powerIntervalFromScaled (206657237266570793/250000000000000000:ℚ) (7553032028941,7556247620765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1858021658126,1872831243137), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2850432268466,2867357881686)⟩,⟨powerIntervalFromScaled (85468321346926333/100000000000000000:ℚ) (7933874959614,7936660505885), powerIntervalFromScaled (40096002510043559/40000000000000000:ℚ) (10035341663705,10035395443233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4044475002548,4061781707004), powerIntervalFromScaled (232871063/321218400:ℚ) (5056709857638,5073000258179)⟩,⟨powerIntervalFromScaled (63411897581996333/100000000000000000:ℚ) (5109904821183,5115111033019), powerIntervalFromScaled (31350189132355559/40000000000000000:ℚ) (6982783829990,6986588450118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4429930830765,4446977008708), powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553)⟩,⟨powerIntervalFromScaled (54586813598256333/100000000000000000:ℚ) (4097177498866,4102726143252), powerIntervalFromScaled (29808365819487559/40000000000000000:ℚ) (6482559415798,6486822773399)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2850432268466,2867357881686), powerIntervalFromScaled (310303069/513949440:ℚ) (3431114635420,3448470947973)⟩,⟨powerIntervalFromScaled (33700881761346121/40000000000000000:ℚ) (7768045017287,7771021302390), powerIntervalFromScaled (939546661137776809/1000000000000000000:ℚ) (9121860997436,9123132701792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5056709857638,5073000258179), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5607759109915,5623080558850)⟩,⟨powerIntervalFromScaled (25002443317838121/40000000000000000:ℚ) (5002686024328,5007944065243), powerIntervalFromScaled (718918902220576809/1000000000000000000:ℚ) (6148308994531,6152846533438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5940898396676,5955508656553), powerIntervalFromScaled (10700133701/12848736000:ℚ) (6784550083704,6796976443877)⟩,⟨powerIntervalFromScaled (20306859777730121/40000000000000000:ℚ) (3681701296761,3687285204893), powerIntervalFromScaled (630500048316776809/1000000000000000000:ℚ) (5066979696781,5072207071868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3431114635420,3448470947973), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4068927971438,4086223126956)⟩,⟨powerIntervalFromScaled (50927938312804411/62500000000000000:ℚ) (7394895462053,7398281153851), powerIntervalFromScaled (185388213730327717/200000000000000000:ℚ) (8942048421505,8943565117845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5607759109915,5623080558850), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6189000646600,6203023837389)⟩,⟨powerIntervalFromScaled (37697933872598161/62500000000000000:ℚ) (4746565614321,4751933217611), powerIntervalFromScaled (141855324240427717/200000000000000000:ℚ) (6027152210922,6031782409070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/12848736000:ℚ) (6784550083704,6796976443877), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7687582278288,7697124378563)⟩,⟨powerIntervalFromScaled (28359805490260661/62500000000000000:ℚ) (3120184045175,3125700741963), powerIntervalFromScaled (118319504764647717/200000000000000000:ℚ) (4612984151232,4618400652374)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4068927971438,4086223126956), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4764426825356,4781118181025)⟩,⟨powerIntervalFromScaled (395275603109539041/500000000000000000:ℚ) (7072217372665,7075934138154), powerIntervalFromScaled (22947053467191719/25000000000000000:ℚ) (8813540155663,8815228593153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6189000646600,6203023837389), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6800603538349,6812983349711)⟩,⟨powerIntervalFromScaled (293682344675239041/500000000000000000:ℚ) (4564418754148,4569851587820), powerIntervalFromScaled (17646871779286719/25000000000000000:ℚ) (5984594077955,5989255951812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7687582278288,7697124378563), powerIntervalFromScaled (159992501/171316480:ℚ) (8650416690434,8656334358241)⟩,⟨powerIntervalFromScaled (201514794248739041/500000000000000000:ℚ) (2619948910977,2625276833495), powerIntervalFromScaled (13900417700066719/25000000000000000:ℚ) (4209944716271,4215472477543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4764426825356,4781118181025), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5518129172796,5533626283632)⟩,⟨powerIntervalFromScaled (769789764380870783/1000000000000000000:ℚ) (6800174574155,6804153165268), powerIntervalFromScaled (912473340342809063/1000000000000000000:ℚ) (8737097687220,8738886940384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6800603538349,6812983349711), powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709)⟩,⟨powerIntervalFromScaled (577841765873170783/1000000000000000000:ℚ) (4455763848599,4461230372924), powerIntervalFromScaled (708855669043509063/1000000000000000000:ℚ) (6021880566613,6026514713187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8650416690434,8656334358241), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (355655464842270783/1000000000000000000:ℚ) (2178949937689,2183991491257), powerIntervalFromScaled (523874353835009063/1000000000000000000:ℚ) (3856198941993,3861776265156)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5518129172796,5533626283632), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6330521216001,6344188449373)⟩,⟨powerIntervalFromScaled (752692757995857409/1000000000000000000:ℚ) (6578740131917,6582919693745), powerIntervalFromScaled (910802618494688269/1000000000000000000:ℚ) (8713528719662,8715348852696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709), powerIntervalFromScaled (232871063/256974720:ℚ) (8115537018702,8123534175331)⟩,⟨powerIntervalFromScaled (574758185400057409/1000000000000000000:ℚ) (4420761562564,4426238089154), powerIntervalFromScaled (718342513872988269/1000000000000000000:ℚ) (6141044818166,6145588015312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10753374938272,10757077313205)⟩,⟨powerIntervalFromScaled (311403871612657409/1000000000000000000:ℚ) (1791402622811,1796080915342), powerIntervalFromScaled (495270107997688269/1000000000000000000:ℚ) (3549911513792,3555492110445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6330521216001,6344188449373), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7202061280639,7213220127998)⟩,⟨powerIntervalFromScaled (739372014665068637/1000000000000000000:ℚ) (6407856471180,6412183421944), powerIntervalFromScaled (912946259306807793/1000000000000000000:ℚ) (8743772898253,8745553388098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8115537018702,8123534175331), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8819174633917,8824403491499)⟩,⟨powerIntervalFromScaled (578253678314968637/1000000000000000000:ℚ) (4460446258467,4465911413055), powerIntervalFromScaled (734444679036707793/1000000000000000000:ℚ) (6345014085721,6349393511497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10753374938272,10757077313205), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725)⟩,⟨powerIntervalFromScaled (270528912192368637/1000000000000000000:ℚ) (1455863461559,1460124718749), powerIntervalFromScaled (470660887079707793/1000000000000000000:ℚ) (3293013178414,3298565721977)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7202061280639,7213220127998), powerIntervalFromScaled (7553774919/8565824000:ℚ) (7660148226428,7669785610739)⟩,⟨powerIntervalFromScaled (194264592079577681/250000000000000000:ℚ) (6895026450177,6898915591339), powerIntervalFromScaled (435575328888650371/500000000000000000:ℚ) (8160212214873,8162728972609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8819174633917,8824403491499), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9182600653103,9186294994645)⟩,⟨powerIntervalFromScaled (156351857481927681/250000000000000000:ℚ) (5006772295115,5012028424132), powerIntervalFromScaled (354719661224750371/500000000000000000:ℚ) (6029190139391,6033818809271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11891881660582,11901651152725), powerIntervalFromScaled (1679202277/1511616000:ℚ) (12483772264611,12496904551283)⟩,⟨powerIntervalFromScaled (73586618565977681/250000000000000000:ℚ) (1648667849854,1653181566881), powerIntervalFromScaled (201084309891500371/500000000000000000:ℚ) (2611703710689,2617027377120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/8565824000:ℚ) (7660148226428,7669785610739), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8133183024645,8141114161893)⟩,⟨powerIntervalFromScaled (155059290030738551/200000000000000000:ℚ) (6871995468074,6875906511376), powerIntervalFromScaled (21829070080933049/25000000000000000:ℚ) (8188008261708,8190491348955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9182600653103,9186294994645), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9553788544372,9555845863764)⟩,⟨powerIntervalFromScaled (126764655993318551/200000000000000000:ℚ) (5106393122592,5111601086384), powerIntervalFromScaled (18022939014245549/25000000000000000:ℚ) (6173519302668,6178037103862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679202277/1511616000:ℚ) (12483772264611,12496904551283), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13090805698402,13107525759063)⟩,⟨powerIntervalFromScaled (55731058087338551/200000000000000000:ℚ) (1520778660087,1525129009486), powerIntervalFromScaled (9770009985475549/25000000000000000:ℚ) (2503621903856,2508886079317)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8133183024645,8141114161893), powerIntervalFromScaled (1409448743/1511616000:ℚ) (8621216466806,8627251758350)⟩,⟨powerIntervalFromScaled (774539525455432853/1000000000000000000:ℚ) (6862108908776,6866029318201), powerIntervalFromScaled (35046209428110259/40000000000000000:ℚ) (8229402288747,8231834968919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9553788544372,9555845863764), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932755738474,9933071864561)⟩,⟨powerIntervalFromScaled (643957514834332853/1000000000000000000:ℚ) (5227189182480,5232334796071), powerIntervalFromScaled (29363787349202259/40000000000000000:ℚ) (6340557886417,6344940997530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13090805698402,13107525759063), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13713019494089,13733556333167)⟩,⟨powerIntervalFromScaled (263909067973732853/1000000000000000000:ℚ) (1403660388323,1407846819131), powerIntervalFromScaled (15215718733082259/40000000000000000:ℚ) (2405971772682,2411176116968)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409448743/1511616000:ℚ) (8621216466806,8627251758350), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9124298113408,9128243250165)⟩,⟨powerIntervalFromScaled (774797029741512367/1000000000000000000:ℚ) (6865471783032,6869389009028), powerIntervalFromScaled (880135011573362537/1000000000000000000:ℚ) (8284558017026,8286923042113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932755738474,9933071864561), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10317988504982,10319519384351)⟩,⟨powerIntervalFromScaled (655669416322912367/1000000000000000000:ℚ) (5367916415115,5372984060473), powerIntervalFromScaled (748981084406562537/1000000000000000000:ℚ) (6530980113923,6535201554140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13713019494089,13733556333167), powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658)⟩,⟨powerIntervalFromScaled (250117652292212367/1000000000000000000:ℚ) (1296894641845,1300918728497), powerIntervalFromScaled (370954708845062537/1000000000000000000:ℚ) (2318502482537,2323648132443)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9124298113408,9128243250165), powerIntervalFromScaled (5051986501/5139494400:ℚ) (9642476355974,9644132417645)⟩,⟨powerIntervalFromScaled (776077959059856577/1000000000000000000:ℚ) (6882207934496,6886109280296), powerIntervalFromScaled (885108849251325831/1000000000000000000:ℚ) (8353656770158,8355936252843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10317988504982,10319519384351), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10710611044004,10714096358689)⟩,⟨powerIntervalFromScaled (669081564955456577/1000000000000000000:ℚ) (5530542320672,5535512908073), powerIntervalFromScaled (765739810093925831/1000000000000000000:ℚ) (6747508165268,6751535559527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14350450447643,14375037024658), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15003134648876,15032007811242)⟩,⟨powerIntervalFromScaled (237290419700156577/1000000000000000000:ℚ) (1200064177418,1203929498643), powerIntervalFromScaled (362493615827825831/1000000000000000000:ℚ) (2240979969473,2246069418089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5051986501/5139494400:ℚ) (9642476355974,9644132417645), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174962024125,10175798474433)⟩,⟨powerIntervalFromScaled (97288407946231879/125000000000000000:ℚ) (6911366431962,6915239963318), powerIntervalFromScaled (178216631726802393/200000000000000000:ℚ) (8436898070995,8439073354051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10710611044004,10714096358689), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11110954499965,11116503275006)⟩,⟨powerIntervalFromScaled (85529597939069379/125000000000000000:ℚ) (5716170753124,5721021706220), powerIntervalFromScaled (156853937966202393/200000000000000000:ℚ) (6989547287138,6993345323603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15003134648876,15032007811242), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15671107509617,15704507927965)⟩,⟨powerIntervalFromScaled (28179539777081879/125000000000000000:ℚ) (1112756477069,1116468486942), powerIntervalFromScaled (71003465868762393/200000000000000000:ℚ) (2173189919509,2178226890762)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174962024125,10175798474433), powerIntervalFromScaled (8853078793/8565824000:ℚ) (10720773864878,10724310690283)⟩,⟨powerIntervalFromScaled (781390423973835721/1000000000000000000:ℚ) (6951758314366,6955593007904), powerIntervalFromScaled (898147712043094499/1000000000000000000:ℚ) (8535671748058,8537721775400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11110954499965,11116503275006), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11519033658488,11526756492251)⟩,⟨powerIntervalFromScaled (701145843777035721/1000000000000000000:ℚ) (5925592190018,5930297219080), powerIntervalFromScaled (804548464459094499/1000000000000000000:ℚ) (7257553143605,7261082414311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15671107509617,15704507927965), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16354403790203,16392575896076)⟩,⟨powerIntervalFromScaled (214563903394535721/1000000000000000000:ℚ) (1034567593423,1038133485721), powerIntervalFromScaled (348533163493894499/1000000000000000000:ℚ) (2114940666302,2119929985265)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (8853078793/8565824000:ℚ) (10720773864878,10724310690283), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11281608812489,11288058215975)⟩,⟨powerIntervalFromScaled (157100100668865861/200000000000000000:ℚ) (7005721205302,7009503457606), powerIntervalFromScaled (453205562233860723/500000000000000000:ℚ) (8651675384991,8653576097837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11519033658488,11526756492251), powerIntervalFromScaled (232871063/214145600:ℚ) (11934863080010,11944872123005)⟩,⟨powerIntervalFromScaled (143963822528265861/200000000000000000:ℚ) (6159659797126,6164188468587), powerIntervalFromScaled (413292572553360723/500000000000000000:ℚ) (7552442104262,7555658340027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16354403790203,16392575896076), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219)⟩,⟨powerIntervalFromScaled (40936273983985861/200000000000000000:ℚ) (965106291484,968534858612), powerIntervalFromScaled (171524065967610723/500000000000000000:ℚ) (2066065977345,2071013436766)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11281608812489,11288058215975), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11857506859081,11867085300834)⟩,⟨powerIntervalFromScaled (79064465594801747/100000000000000000:ℚ) (7073449608231,7077165151220), powerIntervalFromScaled (45785692589159231/50000000000000000:ℚ) (8782870078334,8784599085990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11934863080010,11944872123005), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12358457106940,12370866041269)⟩,⟨powerIntervalFromScaled (74026658190451747/100000000000000000:ℚ) (6419286969419,6423604274762), powerIntervalFromScaled (42519421251554231/50000000000000000:ℚ) (7875182544470,7878036205281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17053057624417,17096249550219), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17767102543004,17815566064054)⟩,⟨powerIntervalFromScaled (19579657962601747/100000000000000000:ℚ) (903998495862,907299983787), powerIntervalFromScaled (16928448529519231/50000000000000000:ℚ) (2026427693046,2031339916486)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11857506859081,11867085300834), powerIntervalFromScaled (56366732443/51394944000:ℚ) (12151116811017,12162342253103)⟩,⟨powerIntervalFromScaled (206684764642365657/250000000000000000:ℚ) (7554514981168,7557728953944), powerIntervalFromScaled (222943337988178037/250000000000000000:ℚ) (8446531767164,8448694910413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12358457106940,12370866041269), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12573170271505,12586822255440)⟩,⟨powerIntervalFromScaled (196072764583940657/250000000000000000:ℚ) (6989827984601,6993625747616), powerIntervalFromScaled (210419581791703037/250000000000000000:ℚ) (7756581918469,7759571191632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17767102543004,17815566064054), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18129906977884,18181101835370)⟩,⟨powerIntervalFromScaled (56215775085690657/250000000000000000:ℚ) (1108588627538,1112293064660), powerIntervalFromScaled (75203445890103037/250000000000000000:ℚ) (1702336741019,1706914456985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (56366732443/51394944000:ℚ) (12151116811017,12162342253103), powerIntervalFromScaled (950273073/856582400:ℚ) (12448507155647,12461435273860)⟩,⟨powerIntervalFromScaled (207652044018842251/250000000000000000:ℚ) (7606683553894,7609840290374), powerIntervalFromScaled (896700731132783617/1000000000000000000:ℚ) (8515410565332,8517486427858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12573170271505,12586822255440), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12789829870481,12804753889889)⟩,⟨powerIntervalFromScaled (199069078618117251/250000000000000000:ℚ) (7147836374645,7151477518215), powerIntervalFromScaled (854495385083983617/1000000000000000000:ℚ) (7931305175039,7934093717437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18129906977884,18181101835370), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454)⟩,⟨powerIntervalFromScaled (55423876503992251/250000000000000000:ℚ) (1085648070432,1089310397213), powerIntervalFromScaled (298821714446083617/1000000000000000000:ℚ) (1685746708920,1690304919846)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12448507155647,12461435273860), powerIntervalFromScaled (57666036317/51394944000:ℚ) (12749682661440,12764369641985)⟩,⟨powerIntervalFromScaled (834740514894835139/1000000000000000000:ℚ) (7662528549304,7665623415319), powerIntervalFromScaled (901890323231860417/1000000000000000000:ℚ) (8588148977966,8590131752925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12789829870481,12804753889889), powerIntervalFromScaled (232871063/205579776:ℚ) (13008437638333,13024662865015)⟩,⟨powerIntervalFromScaled (808711192591835139/1000000000000000000:ℚ) (7312967929754,7316439739086), powerIntervalFromScaled (867758051748460417/1000000000000000000:ℚ) (8113415183642,8115988304270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18496571495848,18550561974454), powerIntervalFromScaled (23145421407/17131648000:ℚ) (18867100128310,18923950952668)⟩,⟨powerIntervalFromScaled (218782383826535139/1000000000000000000:ℚ) (1064687106196,1068310312792), powerIntervalFromScaled (297083889211760417/1000000000000000000:ℚ) (1671316764024,1675857808021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (57666036317/51394944000:ℚ) (12749682661440,12764369641985), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13054648048751,13071150583687)⟩,⟨powerIntervalFromScaled (419568429700794053/500000000000000000:ℚ) (7722085361356,7725113565245), powerIntervalFromScaled (453671408315229789/500000000000000000:ℚ) (8664786243089,8666669931467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13008437638333,13024662865015), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13228995297122,13246551087634)⟩,⟨powerIntervalFromScaled (410798404503444053/500000000000000000:ℚ) (7485359289631,7488648293997), powerIntervalFromScaled (440733659470579789/500000000000000000:ℚ) (8303048920255,8305391139355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (18867100128310,18923950952668), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19241496872941,19301273204364)⟩,⟨powerIntervalFromScaled (108062298666944053/500000000000000000:ℚ) (1045678381466,1049265569519), powerIntervalFromScaled (147800534971729789/500000000000000000:ℚ) (1659035829896,1663562114625)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13054648048751,13071150583687), powerIntervalFromScaled (1156183141/1007744000:ℚ) (13363407990835,13381783273616)⟩,⟨powerIntervalFromScaled (843797980092892541/1000000000000000000:ℚ) (7785390767625,7788347350716), powerIntervalFromScaled (28533090238781521/31250000000000000:ℚ) (8745362879295,8747141280650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13228995297122,13246551087634), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13451504556690,13470420451186)⟩,⟨powerIntervalFromScaled (834934262335892541/1000000000000000000:ℚ) (7665150100882,7668242047302), powerIntervalFromScaled (13994127543811073/15625000000000000:ℚ) (8500346090331,8502441114359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19241496872941,19301273204364), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19619765694259,19682533127530)⟩,⟨powerIntervalFromScaled (213722994701492541/1000000000000000000:ℚ) (1028596894302,1032151267939), powerIntervalFromScaled (9199187663187771/31250000000000000:ℚ) (1648895141365,1653409134966)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156183141/1007744000:ℚ) (13363407990835,13381783273616), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (848724634064689759/1000000000000000000:ℚ) (7852482928063,7855362755109), powerIntervalFromScaled (459519600458362769/500000000000000000:ℚ) (8829920680083,8831587383265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13451504556690,13470420451186), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (848724634064689759/1000000000000000000:ℚ) (7852482928063,7855362755109), powerIntervalFromScaled (455114772165612769/500000000000000000:ℚ) (8705449046473,8707279743216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19619765694259,19682533127530), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (211578409215589759/1000000000000000000:ℚ) (1013420118448,1016944975275), powerIntervalFromScaled (146701715287162769/500000000000000000:ℚ) (1640888307538,1645392529492)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T18Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T18Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (677240727509942591/1000000000000000000:ℚ) (5630234866479,5635142357955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (868268397066842591/1000000000000000000:ℚ) (8120449268968,8123013943716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (824323071453442591/1000000000000000000:ℚ) (7521998040755,7525247413318)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4378853597109,4395943696428)⟩,⟨powerIntervalFromScaled (426869607478790937/1000000000000000000:ℚ) (2851541563682,2856973384522), powerIntervalFromScaled (303388958587560959/500000000000000000:ℚ) (4788508608358,4793859674829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168), powerIntervalFromScaled (232871063/642436800:ℚ) (1163280490947,1175145369300)⟩,⟨powerIntervalFromScaled (748949440191590937/1000000000000000000:ℚ) (6530573412751,6534795207318), powerIntervalFromScaled (457117066524710959/500000000000000000:ℚ) (8761959434638,8763716009774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223)⟩,⟨powerIntervalFromScaled (536232399599290937/1000000000000000000:ℚ) (3991024139459,3996588143270), powerIntervalFromScaled (368871257972660959/500000000000000000:ℚ) (6387052091695,6391396518522)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4378853597109,4395943696428), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4684916764643,4701702788551)⟩,⟨powerIntervalFromScaled (103031437790252283/200000000000000000:ℚ) (3761995971971,3767578373027), powerIntervalFromScaled (37126582161789339/62500000000000000:ℚ) (4640913874340,4646320631085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1163280490947,1175145369300), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1423760491177,1436911958838)⟩,⟨powerIntervalFromScaled (168327254384512283/200000000000000000:ℚ) (7756010680337,7759000600061), powerIntervalFromScaled (57223914075301839/62500000000000000:ℚ) (8781015002513,8782746458853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3285020761002,3302315775223), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657)⟩,⟨powerIntervalFromScaled (122187946468132283/200000000000000000:ℚ) (4836996765628,4842328020882), powerIntervalFromScaled (43963037387458089/62500000000000000:ℚ) (5953800077417,5958484585189)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4684916764643,4701702788551), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778)⟩,⟨powerIntervalFromScaled (528960554737823191/1000000000000000000:ℚ) (3911508484490,3917081194512), powerIntervalFromScaled (23980767388189879/40000000000000000:ℚ) (4704316041124,4709699733992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1423760491177,1436911958838), powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148)⟩,⟨powerIntervalFromScaled (858141129700823191/1000000000000000000:ℚ) (7981232425690,7983962532291), powerIntervalFromScaled (37025392482053879/40000000000000000:ℚ) (8923481229106,8925022912874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3726485544058,3743877354657), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (609322605185623191/1000000000000000000:ℚ) (4818137407326,4823476456088), powerIntervalFromScaled (27814492270529879/40000000000000000:ℚ) (5853689707950,5858446123359)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5164544035923,5180666161283)⟩,⟨powerIntervalFromScaled (21964446212320441/40000000000000000:ℚ) (4133105648632,4138648144361), powerIntervalFromScaled (291266049334360369/500000000000000000:ℚ) (4509174538745,4514624998035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1712177108616,1726489823148), powerIntervalFromScaled (232871063/513949440:ℚ) (1866954235698,1881792446806)⟩,⟨powerIntervalFromScaled (35159941070228441/40000000000000000:ℚ) (8268795387087,8271179803855), powerIntervalFromScaled (455753384573660369/500000000000000000:ℚ) (8723459716912,8725266850191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4444060905095,4461094441084)⟩,⟨powerIntervalFromScaled (24842733093116441/40000000000000000:ℚ) (4955656257661,4960935937743), powerIntervalFromScaled (331489644586410369/500000000000000000:ℚ) (5456357118175,5461372892759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5164544035923,5180666161283), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5329915383464,5345758921786)⟩,⟨powerIntervalFromScaled (5474599706413507/10000000000000000:ℚ) (4114800212308,4120345900226), powerIntervalFromScaled (289402593697434951/500000000000000000:ℚ) (4466718006956,4472181315207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/513949440:ℚ) (1866954235698,1881792446806), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2028823896707,2044146732133)⟩,⟨powerIntervalFromScaled (8776211896066507/10000000000000000:ℚ) (8249705165919,8252113007119), powerIntervalFromScaled (454282083708684951/500000000000000000:ℚ) (8681982870137,8683844183119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4444060905095,4461094441084), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469)⟩,⟨powerIntervalFromScaled (6105468530730507/10000000000000000:ℚ) (4832412726895,4837745886745), powerIntervalFromScaled (325426750238834951/500000000000000000:ℚ) (5309904112724,5315004585121)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5329915383464,5345758921786), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5498042768761,5513578309905)⟩,⟨powerIntervalFromScaled (271677156655815363/500000000000000000:ℚ) (4069397320503,4074950391808), powerIntervalFromScaled (572664723480059093/1000000000000000000:ℚ) (4397048935072,4402531999221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2028823896707,2044146732133), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2197819558802,2213583174658)⟩,⟨powerIntervalFromScaled (436676913418165363/500000000000000000:ℚ) (8190648666522,8193128547896), powerIntervalFromScaled (902773872155759093/1000000000000000000:ℚ) (8600552789811,8602519597537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4698119355845,4714890097469), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4959650741953,4976083347827)⟩,⟨powerIntervalFromScaled (298551904759715363/500000000000000000:ℚ) (4676407262904,4681801268847), powerIntervalFromScaled (635844326241959093/1000000000000000000:ℚ) (5130410639212,5135606547899)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5498042768761,5513578309905), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5668931041155,5684128723115)⟩,⟨powerIntervalFromScaled (53683055783720849/100000000000000000:ℚ) (3997587708929,4003150886087), powerIntervalFromScaled (56415672148603667/100000000000000000:ℚ) (4301102090536,4306609616617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2197819558802,2213583174658), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2373973574464,2390131242861)⟩,⟨powerIntervalFromScaled (86623030586260849/100000000000000000:ℚ) (8092369994888,8094968329437), powerIntervalFromScaled (89417904248193667/100000000000000000:ℚ) (8480137937602,8482258602192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4959650741953,4976083347827), powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067)⟩,⟨powerIntervalFromScaled (58077392844200849/100000000000000000:ℚ) (4489129580484,4494586182022), powerIntervalFromScaled (61799592416683667/100000000000000000:ℚ) (4919564496153,4924860324100)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (3/32:ℚ) (66157503121,67742215052)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5668931041155,5684128723115), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5842584988317,5857414502331)⟩,⟨powerIntervalFromScaled (131982768155104207/250000000000000000:ℚ) (3900293018526,3905866760403), powerIntervalFromScaled (553336380415047951/1000000000000000000:ℚ) (4180066301374,4185600046909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2373973574464,2390131242861), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2557317257946,2573819448970)⟩,⟨powerIntervalFromScaled (214072644489129207/250000000000000000:ℚ) (7955877149968,7958636992179), powerIntervalFromScaled (882832127084147951/1000000000000000000:ℚ) (8322004636215,8324323411294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5228678015784,5244695017067), powerIntervalFromScaled (9695817803/12848736000:ℚ) (5505223625555,5520745467539)⟩,⟨powerIntervalFromScaled (140399494024904207/250000000000000000:ℚ) (4272379897190,4277894118133), powerIntervalFromScaled (597361682952147951/1000000000000000000:ℚ) (4679384349446,4684777267278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (66157503121,67742215052), powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652)⟩ ![
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5842584988317,5857414502331), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6019009337898,6033439933439)⟩,⟨powerIntervalFromScaled (129176696201725253/250000000000000000:ℚ) (3778687044035,3784268803637), powerIntervalFromScaled (135068296681952679/250000000000000000:ℚ) (4035430890862,4040988983908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2557317257946,2573819448970), powerIntervalFromScaled (232871063/428291200:ℚ) (2747880953969,2764675412560)⟩,⟨powerIntervalFromScaled (210895809223700253/250000000000000000:ℚ) (7782470564297,7785430468376), powerIntervalFromScaled (217199989941227679/250000000000000000:ℚ) (8127777876889,8130333742302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/12848736000:ℚ) (5505223625555,5520745467539), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5789309538415,5804254620319)⟩,⟨powerIntervalFromScaled (134906329029725253/250000000000000000:ℚ) (4028300402764,4033859495071), powerIntervalFromScaled (143502330751002679/250000000000000000:ℚ) (4412274493341,4417753382027)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6019009337898,6033439933439), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (121267557603523653/250000000000000000:ℚ) (3442681612744,3448254051057), powerIntervalFromScaled (262894533105212769/500000000000000000:ℚ) (3876990618362,3882566347583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2747880953969,2764675412560), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (201910799167173653/250000000000000000:ℚ) (7298737704262,7302224330278), powerIntervalFromScaled (426450952301662769/500000000000000000:ℚ) (7909514654719,7912328552079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5789309538415,5804254620319), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (121267557603523653/250000000000000000:ℚ) (3442681612744,3448254051057), powerIntervalFromScaled (274379523079362769/500000000000000000:ℚ) (4129199889294,4134743076464)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7135991458685,7147358641319)⟩,⟨powerIntervalFromScaled (4129541358681/10000000000000:ℚ) (2715593546808,2720967993917), powerIntervalFromScaled (125922172679895793/250000000000000000:ℚ) (3639207712704,3644791347290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (698613189/1070728000:ℚ) (4044475002548,4061781707004)⟩,⟨powerIntervalFromScaled (1803779573249/2500000000000:ℚ) (6181021575110,6185533472456), powerIntervalFromScaled (206657237266570793/250000000000000000:ℚ) (7553032028941,7556247620765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7653346058210,7663006996445)⟩,⟨powerIntervalFromScaled (722778600711/2000000000000:ℚ) (2230924672476,2236006536046), powerIntervalFromScaled (125922172679895793/250000000000000000:ℚ) (3639207712704,3644791347290)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7135991458685,7147358641319), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7530687332674,7540768100785)⟩,⟨powerIntervalFromScaled (38734219155936333/100000000000000000:ℚ) (2471036004696,2476280868448), powerIntervalFromScaled (223534354914684637/500000000000000000:ℚ) (3052634997802,3058133779658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4044475002548,4061781707004), powerIntervalFromScaled (4424550197/6424368000:ℚ) (4535676574412,4552623036162)⟩,⟨powerIntervalFromScaled (68615669802166333/100000000000000000:ℚ) (5739827070031,5744662114337), powerIntervalFromScaled (378110177721534637/500000000000000000:ℚ) (6624235124884,6628374305717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7653346058210,7663006996445), powerIntervalFromScaled (1179165737/1284873600:ℚ) (8335940854968,8343100596758)⟩,⟨powerIntervalFromScaled (30710894196206333/100000000000000000:ℚ) (1755105015127,1759743150251), powerIntervalFromScaled (197666624938434637/500000000000000000:ℚ) (2546541210937,2551829841241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7530687332674,7540768100785), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283)⟩,⟨powerIntervalFromScaled (182796134342265049/500000000000000000:ℚ) (2269272121908,2274382545808), powerIntervalFromScaled (17405339811851559/40000000000000000:ℚ) (2933280297832,2938741849260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/6424368000:ℚ) (4535676574412,4552623036162), powerIntervalFromScaled (232871063/321218400:ℚ) (5056709857638,5073000258179)⟩,⟨powerIntervalFromScaled (326410191597465049/500000000000000000:ℚ) (5333572603207,5338659797907), powerIntervalFromScaled (29385382844899559/40000000000000000:ℚ) (6347432245018,6351809668958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/1284873600:ℚ) (8335940854968,8343100596758), powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488)⟩,⟨powerIntervalFromScaled (127376305982015049/500000000000000000:ℚ) (1332472601963,1336552218483), powerIntervalFromScaled (14184325722675559/40000000000000000:ℚ) (2169499051905,2174533074753)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8353838312127,8360928841357)⟩,⟨powerIntervalFromScaled (14051050187810121/40000000000000000:ℚ) (2139520580471,2144530300836), powerIntervalFromScaled (430927374984476809/1000000000000000000:ℚ) (2891584427047,2897031250530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5056709857638,5073000258179), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5607759109915,5623080558850)⟩,⟨powerIntervalFromScaled (25002443317838121/40000000000000000:ℚ) (5002686024328,5007944065243), powerIntervalFromScaled (718918902220576809/1000000000000000000:ℚ) (6148308994531,6152846533438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9049413276404,9053677970488), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9793907223112,9794869319064)⟩,⟨powerIntervalFromScaled (8315288276982121/40000000000000000:ℚ) (987433804623,990907316585), powerIntervalFromScaled (319648560343976809/1000000000000000000:ℚ) (1861746314948,1866499271811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8353838312127,8360928841357), powerIntervalFromScaled (355453673/377904000:ℚ) (8782359627713,8787740054991)⟩,⟨powerIntervalFromScaled (21543457512585661/62500000000000000:ℚ) (2080704719345,2085664898612), powerIntervalFromScaled (86933740196187717/200000000000000000:ℚ) (2928663298322,2934123263429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5607759109915,5623080558850), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6189000646600,6203023837389)⟩,⟨powerIntervalFromScaled (37697933872598161/62500000000000000:ℚ) (4746565614321,4751933217611), powerIntervalFromScaled (141855324240427717/200000000000000000:ℚ) (6027152210922,6031782409070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9793907223112,9794869319064), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886)⟩,⟨powerIntervalFromScaled (10407071231991911/62500000000000000:ℚ) (711978306001,714837357675), powerIntervalFromScaled (58132361976487717/200000000000000000:ℚ) (1618338915284,1622815297874)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8782359627713,8787740054991), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9222221144275,9225744060756)⟩,⟨powerIntervalFromScaled (173044309122989041/500000000000000000:ℚ) (2093113026083,2098083864664), powerIntervalFromScaled (11163474326504219/25000000000000000:ℚ) (3047305127135,3052802399560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6189000646600,6203023837389), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6800603538349,6812983349711)⟩,⟨powerIntervalFromScaled (293682344675239041/500000000000000000:ℚ) (4564418754148,4569851587820), powerIntervalFromScaled (17646871779286719/25000000000000000:ℚ) (5984594077955,5989255951812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10566800511066,10569561859886), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780)⟩,⟨powerIntervalFromScaled (65505915321789041/500000000000000000:ℚ) (500004906879,502281925636), powerIntervalFromScaled (6702372118121719/25000000000000000:ℚ) (1436597886819,1440831865830)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9222221144275,9225744060756), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9446414320091,9448952264634)⟩,⟨powerIntervalFromScaled (378257166280670783/1000000000000000000:ℚ) (2386087111585,2391278543000), powerIntervalFromScaled (108359226306617317/250000000000000000:ℚ) (2916438665445,2921894377003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6800603538349,6812983349711), powerIntervalFromScaled (10944939961/12848736000:ℚ) (7117841497170,7129265408838)⟩,⟨powerIntervalFromScaled (610225851860270783/1000000000000000000:ℚ) (4828668384863,4834003095537), powerIntervalFromScaled (168899666454767317/250000000000000000:ℚ) (5610125372527,5615045808371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11369593377496,11376511936780), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11782599972674,11791763739195)⟩,⟨powerIntervalFromScaled (143976018824570783/1000000000000000000:ℚ) (574613128751,577108162920), powerIntervalFromScaled (54674920476092317/250000000000000000:ℚ) (1064093956551,1067716047065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9446414320091,9448952264634), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (386441330299587341/1000000000000000000:ℚ) (2462569959196,2467809699249), powerIntervalFromScaled (444274590869309063/1000000000000000000:ℚ) (3024556164981,3030046835541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/12848736000:ℚ) (7117841497170,7129265408838), powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709)⟩,⟨powerIntervalFromScaled (608627631330487341/1000000000000000000:ℚ) (4810039722441,4815382083200), powerIntervalFromScaled (677131873161409063/1000000000000000000:ℚ) (5628901066769,5633809420179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11782599972674,11791763739195), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (132449450401187341/1000000000000000000:ℚ) (508112862884,510414352288), powerIntervalFromScaled (210656025611009063/1000000000000000000:ℚ) (1006914951417,1010427051107)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903344847025,9903798567467)⟩,⟨powerIntervalFromScaled (396731746186457409/1000000000000000000:ℚ) (2559830149821,2565126128546), powerIntervalFromScaled (114304358523587401/250000000000000000:ℚ) (3155320883626,3160846018939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709), powerIntervalFromScaled (11410682087/12848736000:ℚ) (7775289058534,7784523455999)⟩,⟨powerIntervalFromScaled (608659257333257409/1000000000000000000:ℚ) (4810408126650,4815750337178), powerIntervalFromScaled (170072459992412401/250000000000000000:ℚ) (5667637101217,5672520227833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12631905598731,12645900679353)⟩,⟨powerIntervalFromScaled (122521534997857409/1000000000000000000:ℚ) (452986874550,455117937236), powerIntervalFromScaled (51056566034862401/250000000000000000:ℚ) (961945046587,965367187166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903344847025,9903798567467), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10135443559366,10136089820227)⟩,⟨powerIntervalFromScaled (40908201824016059/100000000000000000:ℚ) (2678146137868,2683502988411), powerIntervalFromScaled (472281051071788269/1000000000000000000:ℚ) (3309734714560,3315289984441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/12848736000:ℚ) (7775289058534,7784523455999), powerIntervalFromScaled (232871063/256974720:ℚ) (8115537018702,8123534175331)⟩,⟨powerIntervalFromScaled (61033758272976059/100000000000000000:ℚ) (4829971571844,4835305743266), powerIntervalFromScaled (685086629920888269/1000000000000000000:ℚ) (5726638300341,5731482232315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12631905598731,12645900679353), powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785)⟩,⟨powerIntervalFromScaled (11420929598436059/100000000000000000:ℚ) (408427020339,410412905162), powerIntervalFromScaled (199424975901188269/1000000000000000000:ℚ) (928798518999,932152314652)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10135443559366,10136089820227), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10369907650641,10371692953132)⟩,⟨powerIntervalFromScaled (423524732151668637/1000000000000000000:ℚ) (2818668962870,2824087830329), powerIntervalFromScaled (489544870204950773/1000000000000000000:ℚ) (3489592650091,3495169271740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8115537018702,8123534175331), powerIntervalFromScaled (232871063/251936000:ℚ) (8463492764174,8470155321583)⟩,⟨powerIntervalFromScaled (613678495306568637/1000000000000000000:ℚ) (4868990913503,4874308692631), powerIntervalFromScaled (691535524271350773/1000000000000000000:ℚ) (5806269551354,5811059124877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13068232837197,13084817042785), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13512361492254,13531652448080)⟩,⟨powerIntervalFromScaled (107528782656868637/1000000000000000000:ℚ) (373707410433,375575082395), powerIntervalFromScaled (196265942421850773/1000000000000000000:ℚ) (907194414636,910502700783)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10369907650641,10371692953132), powerIntervalFromScaled (52569184253/51394944000:ℚ) (10488197910788,10490567493329)⟩,⟨powerIntervalFromScaled (452080624085343613/1000000000000000000:ℚ) (3103209557481,3108721963015), powerIntervalFromScaled (487247729043281241/1000000000000000000:ℚ) (3465484478780,3471059070856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8463492764174,8470155321583), powerIntervalFromScaled (23985719489/25697472000:ℚ) (8640366799719,8646325002628)⟩,⟨powerIntervalFromScaled (636504873155443613/1000000000000000000:ℚ) (5138268237234,5143460164916), powerIntervalFromScaled (677889217689981241/1000000000000000000:ℚ) (5638182966044,5643085311334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13512361492254,13531652448080), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13737355609957,13758044507888)⟩,⟨powerIntervalFromScaled (125332922629443613/1000000000000000000:ℚ) (468390308288,470569969406), powerIntervalFromScaled (173002344881981241/1000000000000000000:ℚ) (753250083497,756210234462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (52569184253/51394944000:ℚ) (10488197910788,10490567493329), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10607194204432,10610157965661)⟩,⟨powerIntervalFromScaled (461263364345224499/1000000000000000000:ℚ) (3196561523942,3202095806930), powerIntervalFromScaled (497178589828107793/1000000000000000000:ℚ) (3570092272698,3575673850874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23985719489/25697472000:ℚ) (8640366799719,8646325002628), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8819174633917,8824403491499)⟩,⟨powerIntervalFromScaled (639838811761424499/1000000000000000000:ℚ) (5177986367124,5183157893684), powerIntervalFromScaled (681961700935007793/1000000000000000000:ℚ) (5688178919166,5693048504949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13737355609957,13758044507888), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820)⟩,⟨powerIntervalFromScaled (123636964729324499/1000000000000000000:ℚ) (459078423815,461228799359), powerIntervalFromScaled (172262819911207793/1000000000000000000:ℚ) (748509001102,751457716773)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10607194204432,10610157965661), powerIntervalFromScaled (3125461699/3023232000:ℚ) (10726896946953,10730464829635)⟩,⟨powerIntervalFromScaled (117747611607177681/250000000000000000:ℚ) (3296412317813,3301965425989), powerIntervalFromScaled (253825584588666709/500000000000000000:ℚ) (3681484038738,3687067947371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8819174633917,8824403491499), powerIntervalFromScaled (1630097441/1713164800:ℚ) (8999918510201,9004392818001)⟩,⟨powerIntervalFromScaled (160899411898027681/250000000000000000:ℚ) (5222884176779,5228032085751), powerIntervalFromScaled (343226563114416709/500000000000000000:ℚ) (5743482322813,5748314895778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13964305168721,13986421961820), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14193211839664,14216786660913)⟩,⟨powerIntervalFromScaled (30589565825227681/250000000000000000:ℚ) (452097417803,454225650136), powerIntervalFromScaled (85970036374216709/500000000000000000:ℚ) (746442893575,749386611614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125461699/3023232000:ℚ) (10726896946953,10730464829635), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10847306551765,10851488542606)⟩,⟨powerIntervalFromScaled (96252739811421561/200000000000000000:ℚ) (3402935916037,3408504051723), powerIntervalFromScaled (259333545572950371/500000000000000000:ℚ) (3799835985802,3805416772089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1713164800:ℚ) (8999918510201,9004392818001), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9182600653103,9186294994645)⟩,⟨powerIntervalFromScaled (129556610770641561/200000000000000000:ℚ) (5273023617495,5278144460327), powerIntervalFromScaled (345682467410550371/500000000000000000:ℚ) (5804158555339,5808949591345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14193211839664,14216786660913), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644)⟩,⟨powerIntervalFromScaled (24299701790661561/200000000000000000:ℚ) (447423011974,449536325926), powerIntervalFromScaled (86017800937400371/500000000000000000:ℚ) (747054244242,749999441960)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10847306551765,10851488542606), powerIntervalFromScaled (53696513513/51394944000:ℚ) (10968423430333,10973229559801)⟩,⟨powerIntervalFromScaled (98416982072578551/200000000000000000:ℚ) (3516312493431,3521891069422), powerIntervalFromScaled (132556986051867517/250000000000000000:ℚ) (3925329992330,3930901363663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9182600653103,9186294994645), powerIntervalFromScaled (24917203741/25697472000:ℚ) (9367223268585,9370112016954)⟩,⟨powerIntervalFromScaled (130479332929518551/200000000000000000:ℚ) (5328470924501,5333560994657), powerIntervalFromScaled (174174633518417517/250000000000000000:ℚ) (5870276961354,5875021640585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14424077282441,14449140443644), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14656903145406,14683485136115)⟩,⟨powerIntervalFromScaled (24211870546298551/200000000000000000:ℚ) (445041394727,447147079215), powerIntervalFromScaled (43137717784967517/250000000000000000:ℚ) (750354548247,753307720713)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (53696513513/51394944000:ℚ) (10968423430333,10973229559801), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11090247992197,11095688334337)⟩,⟨powerIntervalFromScaled (62931978717461729/125000000000000000:ℚ) (3636728169304,3642311764774), powerIntervalFromScaled (13558382071170549/25000000000000000:ℚ) (4058153369029,4063708150469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24917203741/25697472000:ℚ) (9367223268585,9370112016954), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9553788544372,9555845863764)⟩,⟨powerIntervalFromScaled (82180009599624229/125000000000000000:ℚ) (5389296614256,5394351921123), powerIntervalFromScaled (17561382475540549/25000000000000000:ℚ) (5941910834589,5946604016558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14656903145406,14683485136115), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224)⟩,⟨powerIntervalFromScaled (15130300993874229/125000000000000000:ℚ) (444949582286,447054972266), powerIntervalFromScaled (4337182783488049/25000000000000000:ℚ) (756364416784,759332054684)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11090247992197,11095688334337), powerIntervalFromScaled (54260178143/51394944000:ℚ) (11212780644985,11218865317242)⟩,⟨powerIntervalFromScaled (515378169566232853/1000000000000000000:ℚ) (3764374754899,3769957071387), powerIntervalFromScaled (554990629044880353/1000000000000000000:ℚ) (4198498623925,4204028715823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9553788544372,9555845863764), powerIntervalFromScaled (25382945867/25697472000:ℚ) (9742298650270,9743498497520)⟩,⟨powerIntervalFromScaled (662914851538432853/1000000000000000000:ℚ) (5455575471752,5460591714344), powerIntervalFromScaled (708636573827380353/1000000000000000000:ℚ) (6019137392726,6023773591152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14891691065774,14919822552224), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15128442669780,15158154493844)⟩,⟨powerIntervalFromScaled (121449251906032853/1000000000000000000:ℚ) (447155679357,449268137877), powerIntervalFromScaled (174846321687180353/1000000000000000000:ℚ) (765113617728,768102184862)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373)⟩ ![
    ⟨⟨powerIntervalFromScaled (54260178143/51394944000:ℚ) (11212780644985,11218865317242), powerIntervalFromScaled (108802188601/102789888000:ℚ) (11274312632342,11280723277214)⟩,⟨powerIntervalFromScaled (534057374842458049/1000000000000000000:ℚ) (3967186924422,3972753792547), powerIntervalFromScaled (555388785737425837/1000000000000000000:ℚ) (4202938942545,4208468135927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25382945867/25697472000:ℚ) (9742298650270,9743498497520), powerIntervalFromScaled (16999587599/17131648000:ℚ) (9837283687751,9838044968355)⟩,⟨powerIntervalFromScaled (678325205728358049/1000000000000000000:ℚ) (5643528598853,5648427473432), powerIntervalFromScaled (702436985208925837/1000000000000000000:ℚ) (5941682505389,5946375853589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15128442669780,15158154493844), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15247555358383,15278068971558)⟩,⟨powerIntervalFromScaled (134322805408058049/1000000000000000000:ℚ) (518741011880,521074280516), powerIntervalFromScaled (163822583257925837/1000000000000000000:ℚ) (695086836034,697903472875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (108802188601/102789888000:ℚ) (11274312632342,11280723277214), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11336021794437,11342760957479)⟩,⟨powerIntervalFromScaled (108104199471123711/200000000000000000:ℚ) (4038159375790,4043717081411), powerIntervalFromScaled (22481690997322259/40000000000000000:ℚ) (4277362758906,4282875839330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16999587599/17131648000:ℚ) (9837283687751,9838044968355), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932755738474,9933071864561)⟩,⟨powerIntervalFromScaled (136297981329483711/200000000000000000:ℚ) (5682379658056,5687253078027), powerIntervalFromScaled (28229806775686259/40000000000000000:ℚ) (5982973343243,5987636414354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15247555358383,15278068971558), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987)⟩,⟨powerIntervalFromScaled (26989763600963711/200000000000000000:ℚ) (522308321544,524652182201), powerIntervalFromScaled (6588720093158259/40000000000000000:ℚ) (700693843942,703524628564)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11336021794437,11342760957479), powerIntervalFromScaled (109365853231/102789888000:ℚ) (11397908181694,11404978413836)⟩,⟨powerIntervalFromScaled (547123513374412367/1000000000000000000:ℚ) (4111073370400,4116619693109), powerIntervalFromScaled (71104187423833891/125000000000000000:ℚ) (4353759044214,4359253542497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932755738474,9933071864561), powerIntervalFromScaled (3027323819/3023232000:ℚ) (10028579426957,10028715068764)⟩,⟨powerIntervalFromScaled (684749847881612367/1000000000000000000:ℚ) (5722489423728,5727336142039), powerIntervalFromScaled (88645013123371391/125000000000000000:ℚ) (6025692913182,6030324205034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15367159572837,15398482750987), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15487255513404,15519396054056)⟩,⟨powerIntervalFromScaled (135681749352412367/1000000000000000000:ℚ) (526494879832,528851123922), powerIntervalFromScaled (20714965193833891/125000000000000000:ℚ) (706983630680,709830204728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (109365853231/102789888000:ℚ) (11397908181694,11404978413836), powerIntervalFromScaled (54823842773/51394944000:ℚ) (11459971844423,11467375701961)⟩,⟨powerIntervalFromScaled (34616570200279281/62500000000000000:ℚ) (4185954936547,4191487528215), powerIntervalFromScaled (57576263904579249/100000000000000000:ℚ) (4432153550593,4437626867771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3023232000:ℚ) (10028579426957,10028715068764), powerIntervalFromScaled (8616229331/8565824000:ℚ) (10124567895396,10125161943877)⟩,⟨powerIntervalFromScaled (43005406188304281/62500000000000000:ℚ) (5763636837973,5768455721076), powerIntervalFromScaled (71269551451949249/100000000000000000:ℚ) (6070022396629,6074620226354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15487255513404,15519396054056), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15607843379684,15640809101972)⟩,⟨powerIntervalFromScaled (8532611450210531/62500000000000000:ℚ) (531306412521,533676826138), powerIntervalFromScaled (16682790587479249/100000000000000000:ℚ) (713962931916,716826926742)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267)⟩ ![
    ⟨⟨powerIntervalFromScaled (54823842773/51394944000:ℚ) (11459971844423,11467375701961), powerIntervalFromScaled (109929517861/102789888000:ℚ) (11522212832818,11529952877399)⟩,⟨powerIntervalFromScaled (112149205040873039/200000000000000000:ℚ) (4262830397130,4268346779206), powerIntervalFromScaled (582829872082989323/1000000000000000000:ℚ) (4512572306088,4518021710814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8616229331/8565824000:ℚ) (10124567895396,10125161943877), powerIntervalFromScaled (51930247049/51394944000:ℚ) (10221037508761,10222096628019)⟩,⟨powerIntervalFromScaled (138306330028473039/200000000000000000:ℚ) (5806221607369,5811011214120), powerIntervalFromScaled (716370266985689323/1000000000000000000:ℚ) (6116209648717,6120772092105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15607843379684,15640809101972), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15728923370629,15762722115222)⟩,⟨powerIntervalFromScaled (27493820284413039/200000000000000000:ℚ) (536749302907,539135665473), powerIntervalFromScaled (168042718556889323/1000000000000000000:ℚ) (721639056528,724522091694)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (109929517861/102789888000:ℚ) (11522212832818,11529952877399), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11584631196958,11592709995574)⟩,⟨powerIntervalFromScaled (283883207912331477/500000000000000000:ℚ) (4341726362559,4347223923382), powerIntervalFromScaled (590035374972162537/1000000000000000000:ℚ) (4595041607957,4600464233906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51930247049/51394944000:ℚ) (10221037508761,10222096628019), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10317988504982,10319519384351)⟩,⟨powerIntervalFromScaled (347542738473481477/500000000000000000:ℚ) (5850255169560,5855014006154), powerIntervalFromScaled (720152907377862537/1000000000000000000:ℚ) (6163870343810,6168395717855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15728923370629,15762722115222), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585)⟩,⟨powerIntervalFromScaled (69261942011781477/500000000000000000:ℚ) (542830585050,545234667934), powerIntervalFromScaled (169364321191062537/1000000000000000000:ℚ) (730019879700,732923561460)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11584631196958,11592709995574), powerIntervalFromScaled (110493182491/102789888000:ℚ) (11647226986809,11655647111782)⟩,⟨powerIntervalFromScaled (574926489646156577/1000000000000000000:ℚ) (4422669723787,4428145715901), powerIntervalFromScaled (37336207656378147/62500000000000000:ℚ) (4679588016053,4684980859341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10317988504982,10319519384351), powerIntervalFromScaled (698613189/685265920:ℚ) (10415421121040,10417430474997)⟩,⟨powerIntervalFromScaled (698748153324656577/1000000000000000000:ℚ) (5895749212037,5900475730346), powerIntervalFromScaled (45252724481228147/62500000000000000:ℚ) (6213016303761,6217502868412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15850495684537,15885135313585), powerIntervalFromScaled (64166217079/51394944000:ℚ) (15972560519066,16008048916135)⟩,⟨powerIntervalFromScaled (139686309210856577/1000000000000000000:ℚ) (549557935810,551981500914), powerIntervalFromScaled (10674554609009397/62500000000000000:ℚ) (739113835220,742039754975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (110493182491/102789888000:ℚ) (11647226986809,11655647111782), powerIntervalFromScaled (55387507403/51394944000:ℚ) (11710000252222,11718764281197)⟩,⟨powerIntervalFromScaled (58222643941671449/100000000000000000:ℚ) (4505687645452,4511139182933), powerIntervalFromScaled (30243094390681673/50000000000000000:ℚ) (4766238346342,4771598262954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/685265920:ℚ) (10415421121040,10417430474997), powerIntervalFromScaled (26314430119/25697472000:ℚ) (10513335592977,10515830161052)⟩,⟨powerIntervalFromScaled (70251985143121449/100000000000000000:ℚ) (5942715670390,5947408266300), powerIntervalFromScaled (36402123719526673/50000000000000000:ℚ) (6263659586118,6268105542663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (15972560519066,16008048916135), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16095118071232,16131463141243)⟩,⟨powerIntervalFromScaled (14095655341211449/100000000000000000:ℚ) (556939665755,559384464061), powerIntervalFromScaled (8616426729396673/50000000000000000:ℚ) (748929907027,751879639748)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508)⟩ ![
    ⟨⟨powerIntervalFromScaled (55387507403/51394944000:ℚ) (11710000252222,11718764281197), powerIntervalFromScaled (6532755713/6046464000:ℚ) (11772951042936,11782061558868)⟩,⟨powerIntervalFromScaled (294833228043663257/500000000000000000:ℚ) (4590807559142,4596231614936), powerIntervalFromScaled (153120810608062163/250000000000000000:ℚ) (4855019664533,4860343367760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26314430119/25697472000:ℚ) (10513335592977,10515830161052), powerIntervalFromScaled (52861731301/51394944000:ℚ) (10611732155903,10614718702594)⟩,⟨powerIntervalFromScaled (353200370857363257/500000000000000000:ℚ) (5991166726466,5995823738216), powerIntervalFromScaled (183037427089187163/250000000000000000:ℚ) (6315812482164,6320215971612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16095118071232,16131463141243), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16218168537417,16255378206584)⟩,⟨powerIntervalFromScaled (71167395657863257/500000000000000000:ℚ) (564984709009,567452479091), powerIntervalFromScaled (43492865132812163/250000000000000000:ℚ) (759477620081,762452722713)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (6532755713/6046464000:ℚ) (11772951042936,11782061558868), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11836079408578,11845538999720)⟩,⟨powerIntervalFromScaled (298623364423650281/500000000000000000:ℚ) (4678057156794,4683450560064), powerIntervalFromScaled (620243556298525831/1000000000000000000:ℚ) (4945959279829,4951243337720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52861731301/51394944000:ℚ) (10611732155903,10614718702594), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10710611044004,10714096358689)⟩,⟨powerIntervalFromScaled (355195496475200281/500000000000000000:ℚ) (6041114806462,6045734512972), powerIntervalFromScaled (736365445001825831/1000000000000000000:ℚ) (6369487514892,6373846616350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16218168537417,16255378206584), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142)⟩,⟨powerIntervalFromScaled (71910597952550281/500000000000000000:ℚ) (573702612149,576195078646), powerIntervalFromScaled (175721806850425831/1000000000000000000:ℚ) (770767030606,773769040438)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11836079408578,11845538999720), powerIntervalFromScaled (111620511751/102789888000:ℚ) (11899385398661,11909196658557)⟩,⟨powerIntervalFromScaled (75620930644681879/125000000000000000:ℚ) (4767464384203,4772823817688), powerIntervalFromScaled (628142997798722873/1000000000000000000:ℚ) (5039084738806,5044325571629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10710611044004,10714096358689), powerIntervalFromScaled (53327473427/51394944000:ℚ) (10809972490550,10813963387400)⟩,⟨powerIntervalFromScaled (89311346534144379/125000000000000000:ℚ) (6092572578910,6097153198117), powerIntervalFromScaled (740689834256122873/1000000000000000000:ℚ) (6424697436906,6429010165965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16341712113372,16379794329142), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16465748994219,16504711725213)⟩,⟨powerIntervalFromScaled (18176992311481879/125000000000000000:ℚ) (583103522229,585622394277), powerIntervalFromScaled (177579727319322873/1000000000000000000:ℚ) (782808715783,785839148787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (111620511751/102789888000:ℚ) (11899385398661,11909196658557), powerIntervalFromScaled (55951172033/51394944000:ℚ) (11962869062589,11973034590061)⟩,⟨powerIntervalFromScaled (612828790783372893/1000000000000000000:ℚ) (4859057434679,4864379432063), powerIntervalFromScaled (636181733794696643/1000000000000000000:ℚ) (5134423819429,5139617697140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53327473427/51394944000:ℚ) (10809972490550,10813963387400), powerIntervalFromScaled (5356034449/5139494400:ℚ) (10909816727902,10914320045797)⟩,⟨powerIntervalFromScaled (718700245209772893/1000000000000000000:ℚ) (6145552952605,6150092639790), powerIntervalFromScaled (745123024605796643/1000000000000000000:ℚ) (6481455228274,6485719535384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16465748994219,16504711725213), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16590279374460,16630130610413)⟩,⟨powerIntervalFromScaled (147119188748172893/1000000000000000000:ℚ) (593198174023,595745143648), powerIntervalFromScaled (179545374238896643/1000000000000000000:ℚ) (795613762936,798674112089)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604)⟩ ![
    ⟨⟨powerIntervalFromScaled (55951172033/51394944000:ℚ) (11962869062589,11973034590061), powerIntervalFromScaled (112184176381/102789888000:ℚ) (12026530449654,12037052848793)⟩,⟨powerIntervalFromScaled (620830949827102543/1000000000000000000:ℚ) (4952864742824,4958145686117), powerIntervalFromScaled (161089982412870619/250000000000000000:ℚ) (5232004525167,5237147564904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/5139494400:ℚ) (10909816727902,10914320045797), powerIntervalFromScaled (17931071851/17131648000:ℚ) (11010143987518,11015166589964)⟩,⟨powerIntervalFromScaled (723019575710002543/1000000000000000000:ℚ) (6200069074452,6204565920574), powerIntervalFromScaled (187416290780045619/250000000000000000:ℚ) (6539774094305,6543987863158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16590279374460,16630130610413), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16715303447979,16756051199677)⟩,⟨powerIntervalFromScaled (148931114738702543/1000000000000000000:ℚ) (603997876601,606574617072), powerIntervalFromScaled (45404724616095619/250000000000000000:ℚ) (809193758297,812285491865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (112184176381/102789888000:ℚ) (12026530449654,12037052848793), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12090369609036,12101251489191)⟩,⟨powerIntervalFromScaled (157243526189592321/250000000000000000:ℚ) (5048914978448,5054151095383), powerIntervalFromScaled (130535549853202393/200000000000000000:ℚ) (5331855079275,5336943242848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17931071851/17131648000:ℚ) (11010143987518,11015166589964), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11110954499965,11116503275006)⟩,⟨powerIntervalFromScaled (181862231544217321/250000000000000000:ℚ) (6256134327253,6260586357272), powerIntervalFromScaled (150863279095922393/200000000000000000:ℚ) (6599667463292,6603828509203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16715303447979,16756051199677), powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270)⟩,⟨powerIntervalFromScaled (37712970737617321/250000000000000000:ℚ) (615514499312,618122663451), powerIntervalFromScaled (36760089886702393/200000000000000000:ℚ) (823560775393,826685335193)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12090369609036,12101251489191), powerIntervalFromScaled (112747841011/102789888000:ℚ) (12154386589808,12165630565574)⟩,⟨powerIntervalFromScaled (637258436444735721/1000000000000000000:ℚ) (5147237040626,5152424402059), powerIntervalFromScaled (165283838773403419/250000000000000000:ℚ) (5434003919173,5439033010584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11110954499965,11116503275006), powerIntervalFromScaled (54258957679/51394944000:ℚ) (11212248494921,11218330355058)⟩,⟨powerIntervalFromScaled (731988457496335721/1000000000000000000:ℚ) (6313762327430,6318167498638), powerIntervalFromScaled (189769216500178419/250000000000000000:ℚ) (6661148984184,6665255052468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16840821408043,16882473707270), powerIntervalFromScaled (66029185583/51394944000:ℚ) (16966833447312,17009398346787)⟩,⟨powerIntervalFromScaled (152881658323435721/1000000000000000000:ℚ) (627760457283,630401675736), powerIntervalFromScaled (46522543798228419/250000000000000000:ℚ) (838727363132,841886162763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (112747841011/102789888000:ℚ) (12154386589808,12165630565574), powerIntervalFromScaled (56514836663/51394944000:ℚ) (12218581440932,12230190132144)⟩,⟨powerIntervalFromScaled (322842062090135313/500000000000000000:ℚ) (5247860051870,5252994569202), powerIntervalFromScaled (83716613521765829/125000000000000000:ℚ) (5538479690975,5543445353934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54258957679/51394944000:ℚ) (11212248494921,11218330355058), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11314026201187,11320648083295)⟩,⟨powerIntervalFromScaled (368319164532585313/500000000000000000:ℚ) (6372966922678,6377323123028), powerIntervalFromScaled (95493339707853329/125000000000000000:ℚ) (6724232524230,6728281288590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (16966833447312,17009398346787), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17093339757839,17136825331159)⟩,⟨powerIntervalFromScaled (77510302139385313/500000000000000000:ℚ) (640748696513,643424575982), powerIntervalFromScaled (23561027802965829/125000000000000000:ℚ) (854706533632,857900956684)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202)⟩ ![
    ⟨⟨powerIntervalFromScaled (56514836663/51394944000:ℚ) (12218581440932,12230190132144), powerIntervalFromScaled (113311505641/102789888000:ℚ) (12282954211261,12294930242978)⟩,⟨powerIntervalFromScaled (654251345715105033/1000000000000000000:ℚ) (5350813352464,5355890775074), powerIntervalFromScaled (339235284078836669/500000000000000000:ℚ) (5645311244133,5650208959603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11314026201187,11320648083295), powerIntervalFromScaled (10944939961/10278988800:ℚ) (11416287846688,11423456711935)⟩,⟨powerIntervalFromScaled (741398698819405033/1000000000000000000:ℚ) (6433762189588,6438067236020), powerIntervalFromScaled (384463046066086669/500000000000000000:ℚ) (6788932166572,6792921227474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17093339757839,17136825331159), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17220340531075,17264754872655)⟩,⟨powerIntervalFromScaled (157268882747405033/1000000000000000000:ℚ) (654492678664,657204800102), powerIntervalFromScaled (95497368233486669/500000000000000000:ℚ) (871511749866,874743148101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (113311505641/102789888000:ℚ) (12282954211261,12294930242978), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12347504949542,12359850952041)⟩,⟨powerIntervalFromScaled (13259205545641979/20000000000000000:ℚ) (5456126494910,5461142407596), powerIntervalFromScaled (687348493329494499/1000000000000000000:ℚ) (5754527626225,5759352709970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/10278988800:ℚ) (11416287846688,11423456711935), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11519033658488,11526756492251)⟩,⟨powerIntervalFromScaled (14925394465221979/20000000000000000:ℚ) (6496162431199,6500414067969), powerIntervalFromScaled (774015129786794499/1000000000000000000:ℚ) (6855262207806,6859189090868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17220340531075,17264754872655), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893)⟩,⟨powerIntervalFromScaled (3192533083937979/20000000000000000:ℚ) (669006365619,671756282385), powerIntervalFromScaled (193609861348094499/1000000000000000000:ℚ) (889156913165,892426604675)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12347504949542,12359850952041), powerIntervalFromScaled (113875170271/102789888000:ℚ) (12412233704412,12424952313176)⟩,⟨powerIntervalFromScaled (134362218724845861/200000000000000000:ℚ) (5563829238521,5568779058964), powerIntervalFromScaled (348183420316890793/500000000000000000:ℚ) (5866158077859,5870905678010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11519033658488,11526756492251), powerIntervalFromScaled (18396813977/17131648000:ℚ) (11622263862790,11630547674576)⟩,⟨powerIntervalFromScaled (150250311496845861/200000000000000000:ℚ) (6560182174514,6564378071520), powerIntervalFromScaled (389606984869590793/500000000000000000:ℚ) (6923237155494,6927099309870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17347835957873,17393187182893), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17475826228492,17522122472836)⟩,⟨powerIntervalFromScaled (32418815531645861/200000000000000000:ℚ) (684304203901,687093439876), powerIntervalFromScaled (98166869900340793/500000000000000000:ℚ) (907656350633,910965617975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (113875170271/102789888000:ℚ) (12412233704412,12424952313176), powerIntervalFromScaled (57078501293/51394944000:ℚ) (12477140524400,12490234380109)⟩,⟨powerIntervalFromScaled (680803968021041737/1000000000000000000:ℚ) (5673951544154,5678830520386), powerIntervalFromScaled (705525765697645557/1000000000000000000:ℚ) (5980232027710,5984897122348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18396813977/17131648000:ℚ) (11622263862790,11630547674576), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11725978684945,11734830508311)⟩,⟨powerIntervalFromScaled (756344355200841737/1000000000000000000:ℚ) (6625836167974,6629973919091), powerIntervalFromScaled (784522749859845557/1000000000000000000:ℚ) (6992871725669,6996666522434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17475826228492,17522122472836), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17604311532602,17651560952802)⟩,⟨powerIntervalFromScaled (164671310751741737/1000000000000000000:ℚ) (700401109017,703231156694), powerIntervalFromScaled (199166513289645557/1000000000000000000:ℚ) (927024802534,930374890840)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155)⟩ ![
    ⟨⟨powerIntervalFromScaled (57078501293/51394944000:ℚ) (12477140524400,12490234380109), powerIntervalFromScaled (114438834901/102789888000:ℚ) (12542225457930,12555697206450)⟩,⟨powerIntervalFromScaled (689939072313923621/1000000000000000000:ℚ) (5786523569061,5791326776954), powerIntervalFromScaled (142965084570739239/200000000000000000:ℚ) (6096779087686,6101356482431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11725978684945,11734830508311), powerIntervalFromScaled (55656184057/51394944000:ℚ) (11830178349462,11839605241934)⟩,⟨powerIntervalFromScaled (761548268765523621/1000000000000000000:ℚ) (6693139378897,6697216500301), powerIntervalFromScaled (157988321359839239/200000000000000000:ℚ) (7064180840289,7067905570828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17604311532602,17651560952802), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17733292059285,17781502832466)⟩,⟨powerIntervalFromScaled (167358509712323621/1000000000000000000:ℚ) (717312449805,720184768337), powerIntervalFromScaled (40421664406699239/200000000000000000:ℚ) (947277409674,950669524744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (114438834901/102789888000:ℚ) (12542225457930,12555697206450), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12607488553320,12621340845692)⟩,⟨powerIntervalFromScaled (174804144232640543/250000000000000000:ℚ) (5901575661880,5906298002645), powerIntervalFromScaled (362132982581260723/500000000000000000:ℚ) (6215829048212,6220313373837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55656184057/51394944000:ℚ) (11830178349462,11839605241934), powerIntervalFromScaled (232871063/214145600:ℚ) (11934863080010,11944872123005)⟩,⟨powerIntervalFromScaled (191715862299815543/250000000000000000:ℚ) (6762106990872,6766120919375), powerIntervalFromScaled (397735338004660723/500000000000000000:ℚ) (7137179624679,7140831499081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17733292059285,17781502832466), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863)⟩,⟨powerIntervalFromScaled (42538957353365543/250000000000000000:ℚ) (735054032837,737970046060), powerIntervalFromScaled (102579652513510723/500000000000000000:ℚ) (968429700845,971865007222)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12607488553320,12621340845692), powerIntervalFromScaled (115002499531/102789888000:ℚ) (12672929858781,12687165351213)⟩,⟨powerIntervalFromScaled (70863665091011747/100000000000000000:ℚ) (6019138357767,6023774555472), powerIntervalFromScaled (733847544433987991/1000000000000000000:ℚ) (6337411873642,6341797583692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11934863080010,11944872123005), powerIntervalFromScaled (56121926183/51394944000:ℚ) (12040033099427,12050631398173)⟩,⟨powerIntervalFromScaled (77229004621411747/100000000000000000:ℚ) (6832754401147,6836702492531), powerIntervalFromScaled (801110091764987991/1000000000000000000:ℚ) (7211883404950,7215459550399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17862767997043,17911948320863), powerIntervalFromScaled (22630718029/17131648000:ℚ) (17992739533797,18042897626396)⟩,⟨powerIntervalFromScaled (17306342339181747/100000000000000000:ℚ) (753642086952,756603181378), powerIntervalFromScaled (208319600061687991/1000000000000000000:ℚ) (990497580350,993977199371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (115002499531/102789888000:ℚ) (12672929858781,12687165351213), powerIntervalFromScaled (57642165923/51394944000:ℚ) (12738549422418,12753170776275)⟩,⟨powerIntervalFromScaled (359099730962825361/500000000000000000:ℚ) (6139242373632,6143786972730), powerIntervalFromScaled (5948562489991041/8000000000000000:ℚ) (6461557697793,6465839066224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56121926183/51394944000:ℚ) (12040033099427,12050631398173), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12145688629727,12156883313187)⟩,⟨powerIntervalFromScaled (388914104117225361/500000000000000000:ℚ) (6905097217954,6908976745303), powerIntervalFromScaled (6454879897474241/8000000000000000:ℚ) (7288307705403,7291805164569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (17992739533797,18042897626396), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18123206856895,18174350956836)⟩,⟨powerIntervalFromScaled (88040721934775361/500000000000000000:ℚ) (773093247959,776100770742), powerIntervalFromScaled (1692714749978241/8000000000000000:ℚ) (1013497315660,1017022323495)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235)⟩ ![
    ⟨⟨powerIntervalFromScaled (57642165923/51394944000:ℚ) (12738549422418,12753170776275), powerIntervalFromScaled (115566164161/102789888000:ℚ) (12804347292234,12819357174025)⟩,⟨powerIntervalFromScaled (727905176308269597/1000000000000000000:ℚ) (6261918603537,6266365966411), powerIntervalFromScaled (150686882995864743/200000000000000000:ℚ) (6588296819601,6592467938436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12145688629727,12156883313187), powerIntervalFromScaled (18862556103/17131648000:ℚ) (12251829892103,12263628112898)⟩,⟨powerIntervalFromScaled (783478082420969597/1000000000000000000:ℚ) (6979151257856,6982959409896), powerIntervalFromScaled (162544098849684743/200000000000000000:ℚ) (7366468245908,7369883975352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18123206856895,18174350956836), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18254170153114,18306308519329)⟩,⟨powerIntervalFromScaled (179210041777869597/1000000000000000000:ℚ) (793424543565,796479800438), powerIntervalFromScaled (42993734306324743/200000000000000000:ℚ) (1037445525211,1041016950889)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (115566164161/102789888000:ℚ) (12804347292234,12819357174025), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12870323516125,12885724597498)⟩,⟨powerIntervalFromScaled (368876979534239937/500000000000000000:ℚ) (6387198114184,6391542418707), powerIntervalFromScaled (38172000190434231/50000000000000000:ℚ) (6717659698891,6721714475882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18862556103/17131648000:ℚ) (12251829892103,12263628112898), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12358457106940,12370866041269)⟩,⟨powerIntervalFromScaled (394619907345689937/500000000000000000:ℚ) (7054932543040,7058666422472), powerIntervalFromScaled (40934587191089231/50000000000000000:ℚ) (7446380939289,7449711807861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18254170153114,18306308519329), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18385629608662,18438770520398)⟩,⟨powerIntervalFromScaled (91224683389239937/500000000000000000:ℚ) (814653378560,817757631758), powerIntervalFromScaled (10922885886034231/50000000000000000:ℚ) (1062359166407,1065977989821)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12870323516125,12885724597498), powerIntervalFromScaled (58205830553/51394944000:ℚ) (13002811217202,13019002733173)⟩,⟨powerIntervalFromScaled (185268252640615657/250000000000000000:ℚ) (6429596873117,6433905452174), powerIntervalFromScaled (197622921562078037/250000000000000000:ℚ) (7071432573577,7075150117494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12358457106940,12370866041269), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12573170271505,12586822255440)⟩,⟨powerIntervalFromScaled (196072764583940657/250000000000000000:ℚ) (6989827984601,6993625747616), powerIntervalFromScaled (210419581791703037/250000000000000000:ℚ) (7756581918469,7759571191632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18385629608662,18438770520398), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18650037739767,18705208661270)⟩,⟨powerIntervalFromScaled (43113104438190657/250000000000000000:ℚ) (749723592023,752675241576), powerIntervalFromScaled (59740269248653037/250000000000000000:ℚ) (1212538375782,1216424796619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (58205830553/51394944000:ℚ) (13002811217202,13019002733173), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13136012906756,13153005605303)⟩,⟨powerIntervalFromScaled (190362785732767251/250000000000000000:ℚ) (6691881230106,6695959494345), powerIntervalFromScaled (811531290514283617/1000000000000000000:ℚ) (7350586375204,7354018813915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12573170271505,12586822255440), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12789829870481,12804753889889)⟩,⟨powerIntervalFromScaled (199069078618117251/250000000000000000:ℚ) (7147836374645,7151477518215), powerIntervalFromScaled (854495385083983617/1000000000000000000:ℚ) (7931305175039,7934093717437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18650037739767,18705208661270), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345)⟩,⟨powerIntervalFromScaled (44846250381717251/250000000000000000:ℚ) (794566527026,797624441378), powerIntervalFromScaled (246808638257783617/1000000000000000000:ℚ) (1271684804401,1275668648481)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13136012906756,13153005605303), powerIntervalFromScaled (58769495183/51394944000:ℚ) (13269928964256,13287733634094)⟩,⟨powerIntervalFromScaled (782404115683935139/1000000000000000000:ℚ) (6965055014259,6968876844781), powerIntervalFromScaled (833139748120960417/1000000000000000000:ℚ) (7640879982936,7643998906752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12789829870481,12804753889889), powerIntervalFromScaled (232871063/205579776:ℚ) (13008437638333,13024662865015)⟩,⟨powerIntervalFromScaled (808711192591835139/1000000000000000000:ℚ) (7312967929754,7316439739086), powerIntervalFromScaled (867758051748460417/1000000000000000000:ℚ) (8113415183642,8115988304270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18916432728673,18973667019345), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19184816044994,19244147224812)⟩,⟨powerIntervalFromScaled (186762756612135139/1000000000000000000:ℚ) (843199259486,846368074868), powerIntervalFromScaled (255097765929260417/1000000000000000000:ℚ) (1335134367641,1339218080126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (58769495183/51394944000:ℚ) (13269928964256,13287733634094), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13404559767546,13423187237976)⟩,⟨powerIntervalFromScaled (401966596986344053/500000000000000000:ℚ) (7249374085160,7252911782818), powerIntervalFromScaled (427659093174429789/500000000000000000:ℚ) (7942564358395,7945339764305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13008437638333,13024662865015), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13228995297122,13246551087634)⟩,⟨powerIntervalFromScaled (410798404503444053/500000000000000000:ℚ) (7485359289631,7488648293997), powerIntervalFromScaled (440733659470579789/500000000000000000:ℚ) (8303048920255,8305391139355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19184816044994,19244147224812), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19455189149610,19516650898277)⟩,⟨powerIntervalFromScaled (97293413971294053/500000000000000000:ℚ) (895777967043,899061889564), powerIntervalFromScaled (131914739137529789/500000000000000000:ℚ) (1403036493351,1407222012268)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13404559767546,13423187237976), powerIntervalFromScaled (59333159813/51394944000:ℚ) (13539905692861,13559366833616)⟩,⟨powerIntervalFromScaled (826039624092892541/1000000000000000000:ℚ) (7545096605430,7548320853440), powerIntervalFromScaled (13719808058773573/15625000000000000:ℚ) (8255892570535,8258292826874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13228995297122,13246551087634), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13451504556690,13470420451186)⟩,⟨powerIntervalFromScaled (834934262335892541/1000000000000000000:ℚ) (7665150100882,7668242047302), powerIntervalFromScaled (13994127543811073/15625000000000000:ℚ) (8500346090331,8502441114359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19455189149610,19516650898277), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19727553494771,19791179650882)⟩,⟨powerIntervalFromScaled (202858342366292541/1000000000000000000:ℚ) (952463325327,955866095441), powerIntervalFromScaled (4265699649298573/15625000000000000:ℚ) (1475544646971,1479833370993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (59333159813/51394944000:ℚ) (13539905692861,13559366833616), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (848724634064689759/1000000000000000000:ℚ) (7852482928063,7855362755109), powerIntervalFromScaled (450694715357062769/500000000000000000:ℚ) (8581119692919,8583111504523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13451504556690,13470420451186), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (848724634064689759/1000000000000000000:ℚ) (7852482928063,7855362755109), powerIntervalFromScaled (455114772165612769/500000000000000000:ℚ) (8705449046473,8707279743216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19727553494771,19791179650882), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (211578409215589759/1000000000000000000:ℚ) (1013420118448,1016944975275), powerIntervalFromScaled (141312325261562769/500000000000000000:ℚ) (1552816042156,1557208798402)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T18Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T18Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T18Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T18Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T18Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T18Pack4Fast.wy smallRowParametersB1T18Pack4Fast.wz smallRowParametersB1T18Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T19Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9095572273129/8000000000000:ℚ),(2634748273129/8000000000000:ℚ),(-2283/40000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4512422403208,4529391799280), powerIntervalFromScaled (28611583/66920500:ℚ) (1650757748227,1664843892808)⟩,⟨powerIntervalFromScaled (82537887411237231/500000000000000000:ℚ) (702938219370,705774647922), powerIntervalFromScaled (967827979103643423/1000000000000000000:ℚ) (9529441523058,9530138189537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (85843723/377904000:ℚ) (431929988794,438379349115)⟩,⟨powerIntervalFromScaled (21596499439587231/500000000000000000:ℚ) (97429355809,98116130852), powerIntervalFromScaled (707413888178343423/1000000000000000000:ℚ) (6003836182411,6008483791125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (31885837/160609200:ℚ) (324634067974,329925451648)⟩,⟨powerIntervalFromScaled (16231703398587231/500000000000000000:ℚ) (63957821776,64449788531), powerIntervalFromScaled (707413888178343423/1000000000000000000:ℚ) (6003836182411,6008483791125)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1650757748227,1664843892808), powerIntervalFromScaled (44982853/267682000:ℚ) (227985378935,232088016873)⟩,⟨powerIntervalFromScaled (535921879639537463/1000000000000000000:ℚ) (3987618182514,3993182608841), powerIntervalFromScaled (1034752786347642591/1000000000000000000:ℚ) (10515622884987,10516426010609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (431929988794,438379349115), powerIntervalFromScaled (3978399/1070728000:ℚ) (70544287,74603907)⟩,⟨powerIntervalFromScaled (513115881355337463/1000000000000000000:ℚ) (3740044852296,3745627925889), powerIntervalFromScaled (912106331978342591/1000000000000000000:ℚ) (8731918525108,8733714572233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (324634067974,329925451648), powerIntervalFromScaled (12240313/200761500:ℚ) (26572819285,27326657473)⟩,⟨powerIntervalFromScaled (510390675998737463/1000000000000000000:ℚ) (3710803928827,3716387594587), powerIntervalFromScaled (901260942231642591/1000000000000000000:ℚ) (8579316845545,8581310973432)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB1T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (227985378935,232088016873), powerIntervalFromScaled (12240313/133841000:ℚ) (62769851791,64289355167)⟩,⟨powerIntervalFromScaled (860035041604890937/1000000000000000000:ℚ) (8007208644276,8009908160506), powerIntervalFromScaled (43648786514253879/40000000000000000:ℚ) (11370911729572,11373131018421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (70544287,74603907), powerIntervalFromScaled (1507084079/6424368000:ℚ) (462435314398,469189107712)⟩,⟨powerIntervalFromScaled (819545066350390937/1000000000000000000:ℚ) (7457823499816,7461142110631), powerIntervalFromScaled (42720152269613879/40000000000000000:ℚ) (11016674980333,11018295419231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (26572819285,27326657473), powerIntervalFromScaled (257351689/803046000:ℚ) (895916616090,906170094171)⟩,⟨powerIntervalFromScaled (775846967704490937/1000000000000000000:ℚ) (6879188918128,6883093133103), powerIntervalFromScaled (42614143169621879/40000000000000000:ℚ) (10976465795651,10978019344516)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (62769851791,64289355167), powerIntervalFromScaled (167385983/1070728000:ℚ) (195598106321,199261890600)⟩,⟨powerIntervalFromScaled (41890063295052441/40000000000000000:ℚ) (10703087010293,10704191763894), powerIntervalFromScaled (544491302904034951/500000000000000000:ℚ) (11336621626672,11338782204335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (462435314398,469189107712), powerIntervalFromScaled (7511550001/25697472000:ℚ) (737189297060,746312352145)⟩,⟨powerIntervalFromScaled (39701861448872441/40000000000000000:ℚ) (9890335179423,9890500595618), powerIntervalFromScaled (524508029773684951/500000000000000000:ℚ) (10729637057612,10730784935889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (895916616090,906170094171), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1324341679719,1337031245691)⟩,⟨powerIntervalFromScaled (37338985874688441/40000000000000000:ℚ) (9035103014139,9036493601837), powerIntervalFromScaled (502833964689084951/500000000000000000:ℚ) (10083526205556,10083653612595)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (195598106321,199261890600), powerIntervalFromScaled (80847089/428291200:ℚ) (291716840008,296621241373)⟩,⟨powerIntervalFromScaled (532525010082415363/500000000000000000:ℚ) (10971863213743,10973409120258), powerIntervalFromScaled (1086096451194359093/1000000000000000000:ℚ) (11292431081841,11294516229691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (737189297060,746312352145), powerIntervalFromScaled (16506313687/51394944000:ℚ) (900050666182,910331688508)⟩,⟨powerIntervalFromScaled (501839487725665363/500000000000000000:ℚ) (10054190361220,10054272900337), powerIntervalFromScaled (1031937332120459093/1000000000000000000:ℚ) (10473541823760,10474277936961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1324341679719,1337031245691), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1571857778286,1585636929770)⟩,⟨powerIntervalFromScaled (468074225662565363/500000000000000000:ℚ) (9073273939734,9074612377047), powerIntervalFromScaled (973222093854559093/1000000000000000000:ℚ) (9607827799342,9608410811184)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (291716840008,296621241373), powerIntervalFromScaled (118424731/535364000:ℚ) (408283354805,414489699379)⟩,⟨powerIntervalFromScaled (106379446021080849/100000000000000000:ℚ) (10952832907521,10954347246388), powerIntervalFromScaled (108478931436133667/100000000000000000:ℚ) (11272435432033,11274486535275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (900050666182,910331688508), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1080166329389,1091565100340)⟩,⟨powerIntervalFromScaled (99608692011470849/100000000000000000:ℚ) (9942377317016,9942464462254), powerIntervalFromScaled (102395593174393667/100000000000000000:ℚ) (10354542620761,10355090628120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1571857778286,1585636929770), powerIntervalFromScaled (144618763/321218400:ℚ) (1841871649662,1856628962456)⟩,⟨powerIntervalFromScaled (91958053390310849/100000000000000000:ℚ) (8837587686014,8839244200499), powerIntervalFromScaled (95677522053353667/100000000000000000:ℚ) (9369471487253,9370397060355)⟩⟩]))) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (408283354805,414489699379), powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255)⟩,⟨powerIntervalFromScaled (250975971582004207/250000000000000000:ℚ) (10057506284086,10057593888244), powerIntervalFromScaled (543430832259862769/500000000000000000:ℚ) (11304142040892,11306247152851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1080166329389,1091565100340), powerIntervalFromScaled (747574441/1606092000:ℚ) (1976578808714,1991752150010)⟩,⟨powerIntervalFromScaled (228624326963129207/250000000000000000:ℚ) (8765677317216,8767428996414), powerIntervalFromScaled (509836683530662769/500000000000000000:ℚ) (10290871367460,10291319580598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1841871649662,1856628962456), powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857)⟩,⟨powerIntervalFromScaled (199218206566954207/250000000000000000:ℚ) (7155730151625,7159363331020), powerIntervalFromScaled (471751417517012769/500000000000000000:ℚ) (9178530735876,9179724110872)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T19Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255), powerIntervalFromScaled (10212974/16730125:ℚ) (3512242111744,3529619705394)⟩,⟨powerIntervalFromScaled (3873640147303/5000000000000:ℚ) (6864570622700,6868488702014), powerIntervalFromScaled (43183079298815559/40000000000000000:ℚ) (11192813942720,11194730018632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1976578808714,1991752150010), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4642741067447,4659574733743)⟩,⟨powerIntervalFromScaled (6617325266257/10000000000000:ℚ) (5441239935315,5446264731128), powerIntervalFromScaled (39621773907691559/40000000000000000:ℚ) (9860942761642,9861152200682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3150785280802,3167996965857), powerIntervalFromScaled (674132563/803046000:ℚ) (6900655562831,6912741261501)⟩,⟨powerIntervalFromScaled (4364158738499/10000000000000:ℚ) (2946030828579,2951496703650), powerIntervalFromScaled (34924948019339559/40000000000000000:ℚ) (8187467801512,8189951544804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3512242111744,3529619705394), powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709)⟩,⟨powerIntervalFromScaled (17682340478402121/40000000000000000:ℚ) (3002345618841,3007829593349), powerIntervalFromScaled (1037691811704009063/1000000000000000000:ℚ) (10559608548696,10560481993593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4642741067447,4659574733743), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8519528474243,8525969746491)⟩,⟨powerIntervalFromScaled (13390886567274121/40000000000000000:ℚ) (1993021850820,1997903465429), powerIntervalFromScaled (924641916133709063/1000000000000000000:ℚ) (8909376463699,8910937090328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6900655562831,6912741261501), powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (698850466595309063/1000000000000000000:ℚ) (5897021669574,5901747276280)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709), powerIntervalFromScaled (151167271/133841000:ℚ) (12928637128118,12944385317016)⟩,⟨powerIntervalFromScaled (92673071231557409/1000000000000000000:ℚ) (300163641107,301764048405), powerIntervalFromScaled (997983636352662537/1000000000000000000:ℚ) (9970294343219,9970339331329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8519528474243,8525969746491), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13629790893212,13649809255639)⟩,⟨powerIntervalFromScaled (22130677369257409/1000000000000000000:ℚ) (36360681015,36671766679), powerIntervalFromScaled (890303810829662537/1000000000000000000:ℚ) (8426024209807,8428213175430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12203365977315,12214888078002), powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527434020030442591/1000000000000000000:ℚ) (3894881696674,3900455918925)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12928637128118,12944385317016), powerIntervalFromScaled (674132563/535364000:ℚ) (16263082252074,16300608613803)⟩,⟨powerIntervalFromScaled (110430339444056577/1000000000000000000:ℚ) (388665331554,390584508585), powerIntervalFromScaled (342812399071860723/500000000000000000:ℚ) (5733270094997,5738109563675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13629790893212,13649809255639), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16655606086798,16695925205054)⟩,⟨powerIntervalFromScaled (70898680318956577/1000000000000000000:ℚ) (202263210393,203463418070), powerIntervalFromScaled (307754710817160723/500000000000000000:ℚ) (4890417532077,4895726107853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19086892223599,19145456229636), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23138079218890,23230254798588)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (582534279034443423/1000000000000000000:ℚ) (4509199414991,4514649866575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16263082252074,16300608613803), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (314535887396412769/500000000000000000:ℚ) (5050070613076,5055306173707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16655606086798,16695925205054), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (294909695660212769/500000000000000000:ℚ) (4592562630738,4597986094559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23138079218890,23230254798588), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (29213960944387231/500000000000000000:ℚ) (152082892596,153051513520), powerIntervalFromScaled (79607584659608253/100000000000000000:ℚ) (7145184166423,7148827982890)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB1T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T19Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T19Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4512422403208,4529391799280), powerIntervalFromScaled (829583349/1070728000:ℚ) (5821882518250,5836757213918)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (291837860696012769/500000000000000000:ℚ) (4522228424795,4527674811386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3086940199399,3104102846981)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323861129618743423/1000000000000000000:ℚ) (1898022681987,1902812556341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (322836769/535364000:ℚ) (3422218348048,3439571780108)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171978589005512769/500000000000000000:ℚ) (2074140659877,2079095154924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5821882518250,5836757213918), powerIntervalFromScaled (461763727/535364000:ℚ) (7308593026663,7319409960604)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (286080145241842591/1000000000000000000:ℚ) (1580880193011,1585309271290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3086940199399,3104102846981), powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657)⟩,⟨powerIntervalFromScaled (55000130380337463/1000000000000000000:ℚ) (139116838511,140021801830), powerIntervalFromScaled (559574377126942591/1000000000000000000:ℚ) (4249708645773,4255227944488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3422218348048,3439571780108), powerIntervalFromScaled (120138137/160609200:ℚ) (5403687247460,5419398669897)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (526046562262042591/1000000000000000000:ℚ) (3879789484320,3885364986039)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7308593026663,7319409960604), powerIntervalFromScaled (3788053921/4282912000:ℚ) (7708240254794,7717710301898)⟩,⟨powerIntervalFromScaled (94692946931790937/1000000000000000000:ℚ) (309856144153,311493214908), powerIntervalFromScaled (201368304589629217/1000000000000000000:ℚ) (942169588869,945551167172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4981460319026,4997861743914)⟩,⟨powerIntervalFromScaled (366677802730190937/1000000000000000000:ℚ) (2279210517199,2284328181832), powerIntervalFromScaled (475796140478329217/1000000000000000000:ℚ) (3346107056615,3351667815045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5403687247460,5419398669897), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5973918624548,5988453520099)⟩,⟨powerIntervalFromScaled (267618625111690937/1000000000000000000:ℚ) (1432837907404,1437066517046), powerIntervalFromScaled (391858882509929217/1000000000000000000:ℚ) (2513623150122,2518893123242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (3788053921/4282912000:ℚ) (7708240254794,7717710301898), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8119144246305,8127127921786)⟩,⟨powerIntervalFromScaled (2947306799748281/25000000000000000:ℚ) (427987411237,430037890643), powerIntervalFromScaled (107946475099510959/500000000000000000:ℚ) (1044026843889,1047610877881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4981460319026,4997861743914), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5417923205677,5433608585490)⟩,⟨powerIntervalFromScaled (9681105140488281/25000000000000000:ℚ) (2470114707120,2475359015436), powerIntervalFromScaled (244285471887910959/500000000000000000:ℚ) (3479364868311,3484940659879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5973918624548,5988453520099), powerIntervalFromScaled (878544601/1070728000:ℚ) (6574450612168,6587469549761)⟩,⟨powerIntervalFromScaled (6796452729810781/25000000000000000:ℚ) (1466418970187,1470695008423), powerIntervalFromScaled (194662556611810959/500000000000000000:ℚ) (2489703833665,2494959839959)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8119144246305,8127127921786), powerIntervalFromScaled (7857940157/8565824000:ℚ) (8328827913239,8336015111888)⟩,⟨powerIntervalFromScaled (30345191323512283/200000000000000000:ℚ) (620778413684,623400831169), powerIntervalFromScaled (3970989771401429/20000000000000000:ℚ) (922794841073,926136067253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5417923205677,5433608585490), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5643427509746,5658677171714)⟩,⟨powerIntervalFromScaled (83891950126992283/200000000000000000:ℚ) (2778884706212,2784287118085), powerIntervalFromScaled (9373431852657429/20000000000000000:ℚ) (3272519172886,3278068199318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6574450612168,6587469549761), powerIntervalFromScaled (431016251/513949440:ℚ) (6886131081796,6898259902275)⟩,⟨powerIntervalFromScaled (59100295515772283/200000000000000000:ℚ) (1658212035060,1662737324820), powerIntervalFromScaled (7060377039675429/20000000000000000:ℚ) (2155182768318,2160205264443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (7857940157/8565824000:ℚ) (8328827913239,8336015111888), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8541338144402,8547692821435)⟩,⟨powerIntervalFromScaled (7721806793502179/50000000000000000:ℚ) (637191164306,639857590140), powerIntervalFromScaled (12439242685976839/62500000000000000:ℚ) (926073892290,929421990919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5643427509746,5658677171714), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5873795404129,5888556151436)⟩,⟨powerIntervalFromScaled (21017490143497179/50000000000000000:ℚ) (2787580152947,2792986234813), powerIntervalFromScaled (29222995207808089/62500000000000000:ℚ) (3261166765940,3266713760383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6886131081796,6898259902275), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7205447994659,7216596085818)⟩,⟨powerIntervalFromScaled (14377290471587179/50000000000000000:ℚ) (1592832455211,1597276772186), powerIntervalFromScaled (21456097882495589/62500000000000000:ℚ) (2068280590358,2073229984174)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8541338144402,8547692821435), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8756678973801,8762164700896)⟩,⟨powerIntervalFromScaled (154573641926023191/1000000000000000000:ℚ) (638027560764,640696211913), powerIntervalFromScaled (196949637139589277/1000000000000000000:ℚ) (911856215473,915174387336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5873795404129,5888556151436), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6109037916377,6123255521740)⟩,⟨powerIntervalFromScaled (418464559841623191/1000000000000000000:ℚ) (2769172448903,2774570712813), powerIntervalFromScaled (463703911166889277/1000000000000000000:ℚ) (3221521424668,3227060851299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7205447994659,7216596085818), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7532420970329,7542495869710)⟩,⟨powerIntervalFromScaled (276540525044623191/1000000000000000000:ℚ) (1503797941309,1508125399604), powerIntervalFromScaled (330538652113889277/1000000000000000000:ℚ) (1955984905872,1960831590259)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8756678973801,8762164700896), powerIntervalFromScaled (952094167/1007744000:ℚ) (8865412112031,8870449584649)⟩,⟨powerIntervalFromScaled (163060540767258883/1000000000000000000:ℚ) (690326440441,693131011740), powerIntervalFromScaled (23019754159883421/125000000000000000:ℚ) (825923455979,829053377450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6109037916377,6123255521740), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6228490550928,6242415932176)⟩,⟨powerIntervalFromScaled (425863906014558883/1000000000000000000:ℚ) (2841644898985,2847072880865), powerIntervalFromScaled (56115267377683421/125000000000000000:ℚ) (3071306560612,3076810519091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7532420970329,7542495869710), powerIntervalFromScaled (267237269/302323200:ℚ) (7698784513477,7708287573698)⟩,⟨powerIntervalFromScaled (279276741862358883/1000000000000000000:ℚ) (1525780309012,1530137345909), powerIntervalFromScaled (38322979203283421/125000000000000000:ℚ) (1750683598528,1755316764662)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (601797207928,609828165784), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (952094167/1007744000:ℚ) (8865412112031,8870449584649), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8974854393715,8979434362550)⟩,⟨powerIntervalFromScaled (20122106414713013/125000000000000000:ℚ) (677363709732,680135172082), powerIntervalFromScaled (7258785998637879/40000000000000000:ℚ) (808213828870,811303309414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6228490550928,6242415932176), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715)⟩,⟨powerIntervalFromScaled (52830222012650513/125000000000000000:ℚ) (2810011958551,2815427318243), powerIntervalFromScaled (17806472243049879/40000000000000000:ℚ) (3033462981093,3038956267271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7698784513477,7708287573698), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7867069266436,7875976691771)⟩,⟨powerIntervalFromScaled (33915327299450513/125000000000000000:ℚ) (1462163545656,1466433638885), powerIntervalFromScaled (11925296392853879/40000000000000000:ℚ) (1680018330003,1684569748566)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8974854393715,8979434362550), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9195868355609,9199505381334)⟩,⟨powerIntervalFromScaled (5889089332116441/40000000000000000:ℚ) (593840398517,596389146831), powerIntervalFromScaled (92619520318710369/500000000000000000:ℚ) (833079265602,836225363311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6594190010957,6607154603132)⟩,⟨powerIntervalFromScaled (16258492444924441/40000000000000000:ℚ) (2652905852086,2658250394613), powerIntervalFromScaled (223903945301160369/500000000000000000:ℚ) (3060077162441,3065578028319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7867069266436,7875976691771), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8209411792644,8217055671189)⟩,⟨powerIntervalFromScaled (9818888172696441/40000000000000000:ℚ) (1261548342180,1265515792213), powerIntervalFromScaled (148008776682660369/500000000000000000:ℚ) (1662482266983,1667012707542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9195868355609,9199505381334), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9419724771019,9422381295646)⟩,⟨powerIntervalFromScaled (1397977332553507/10000000000000000:ℚ) (550204182848,552629612846), powerIntervalFromScaled (87836377713134951/500000000000000000:ℚ) (770449929108,773451186608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6594190010957,6607154603132), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6844120772844,6856373505828)⟩,⟨powerIntervalFromScaled (3963985122371507/10000000000000000:ℚ) (2556661641100,2561955877252), powerIntervalFromScaled (217920294945734951/500000000000000000:ℚ) (2940308652296,2945772597383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8209411792644,8217055671189), powerIntervalFromScaled (397992053/428291200:ℚ) (8559467123808,8565749620633)⟩,⟨powerIntervalFromScaled (2254609007566507/10000000000000000:ℚ) (1112935328392,1116647662697), powerIntervalFromScaled (137159205861384951/500000000000000000:ℚ) (1486021454691,1490324637069)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9419724771019,9422381295646), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875980413942,9876561786453)⟩,⟨powerIntervalFromScaled (53527982828415363/500000000000000000:ℚ) (371287914540,373147170701), powerIntervalFromScaled (17198852126023667/100000000000000000:ℚ) (746752925811,749697394330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6844120772844,6856373505828), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7358743447935,7369396890151)⟩,⟨powerIntervalFromScaled (178886227643515363/500000000000000000:ℚ) (2198093647688,2203150265091), powerIntervalFromScaled (42954892107773667/100000000000000000:ℚ) (2877961436176,2883403250624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8559467123808,8565749620633), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9282788900213,9286048215607)⟩,⟨powerIntervalFromScaled (83053661370715363/500000000000000000:ℚ) (709422220397,712274893175), powerIntervalFromScaled (25801428598133667/100000000000000000:ℚ) (1357694097285,1361812202927)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875980413942,9876561786453), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (7848905442579207/250000000000000000:ℚ) (60881419541,61354309602), powerIntervalFromScaled (70045979303012769/500000000000000000:ℚ) (551911830416,554342182670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7358743447935,7369396890151), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (195907827603362769/500000000000000000:ℚ) (2513214459009,2518484196398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9282788900213,9286048215607), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (7848905442579207/250000000000000000:ℚ) (60881419541,61354309602), powerIntervalFromScaled (99705554989462769/500000000000000000:ℚ) (928703335535,932056932371)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (157737445197/1000000000000:ℚ) (657368843389,660088493239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869)⟩,⟨powerIntervalFromScaled (413024425131/10000000000000:ℚ) (91209497897,91861620240), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3002886340417/10000000000000:ℚ) (1697958205357,1702530797388)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13372618684605,13391050360234)⟩,⟨powerIntervalFromScaled (59316007244023191/1000000000000000000:ℚ) (155502292345,156487414104), powerIntervalFromScaled (6069435887697879/40000000000000000:ℚ) (620838361435,623460940852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11510637527315,11518314927781)⟩,⟨powerIntervalFromScaled (1421505842114121/40000000000000000:ℚ) (73082138007,73629394989), powerIntervalFromScaled (138626850962676809/1000000000000000000:ℚ) (543425413684,545831224263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15193175385057,15223322394777)⟩,⟨powerIntervalFromScaled (200991084204623191/1000000000000000000:ℚ) (939569320555,942945518692), powerIntervalFromScaled (13398524025869879/40000000000000000:ℚ) (1994697519754,1999580689863)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13372618684605,13391050360234), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13643687237204,13663791999436)⟩,⟨powerIntervalFromScaled (4554364323702179/50000000000000000:ℚ) (292623894193,294195452417), powerIntervalFromScaled (8931867140195589/62500000000000000:ℚ) (568352532697,570829867363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11510637527315,11518314927781), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11843625063779,11853126486973)⟩,⟨powerIntervalFromScaled (2384792312698161/62500000000000000:ℚ) (81157581812,81752312918), powerIntervalFromScaled (4755541462747821/50000000000000000:ℚ) (311873711245,313518355244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15193175385057,15223322394777), powerIntervalFromScaled (15898569661/12848736000:ℚ) (15673646148392,15707064035523)⟩,⟨powerIntervalFromScaled (13657147825962179/50000000000000000:ℚ) (1476645562645,1480935811268), powerIntervalFromScaled (21702317365739339/62500000000000000:ℚ) (2103358692146,2108338248036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13643687237204,13663791999436), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13917618914389,13939440525693)⟩,⟨powerIntervalFromScaled (18863238305352283/200000000000000000:ℚ) (308040754050,309670993372), powerIntervalFromScaled (2980559315397429/20000000000000000:ℚ) (604576903937,607155232233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11843625063779,11853126486973), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12181611838601,12193010294541)⟩,⟨powerIntervalFromScaled (512301146906571/20000000000000000:ℚ) (45105314730,45476348260), powerIntervalFromScaled (17138005163147717/200000000000000000:ℚ) (267429938355,268902906921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/12848736000:ℚ) (15673646148392,15707064035523), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16161992620614,16198807021717)⟩,⟨powerIntervalFromScaled (59462416529112283/200000000000000000:ℚ) (1673209280970,1677752587189), powerIntervalFromScaled (7499292307445429/20000000000000000:ℚ) (2355537095027,2360708196852)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13917618914389,13939440525693), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14194416684873,14217999227257)⟩,⟨powerIntervalFromScaled (95516073118927301/1000000000000000000:ℚ) (313834275689,315486259927), powerIntervalFromScaled (76568449202060959/500000000000000000:ℚ) (629305843771,631951207569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12181611838601,12193010294541), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12524605190747,12537974474091)⟩,⟨powerIntervalFromScaled (7432788456239041/500000000000000000:ℚ) (20226335344,20417537272), powerIntervalFromScaled (78084634459872699/1000000000000000000:ℚ) (233192804913,234525924101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16161992620614,16198807021717), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16658227409526,16698565327748)⟩,⟨powerIntervalFromScaled (319953443741427301/1000000000000000000:ℚ) (1864364242304,1869119899044), powerIntervalFromScaled (200596754226610959/500000000000000000:ℚ) (2602375504082,2607694307759)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (27/64:ℚ) (1604684416796,1618593519617)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14194416684873,14217999227257), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14333891276066,14358370913954)⟩,⟨powerIntervalFromScaled (109224495873610527/1000000000000000000:ℚ) (382426131408,384323933294), powerIntervalFromScaled (70551391623947671/500000000000000000:ℚ) (557791477325,560238716212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12524605190747,12537974474091), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12697981603162,12712364216176)⟩,⟨powerIntervalFromScaled (11748943264952329/500000000000000000:ℚ) (39719569975,40054024753), powerIntervalFromScaled (57756653538989473/1000000000000000000:ℚ) (149514581293,150470731523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16658227409526,16698565327748), powerIntervalFromScaled (10987164879/8565824000:ℚ) (16909306818547,16951454544329)⟩,⟨powerIntervalFromScaled (355605568338910527/1000000000000000000:ℚ) (2178499378996,2183540574962), powerIntervalFromScaled (200205573142697671/500000000000000000:ℚ) (2594898957646,2600213827206)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1604684416796,1618593519617), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14333891276066,14358370913954), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14474083492694,14499471365353)⟩,⟨powerIntervalFromScaled (2715354794378281/25000000000000000:ℚ) (379280732403,381167699751), powerIntervalFromScaled (35324619884407969/250000000000000000:ℚ) (558932093412,561382597255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12697981603162,12712364216176), powerIntervalFromScaled (567930197/503872000:ℚ) (12872612373157,12888027055071)⟩,⟨powerIntervalFromScaled (4961487872642031/250000000000000000:ℚ) (30965733286,31238270747), powerIntervalFromScaled (1374419387881719/25000000000000000:ℚ) (139029776725,139934306567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/8565824000:ℚ) (16909306818547,16951454544329), powerIntervalFromScaled (331943657/256974720:ℚ) (17162362961967,17206352751582)⟩,⟨powerIntervalFromScaled (9153893650580781/25000000000000000:ℚ) (2274429185766,2279543375132), powerIntervalFromScaled (102996654540132969/250000000000000000:ℚ) (2706220980532,2711591097408)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (29/64:ℚ) (1867162905251,1882001782658)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14474083492694,14499471365353), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14614993698978,14641300984962)⟩,⟨powerIntervalFromScaled (53743445120419999/500000000000000000:ℚ) (373492834888,375359761452), powerIntervalFromScaled (140977705752129217/1000000000000000000:ℚ) (557062855533,559508006920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12872612373157,12888027055071), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13048498394253,13064963980120)⟩,⟨powerIntervalFromScaled (16655994732070783/1000000000000000000:ℚ) (23917348258,24137304570), powerIntervalFromScaled (26330110856430001/500000000000000000:ℚ) (130481910107,131343467402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17162362961967,17206352751582), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17417397371196,17463261647458)⟩,⟨powerIntervalFromScaled (188157418584069999/500000000000000000:ℚ) (2368049848906,2373229349647), powerIntervalFromScaled (423173772001729217/1000000000000000000:ℚ) (2815226924272,2820644401876)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1867162905251,1882001782658), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14614993698978,14641300984962), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14756622257648,14783860174657)⟩,⟨powerIntervalFromScaled (26460087560957683/250000000000000000:ℚ) (365090628001,366928218138), powerIntervalFromScaled (140137923803449981/1000000000000000000:ℚ) (552178760377,554609881324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13048498394253,13064963980120), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13225640554857,13243175975070)⟩,⟨powerIntervalFromScaled (13930496155250019/1000000000000000000:ℚ) (18379339287,18555776152), powerIntervalFromScaled (12702295057167317/250000000000000000:ℚ) (123778337893,124605599671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17417397371196,17463261647458), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17674411568111,17722182919455)⟩,⟨powerIntervalFromScaled (96520179366407683/250000000000000000:ℚ) (2459183638693,2464421316968), powerIntervalFromScaled (433970198283249981/1000000000000000000:ℚ) (2921729173753,2927186735661)⟩⟩])

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (61/128:ℚ) (2077849626512,2093306952723)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14756622257648,14783860174657), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14827706032079,14855413483431)⟩,⟨powerIntervalFromScaled (111912094013180013/1000000000000000000:ℚ) (396376444858,398321829369), powerIntervalFromScaled (131603090141712659/1000000000000000000:ℚ) (503334442391,505621534050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13225640554857,13243175975070), powerIntervalFromScaled (235453392581/205579776000:ℚ) (13314682963717,13332760429662)⟩,⟨powerIntervalFromScaled (20662215235187341/1000000000000000000:ℚ) (32861131408,33147363816), powerIntervalFromScaled (41186076265919987/1000000000000000000:ℚ) (90830986377,91480979467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17674411568111,17722182919455), powerIntervalFromScaled (13510617343/10278988800:ℚ) (17803661559961,17852398721019)⟩,⟨powerIntervalFromScaled (403691025059480013/1000000000000000000:ℚ) (2626288934058,2631620102444), powerIntervalFromScaled (431301613900512659/1000000000000000000:ℚ) (2895286526027,2900734693887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2077849626512,2093306952723), powerIntervalFromScaled (31/64:ℚ) (2150726796243,2166373970500)⟩ ![
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14827706032079,14855413483431), powerIntervalFromScaled (20694917879/17131648000:ℚ) (14898969529962,14927149334699)⟩,⟨powerIntervalFromScaled (221561553857171/2000000000000000:ℚ) (390484622524,392410003529), powerIntervalFromScaled (8169244308610517/62500000000000000:ℚ) (498296212065,500568048395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235453392581/205579776000:ℚ) (13314682963717,13332760429662), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13404039738320,13422664018128)⟩,⟨powerIntervalFromScaled (1233788919958233/62500000000000000:ℚ) (30723804611,30994581513), powerIntervalFromScaled (81043059815229/2000000000000000:ℚ) (88679104792,89316946818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13510617343/10278988800:ℚ) (17803661559961,17852398721019), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17933407065182,17983118244760)⟩,⟨powerIntervalFromScaled (816752659433571/2000000000000000:ℚ) (2671339427858,2676692994908), powerIntervalFromScaled (27269049996491767/62500000000000000:ℚ) (2944925731244,2950391234901)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2150726796243,2166373970500), powerIntervalFromScaled (63/128:ℚ) (2224932445165,2240760929408)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (14898969529962,14927149334699), powerIntervalFromScaled (41483779863/34263296000:ℚ) (14970412796226,14999067778243)⟩,⟨powerIntervalFromScaled (1711227871059207/15625000000000000:ℚ) (383944787509,385847806394), powerIntervalFromScaled (129681467738773133/1000000000000000000:ℚ) (492539325340,494793635396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13404039738320,13422664018128), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13493710988304,13512886861892)⟩,⟨powerIntervalFromScaled (18936623896326867/1000000000000000000:ℚ) (28897366514,29154756504), powerIntervalFromScaled (312299964190709/7812500000000000:ℚ) (86919916286,87547765584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17933407065182,17983118244760), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18063648271381,18114341698735)⟩,⟨powerIntervalFromScaled (6452536519840457/15625000000000000:ℚ) (2715673040196,2721047523822), powerIntervalFromScaled (441208859787973133/1000000000000000000:ℚ) (2993843990440,2999325335998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2224932445165,2240760929408), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (14970412796226,14999067778243), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (108125256744190937/1000000000000000000:ℚ) (376766882126,378645161821), powerIntervalFromScaled (25704695893157623/200000000000000000:ℚ) (486070525619,488305019852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13493710988304,13512886861892), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (3650099741022377/200000000000000000:ℚ) (27367449598,27613490670), powerIntervalFromScaled (39544924048009063/1000000000000000000:ℚ) (85547011649,86167024754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18063648271381,18114341698735), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (417448804259690937/1000000000000000000:ℚ) (2759270778036,2764664759876), powerIntervalFromScaled (89202704425757623/200000000000000000:ℚ) (3042021337349,3047517099435)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (65/128:ℚ) (2377339358288,2393503939115)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (41671668073/34263296000:ℚ) (15113838813161,15143452640792)⟩,⟨powerIntervalFromScaled (21320108372188113/200000000000000000:ℚ) (368962206238,370813350204), powerIntervalFromScaled (127233661146042591/1000000000000000000:ℚ) (478897747042,481110115748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13673997351431,13694290799313)⟩,⟨powerIntervalFromScaled (17682523001857409/1000000000000000000:ℚ) (26121401477,26358103096), powerIntervalFromScaled (7846672682031887/200000000000000000:ℚ) (84555444995,85169777614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18325618534293,18378301226489)⟩,⟨powerIntervalFromScaled (84367098169908113/200000000000000000:ℚ) (2802114161779,2807526286035), powerIntervalFromScaled (450718519715742591/1000000000000000000:ℚ) (3089438313246,3094947133863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2377339358288,2393503939115), powerIntervalFromScaled (33/64:ℚ) (2455545623817,2471864543561)⟩ ![
    ⟨⟨powerIntervalFromScaled (41671668073/34263296000:ℚ) (15113838813161,15143452640792), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15185821653236,15215919158866)⟩,⟨powerIntervalFromScaled (104944188603269591/1000000000000000000:ℚ) (360543468946,362365060296), powerIntervalFromScaled (7863233361988783/62500000000000000:ℚ) (471030148586,473218060427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13673997351431,13694290799313), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13764612682318,13785472134134)⟩,⟨powerIntervalFromScaled (1077060542586217/62500000000000000:ℚ) (25148483665,25377830067), powerIntervalFromScaled (39039957569730409/1000000000000000000:ℚ) (83941788273,84552596504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18325618534293,18378301226489), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18457347963374,18511037713261)⟩,⟨powerIntervalFromScaled (426122160716469591/1000000000000000000:ℚ) (2844185213807,2849614186068), powerIntervalFromScaled (28457724326957533/62500000000000000:ℚ) (3136075955854,3141596543220)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2455545623817,2471864543561), powerIntervalFromScaled (67/128:ℚ) (2535090373219,2551554198307)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15185821653236,15215919158866), powerIntervalFromScaled (41859556283/34263296000:ℚ) (15257984440503,15288568467355)⟩,⟨powerIntervalFromScaled (103155949934717917/1000000000000000000:ℚ) (351524847152,353314447927), powerIntervalFromScaled (124257422283280727/1000000000000000000:ℚ) (462478152472,464639253056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13764612682318,13785472134134), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13855542924076,13876973206584)⟩,⟨powerIntervalFromScaled (16902103793819273/1000000000000000000:ℚ) (24440059788,24664014463), powerIntervalFromScaled (38964947157082083/1000000000000000000:ℚ) (83704175096,84313616819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18457347963374,18511037713261), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18589573838181,18644278956262)⟩,⟨powerIntervalFromScaled (430308580948517917/1000000000000000000:ℚ) (2885466447729,2890911033768), powerIntervalFromScaled (459828471173980727/1000000000000000000:ℚ) (3181915788901,3187446916255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2535090373219,2551554198307), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (41859556283/34263296000:ℚ) (15257984440503,15288568467355), powerIntervalFromScaled (616963241/503872000:ℚ) (15330327219441,15361400615549)⟩,⟨powerIntervalFromScaled (25308895544837599/250000000000000000:ℚ) (341922051948,343677202579), powerIntervalFromScaled (122570455257366589/1000000000000000000:ℚ) (453253487329,455385397889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13855542924076,13876973206584), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13946788184821,13968794136417)⟩,⟨powerIntervalFromScaled (16690192655833411/1000000000000000000:ℚ) (23989763719,24210274990), powerIntervalFromScaled (9752142365837401/250000000000000000:ℚ) (83842332690,84452569079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18589573838181,18644278956262), powerIntervalFromScaled (1017399767/755808000:ℚ) (18722296343493,18778025160450)⟩,⟨powerIntervalFromScaled (108598630486787599/250000000000000000:ℚ) (2925940858283,2931399882831), powerIntervalFromScaled (464232909747466589/1000000000000000000:ℚ) (3226939812294,3232480316692)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (69/128:ℚ) (2698204962554,2714929431113)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15330327219441,15361400615549), powerIntervalFromScaled (42047444493/34263296000:ℚ) (15402850034441,15434415652642)⟩,⟨powerIntervalFromScaled (99182844926918103/1000000000000000000:ℚ) (331752403908,333470622906), powerIntervalFromScaled (12075056500133941/100000000000000000:ℚ) (443369236655,445469552835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13946788184821,13968794136417), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14038348572369,14060935043057)⟩,⟨powerIntervalFromScaled (1659749595716059/100000000000000000:ℚ) (23793638108,24012645586), powerIntervalFromScaled (39171058535081897/1000000000000000000:ℚ) (84357601173,84970798269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18722296343493,18778025160450), powerIntervalFromScaled (23138685073/17131648000:ℚ) (18855515663540,18912276530175)⟩,⟨powerIntervalFromScaled (438379757332118103/1000000000000000000:ℚ) (2965591911825,2971064257335), powerIntervalFromScaled (46853665275463941/100000000000000000:ℚ) (3271130492878,3276679273958)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2698204962554,2714929431113), powerIntervalFromScaled (35/64:ℚ) (2781779543936,2798619323585)⟩ ![
    ⟨⟨powerIntervalFromScaled (42047444493/34263296000:ℚ) (15402850034441,15434415652642), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15475552929804,15507613627727)⟩,⟨powerIntervalFromScaled (19399500188548627/200000000000000000:ℚ) (321034918655,322713702562), powerIntervalFromScaled (59398743675223987/500000000000000000:ℚ) (432839893222,434906183985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14038348572369,14060935043057), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14130224194237,14153396045606)⟩,⟨powerIntervalFromScaled (8312135430826013/500000000000000000:ℚ) (23850234675,24069676360), powerIntervalFromScaled (7890529052891373/200000000000000000:ℚ) (85252939716,85871269980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (18855515663540,18912276530175), powerIntervalFromScaled (34824463141/25697472000:ℚ) (18989231981997,19047033269183)⟩,⟨powerIntervalFromScaled (88452812770528627/200000000000000000:ℚ) (3004403537421,3009888142802), powerIntervalFromScaled (236369725748023987/500000000000000000:ℚ) (3314470755728,3320026774468)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2781779543936,2798619323585), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15475552929804,15507613627727), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15621499138388,15654558587779)⟩,⟨powerIntervalFromScaled (84939757206111731/1000000000000000000:ℚ) (263985875538,265445093178), powerIntervalFromScaled (3877105043368163/31250000000000000:ℚ) (461435877998,463593694599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14130224194237,14153396045606), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14314921569532,14339278813205)⟩,⟨powerIntervalFromScaled (233144252175587/31250000000000000:ℚ) (7321684959,7402297355), powerIntervalFromScaled (49593116350588269/1000000000000000000:ℚ) (119436674459,120241430711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (18989231981997,19047033269183), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19258156346114,19318063667032)⟩,⟨powerIntervalFromScaled (436307662425411731/1000000000000000000:ℚ) (2944954208993,2950419722229), powerIntervalFromScaled (3831389604008447/7812500000000000:ℚ) (3498768734316,3504346061990)⟩⟩])

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15621499138388,15654558587779), powerIntervalFromScaled (21258582509/17131648000:ℚ) (15768166197854,15802235886549)⟩,⟨powerIntervalFromScaled (79601079236960429/1000000000000000000:ℚ) (239898463223,241259543227), powerIntervalFromScaled (119529561190031363/1000000000000000000:ℚ) (436777078862,438856137701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14314921569532,14339278813205), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14500881164964,14526443385564)⟩,⟨powerIntervalFromScaled (8049688908468637/1000000000000000000:ℚ) (8189499139,8278259728), powerIntervalFromScaled (51056677648639571/1000000000000000000:ℚ) (124668054415,125499899208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19258156346114,19318063667032), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19529070894364,19591117972017)⟩,⟨powerIntervalFromScaled (443266800009560429/1000000000000000000:ℚ) (3014449103144,3019936757411), powerIntervalFromScaled (498417769736831363/1000000000000000000:ℚ) (3583215348462,3588797471994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3129580378153,3146776459859), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (21258582509/17131648000:ℚ) (15768166197854,15802235886549), powerIntervalFromScaled (10676263307/8565824000:ℚ) (15915554459472,15950645913356)⟩,⟨powerIntervalFromScaled (73727393643849227/1000000000000000000:ℚ) (214269375920,215521976491), powerIntervalFromScaled (114454941671664343/1000000000000000000:ℚ) (409722472260,411712678421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14500881164964,14526443385564), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14688103830139,14714890703936)⟩,⟨powerIntervalFromScaled (9120579270335657/1000000000000000000:ℚ) (9844834153,9948757566), powerIntervalFromScaled (53001109645150773/1000000000000000000:ℚ) (131728782800,132596660365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19529070894364,19591117972017), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19801977076672,19866197792727)⟩,⟨powerIntervalFromScaled (449817863294849227/1000000000000000000:ℚ) (3080343255964,3085849657927), powerIntervalFromScaled (506010129608764343/1000000000000000000:ℚ) (3663956476328,3669540361186)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (15915554459472,15950645913356), powerIntervalFromScaled (21446470719/17131648000:ℚ) (16063664273135,16099789056009)⟩,⟨powerIntervalFromScaled (67316951839818759/1000000000000000000:ℚ) (187384292423,188518056249), powerIntervalFromScaled (108841532182656387/1000000000000000000:ℚ) (380451428174,382342432684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14688103830139,14714890703936), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14876590410066,14904621704535)⟩,⟨powerIntervalFromScaled (10675202964743613/1000000000000000000:ℚ) (12415300917,12541944848), powerIntervalFromScaled (55428111093481241/1000000000000000000:ℚ) (140715354934,141628262489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19801977076672,19866197792727), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20076876334469,20143304728440)⟩,⟨powerIntervalFromScaled (455959213559818759/1000000000000000000:ℚ) (3142530840327,3148052973021), powerIntervalFromScaled (513193099425756387/1000000000000000000:ℚ) (3740874461801,3746457513522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (21446470719/17131648000:ℚ) (16063664273135,16099789056009), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16212495987365,16249665700818)⟩,⟨powerIntervalFromScaled (60368046406592207/1000000000000000000:ℚ) (159584457547,160589128556), powerIntervalFromScaled (102687409170475501/1000000000000000000:ℚ) (349174029211,350955233732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14876590410066,14904621704535), powerIntervalFromScaled (1040238779/856582400:ℚ) (15066341745204,15095637318597)⟩,⟨powerIntervalFromScaled (12715429051624499/1000000000000000000:ℚ) (16066071704,16223611481), powerIntervalFromScaled (58339339900307793/1000000000000000000:ℚ) (151743167846,152710143020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20076876334469,20143304728440), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20353770100805,20422440369230)⟩,⟨powerIntervalFromScaled (461689252539992207/1000000000000000000:ℚ) (3200912659723,3206447860590), powerIntervalFromScaled (519964876011675501/1000000000000000000:ℚ) (3813858119800,3819438162279)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16212495987365,16249665700818), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16512326504860,16551621034726)⟩,⟨powerIntervalFromScaled (14946406447649629/500000000000000000:ℚ) (56635219306,57081386302), powerIntervalFromScaled (27781293520097319/250000000000000000:ℚ) (392275214612,394206689128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15066341745204,15095637318597), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15449642020540,15481526087479)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42361305660400371/500000000000000000:ℚ) (262991762154,264446997964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20353770100805,20422440369230), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20913546849966,20986804081024)⟩,⟨powerIntervalFromScaled (222010112119649629/500000000000000000:ℚ) (3022004114177,3027494027960), powerIntervalFromScaled (138660869677547319/250000000000000000:ℚ) (4194628369622,4200159238874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16512326504860,16551621034726), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16815048773228,16856514976054)⟩,⟨powerIntervalFromScaled (301375615146951/25000000000000000:ℚ) (14851458190,14998876009), powerIntervalFromScaled (19248726252481449/200000000000000000:ℚ) (317364088783,319029241508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15449642020540,15481526087479), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15838011290848,15872564362958)⟩,⟨powerIntervalFromScaled (430286009438551/200000000000000000:ℚ) (1171161835,1187352572), powerIntervalFromScaled (2355335595653049/25000000000000000:ℚ) (307546165197,309174540529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20913546849966,20986804081024), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21481318624689,21559301468943)⟩,⟨powerIntervalFromScaled (11304426477911951/25000000000000000:ℚ) (3104185288070,3109697944084), powerIntervalFromScaled (113304456110261449/200000000000000000:ℚ) (4327710732420,4333211796718)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16815048773228,16856514976054), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17120665532572,17164350562571)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (79170354966667147/1000000000000000000:ℚ) (237987606907,239340748585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15838011290848,15872564362958), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16231456121303,16268759421227)⟩,⟨powerIntervalFromScaled (10388759167732853/1000000000000000000:ℚ) (11927418688,12049818576), powerIntervalFromScaled (4226896363298259/40000000000000000:ℚ) (364237093405,366071687058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21481318624689,21559301468943), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22057096597726,22139944933604)⟩,⟨powerIntervalFromScaled (18346332972065741/40000000000000000:ℚ) (3169988299233,3175516781104), powerIntervalFromScaled (576729792069967147/1000000000000000000:ℚ) (4443131399064,4448601581495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17120665532572,17164350562571), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17429179502166,17475130809211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59891726163087633/1000000000000000000:ℚ) (157732007356,158727827059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16231456121303,16268759421227), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953)⟩,⟨powerIntervalFromScaled (20609508362712367/1000000000000000000:ℚ) (32737653832,33022999262), powerIntervalFromScaled (119111046123662537/1000000000000000000:ℚ) (434524848350,436596609971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22057096597726,22139944933604), powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714)⟩,⟨powerIntervalFromScaled (463453001518637463/1000000000000000000:ℚ) (3218952449744,3224491360553), powerIntervalFromScaled (585253319113387633/1000000000000000000:ℚ) (4540255821312,4545696489613)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17429179502166,17475130809211), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18054909847050,18105537230618)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22482568802962393/200000000000000000:ℚ) (398993359700,400947586114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17442308614142,17488356946476)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38466498664642393/200000000000000000:ℚ) (880523856242,883774879583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22640891817085,22728746738714), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23832577580479,23930873759578)⟩,⟨powerIntervalFromScaled (81751677495417607/200000000000000000:ℚ) (2675023869874,2680379217527), powerIntervalFromScaled (652596175133443423/1000000000000000000:ℚ) (5330872885755,5335961603017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18054909847050,18105537230618), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18692261157974,18747757916712)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86498763125260723/500000000000000000:ℚ) (753219160186,756179236713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17442308614142,17488356946476), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18275038778447,18327335993424)⟩,⟨powerIntervalFromScaled (21087893659735721/1000000000000000000:ℚ) (33863835253,34157244380), powerIntervalFromScaled (117128824770660723/500000000000000000:ℚ) (1177525864045,1181352561666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23832577580479,23930873759578), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25056461912430,25165778021409)⟩,⟨powerIntervalFromScaled (202384623546189277/500000000000000000:ℚ) (2636634498786,2641970913890), powerIntervalFromScaled (662756309138764279/1000000000000000000:ℚ) (5453652461649,5458669854914)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18692261157974,18747757916712), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (193076942101412769/500000000000000000:ℚ) (2459870586867,2465108683966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18275038778447,18327335993424), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (213938061077762769/500000000000000000:ℚ) (2861457300892,2866892915824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25056461912430,25165778021409), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (125133095621387231/500000000000000000:ℚ) (1298030017936,1302055899366), powerIntervalFromScaled (79607584659608253/100000000000000000:ℚ) (7145184166423,7148827982890)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T19Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T19Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T19Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T19Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T19Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T19Pack4Fast.wy smallRowParametersB1T19Pack4Fast.wz smallRowParametersB1T19Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T20Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9200077273129/8000000000000:ℚ),(4772285273129/8000000000000:ℚ),(-69121/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4512422403208,4529391799280), powerIntervalFromScaled (28611583/66920500:ℚ) (1650757748227,1664843892808)⟩,⟨powerIntervalFromScaled (82537887411237231/500000000000000000:ℚ) (702938219370,705774647922), powerIntervalFromScaled (967827979103643423/1000000000000000000:ℚ) (9529441523058,9530138189537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (273875517/1070728000:ℚ) (555511414628,563137238382)⟩,⟨powerIntervalFromScaled (27775570731287231/500000000000000000:ℚ) (141175961319,142091152824), powerIntervalFromScaled (707413888178343423/1000000000000000000:ℚ) (6003836182411,6008483791125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (85843723/377904000:ℚ) (431929988794,438379349115)⟩,⟨powerIntervalFromScaled (21596499439587231/500000000000000000:ℚ) (97429355809,98116130852), powerIntervalFromScaled (707413888178343423/1000000000000000000:ℚ) (6003836182411,6008483791125)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1650757748227,1664843892808), powerIntervalFromScaled (44982853/267682000:ℚ) (227985378935,232088016873)⟩,⟨powerIntervalFromScaled (535921879639537463/1000000000000000000:ℚ) (3987618182514,3993182608841), powerIntervalFromScaled (1034752786347642591/1000000000000000000:ℚ) (10515622884987,10516426010609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (555511414628,563137238382), powerIntervalFromScaled (85987307/1606092000:ℚ) (20172862532,20772123204)⟩,⟨powerIntervalFromScaled (515140627999237463/1000000000000000000:ℚ) (3761817718299,3767400125600), powerIntervalFromScaled (924582120905042591/1000000000000000000:ℚ) (8908527260654,8910089026694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (431929988794,438379349115), powerIntervalFromScaled (3978399/1070728000:ℚ) (70544287,74603907)⟩,⟨powerIntervalFromScaled (513115881355337463/1000000000000000000:ℚ) (3740044852296,3745627925889), powerIntervalFromScaled (912106331978342591/1000000000000000000:ℚ) (8731918525108,8733714572233)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB1T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (227985378935,232088016873), powerIntervalFromScaled (12240313/133841000:ℚ) (62769851791,64289355167)⟩,⟨powerIntervalFromScaled (860035041604890937/1000000000000000000:ℚ) (8007208644276,8009908160506), powerIntervalFromScaled (43648786514253879/40000000000000000:ℚ) (11370911729572,11373131018421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (20172862532,20772123204), powerIntervalFromScaled (477677323/3212184000:ℚ) (175933492763,179318535218)⟩,⟨powerIntervalFromScaled (848532123599790937/1000000000000000000:ℚ) (7849857808279,7852740654938), powerIntervalFromScaled (42803522939577879/40000000000000000:ℚ) (11048330507363,11050003763987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (70544287,74603907), powerIntervalFromScaled (1507084079/6424368000:ℚ) (462435314398,469189107712)⟩,⟨powerIntervalFromScaled (819545066350390937/1000000000000000000:ℚ) (7457823499816,7461142110631), powerIntervalFromScaled (42720152269613879/40000000000000000:ℚ) (11016674980333,11018295419231)⟩⟩]) (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (62769851791,64289355167), powerIntervalFromScaled (167385983/1070728000:ℚ) (195598106321,199261890600)⟩,⟨powerIntervalFromScaled (41890063295052441/40000000000000000:ℚ) (10703087010293,10704191763894), powerIntervalFromScaled (544491302904034951/500000000000000000:ℚ) (11336621626672,11338782204335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (175933492763,179318535218), powerIntervalFromScaled (853453743/4282912000:ℚ) (327200962797,332521832016)⟩,⟨powerIntervalFromScaled (41357023529388441/40000000000000000:ℚ) (10503253595189,10504036996575), powerIntervalFromScaled (538833120855434951/500000000000000000:ℚ) (11163671578088,11165538447596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (462435314398,469189107712), powerIntervalFromScaled (7511550001/25697472000:ℚ) (737189297060,746312352145)⟩,⟨powerIntervalFromScaled (39701861448872441/40000000000000000:ℚ) (9890335179423,9890500595618), powerIntervalFromScaled (524508029773684951/500000000000000000:ℚ) (10729637057612,10730784935889)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (195598106321,199261890600), powerIntervalFromScaled (118424731/535364000:ℚ) (408283354805,414489699379)⟩,⟨powerIntervalFromScaled (526631587182115363/500000000000000000:ℚ) (10793629669053,10794881899493), powerIntervalFromScaled (109440118773003667/100000000000000000:ℚ) (11419735975127,11422039131782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (327200962797,332521832016), powerIntervalFromScaled (1605006583/6424368000:ℚ) (528457887791,535838507474)⟩,⟨powerIntervalFromScaled (520564146777365363/500000000000000000:ℚ) (10611113750540,10612069890329), powerIntervalFromScaled (108124090208243667/100000000000000000:ℚ) (11218211651523,11220170705215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (737189297060,746312352145), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1080166329389,1091565100340)⟩,⟨powerIntervalFromScaled (492777817134065363/500000000000000000:ℚ) (9787830212008,9788148579892), powerIntervalFromScaled (104024206865613667/100000000000000000:ℚ) (10597823529882,10598758294887)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (408283354805,414489699379), powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255)⟩,⟨powerIntervalFromScaled (250975971582004207/250000000000000000:ℚ) (10057506284086,10057593888244), powerIntervalFromScaled (543430832259862769/500000000000000000:ℚ) (11304142040892,11306247152851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (528457887791,535838507474), powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255)⟩,⟨powerIntervalFromScaled (250975971582004207/250000000000000000:ℚ) (10057506284086,10057593888244), powerIntervalFromScaled (537422105610562769/500000000000000000:ℚ) (11120674912415,11122469394224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1080166329389,1091565100340), powerIntervalFromScaled (747574441/1606092000:ℚ) (1976578808714,1991752150010)⟩,⟨powerIntervalFromScaled (228624326963129207/250000000000000000:ℚ) (8765677317216,8767428996414), powerIntervalFromScaled (509836683530662769/500000000000000000:ℚ) (10290871367460,10291319580598)⟩⟩]))

private theorem firstLRChecked : firstLR.check smallRowParametersB1T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T20Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255), powerIntervalFromScaled (257351689/535364000:ℚ) (2116318656471,2131877676073)⟩,⟨powerIntervalFromScaled (9145022323927/10000000000000:ℚ) (8765746891256,8767498478812), powerIntervalFromScaled (258270557763295793/250000000000000000:ℚ) (10490647479762,10491410802071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1086252460933,1097686365255), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1858021658126,1872831243137)⟩,⟨powerIntervalFromScaled (9404068756863/10000000000000:ℚ) (9134173434170,9135428165407), powerIntervalFromScaled (258270557763295793/250000000000000000:ℚ) (10490647479762,10491410802071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1976578808714,1991752150010), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3161493275144,3178712583270)⟩,⟨powerIntervalFromScaled (809818741673/1000000000000:ℚ) (7327734580918,7331190970677), powerIntervalFromScaled (236012399068770793/250000000000000000:ℚ) (9186371623683,9187554119133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2116318656471,2131877676073), powerIntervalFromScaled (10212974/16730125:ℚ) (3512242111744,3529619705394)⟩,⟨powerIntervalFromScaled (78845703109846333/100000000000000000:ℚ) (7044621527857,7048365585820), powerIntervalFromScaled (39062814516663559/40000000000000000:ℚ) (9656587972597,9657099796445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1858021658126,1872831243137), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2850432268466,2867357881686)⟩,⟨powerIntervalFromScaled (85468321346926333/100000000000000000:ℚ) (7933874959614,7936660505885), powerIntervalFromScaled (40096002510043559/40000000000000000:ℚ) (10035341663705,10035395443233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3161493275144,3178712583270), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4642741067447,4659574733743)⟩,⟨powerIntervalFromScaled (67546152826356333/100000000000000000:ℚ) (5608446965730,5613368477020), powerIntervalFromScaled (34882116041971559/40000000000000000:ℚ) (8172672165584,8175173847779)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3512242111744,3529619705394), powerIntervalFromScaled (396278647/535364000:ℚ) (5284759104746,5300681144136)⟩,⟨powerIntervalFromScaled (26292040976694121/40000000000000000:ℚ) (5387616609531,5392672890588), powerIntervalFromScaled (183765664203847717/200000000000000000:ℚ) (8826934525639,8828605194398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2850432268466,2867357881686), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4068927971438,4086223126956)⟩,⟨powerIntervalFromScaled (31149873045414121/40000000000000000:ℚ) (6917120428304,6920988448847), powerIntervalFromScaled (197001861069407717/200000000000000000:ℚ) (9779834072745,9780164303843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4642741067447,4659574733743), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6426870624559,6440286979054)⟩,⟨powerIntervalFromScaled (21733617637022121/40000000000000000:ℚ) (4069244185861,4074797280773), powerIntervalFromScaled (161155685089787717/200000000000000000:ℚ) (7273912437123,7277424810826)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5284759104746,5300681144136), powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709)⟩,⟨powerIntervalFromScaled (261676198725339041/500000000000000000:ℚ) (3850537306905,3856115034690), powerIntervalFromScaled (860440112403809063/1000000000000000000:ℚ) (8012767972728,8015460925529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4068927971438,4086223126956), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5518129172796,5533626283632)⟩,⟨powerIntervalFromScaled (357650197979189041/500000000000000000:ℚ) (6102751032555,6107323842005), powerIntervalFromScaled (982023225734609063/1000000000000000000:ℚ) (9736166585044,9736561427114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6426870624559,6440286979054), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8519528474243,8525969746491)⟩,⟨powerIntervalFromScaled (208033024836239041/500000000000000000:ℚ) (2745809914547,2751197988605), powerIntervalFromScaled (746228960422509063/1000000000000000000:ℚ) (6495639435901,6499891524100)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB1T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7442730219013,7453106268709), powerIntervalFromScaled (107041121/107072800:ℚ) (9993728719815,9993758292094)⟩,⟨powerIntervalFromScaled (387735773723757409/1000000000000000000:ℚ) (2474737712644,2479984802851), powerIntervalFromScaled (801725359005607793/1000000000000000000:ℚ) (7220048800758,7223616597455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5518129172796,5533626283632), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7202061280639,7213220127998)⟩,⟨powerIntervalFromScaled (665789590133357409/1000000000000000000:ℚ) (5490481853205,5495477030603), powerIntervalFromScaled (994185463627307793/1000000000000000000:ℚ) (9914415797774,9914545048331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8519528474243,8525969746491), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10921128160473,10925689806203)⟩,⟨powerIntervalFromScaled (294542622312857409/1000000000000000000:ℚ) (1650287438874,1654803125619), powerIntervalFromScaled (694045533482607793/1000000000000000000:ℚ) (5837358718398,5842126619072)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993728719815,9993758292094), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11411572016740,11418715561380)⟩,⟨powerIntervalFromScaled (100541343313552681/250000000000000000:ℚ) (2611672635621,2616996285937), powerIntervalFromScaled (15995118847465549/25000000000000000:ℚ) (5177580129475,5182751867042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7202061280639,7213220127998), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8133183024645,8141114161893)⟩,⟨powerIntervalFromScaled (182481378300727681/250000000000000000:ℚ) (6287552802298,6291979384413), powerIntervalFromScaled (22974287445405549/25000000000000000:ℚ) (8828961938253,8830629914800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10921128160473,10925689806203), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12236035473167,12247743605708)⟩,⟨powerIntervalFromScaled (79815642205352681/250000000000000000:ℚ) (1858433637636,1863183170114), powerIntervalFromScaled (13676620245820549/25000000000000000:ℚ) (4110423239149,4115969672070)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11411572016740,11418715561380), powerIntervalFromScaled (151167271/133841000:ℚ) (12928637128118,12944385317016)⟩,⟨powerIntervalFromScaled (342826169588832853/1000000000000000000:ℚ) (2064095915919,2069041651525), powerIntervalFromScaled (601099456579962537/1000000000000000000:ℚ) (4722604377845,4727981176420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8133183024645,8141114161893), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9124298113408,9128243250165)⟩,⟨powerIntervalFromScaled (724440376273932853/1000000000000000000:ℚ) (6218035415697,6222517983640), powerIntervalFromScaled (928938355789462537/1000000000000000000:ℚ) (8970461934995,8971940279872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12236035473167,12247743605708), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13629790893212,13649809255639)⟩,⟨powerIntervalFromScaled (272283775726532853/1000000000000000000:ℚ) (1469804481610,1474085236149), powerIntervalFromScaled (518653110937262537/1000000000000000000:ℚ) (3799685024730,3805265818598)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12928637128118,12944385317016), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14545601902896,14571455606280)⟩,⟨powerIntervalFromScaled (283345640196356577/1000000000000000000:ℚ) (1558658280751,1563058661344), powerIntervalFromScaled (112493416283922393/200000000000000000:ℚ) (4282128757849,4287640739154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9124298113408,9128243250165), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174962024125,10175798474433)⟩,⟨powerIntervalFromScaled (722911353381056577/1000000000000000000:ℚ) (6198701264131,6203199194047), powerIntervalFromScaled (188580196578122393/200000000000000000:ℚ) (9169902300663,9171107636233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13629790893212,13649809255639), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15102839260160,15132379321808)⟩,⟨powerIntervalFromScaled (227253268643556577/1000000000000000000:ℚ) (1126000647293,1129736564066), powerIntervalFromScaled (98470340982042393/200000000000000000:ℚ) (3519122828397,3524701592001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14545601902896,14571455606280), powerIntervalFromScaled (674132563/535364000:ℚ) (16263082252074,16300608613803)⟩,⟨powerIntervalFromScaled (223760631621835721/1000000000000000000:ℚ) (1100586764044,1104276595410), powerIntervalFromScaled (261964160332960723/500000000000000000:ℚ) (3856784470095,3862361750692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174962024125,10175798474433), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11281608812489,11288058215975)⟩,⟨powerIntervalFromScaled (725015671404635721/1000000000000000000:ℚ) (6225314904504,6229791664895), powerIntervalFromScaled (480496154271510723/500000000000000000:ℚ) (9430403957993,9431242824669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15102839260160,15132379321808), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16655606086798,16695925205054)⟩,⟨powerIntervalFromScaled (184228972496735721/1000000000000000000:ℚ) (826392434658,829523419167), powerIntervalFromScaled (234102292469760723/500000000000000000:ℚ) (3267713956385,3273262130026)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16263082252074,16300608613803), powerIntervalFromScaled (283545721/214145600:ℚ) (18081664972574,18132494631333)⟩,⟨powerIntervalFromScaled (16410372289811747/100000000000000000:ℚ) (696845738813,699666821151), powerIntervalFromScaled (485504187027083617/1000000000000000000:ℚ) (3447222163424,3452795048817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11281608812489,11288058215975), powerIntervalFromScaled (950273073/856582400:ℚ) (12448507155647,12461435273860)⟩,⟨powerIntervalFromScaled (73120965864541747/100000000000000000:ℚ) (6303863637887,6308276914879), powerIntervalFromScaled (983651530985583617/1000000000000000000:ℚ) (9759970618540,9760330276548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16655606086798,16695925205054), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18288499260249,18340898994721)⟩,⟨powerIntervalFromScaled (14326328655931747/100000000000000000:ℚ) (570425390420,572908596878), powerIntervalFromScaled (446251803554683617/1000000000000000000:ℚ) (3044417064346,3049913512959)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18081664972574,18132494631333), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (223606751371412769/500000000000000000:ℚ) (3054092332054,3059591524171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12448507155647,12461435273860), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (741550195499835139/1000000000000000000:ℚ) (6435700017749,6440003419307), powerIntervalFromScaled (505264642217762769/500000000000000000:ℚ) (10155343383458,10155581179054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18288499260249,18340898994721), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (213265036987662769/500000000000000000:ℚ) (2848199127198,2853629657330)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T20Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T20Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4512422403208,4529391799280), powerIntervalFromScaled (829583349/1070728000:ℚ) (5821882518250,5836757213918)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (291837860696012769/500000000000000000:ℚ) (4522228424795,4527674811386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2769867388184,2786691465336)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323861129618743423/1000000000000000000:ℚ) (1898022681987,1902812556341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1910276695569,1925250890027), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3086940199399,3104102846981)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323861129618743423/1000000000000000000:ℚ) (1898022681987,1902812556341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5821882518250,5836757213918), powerIntervalFromScaled (461763727/535364000:ℚ) (7308593026663,7319409960604)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (286080145241842591/1000000000000000000:ℚ) (1580880193011,1585309271290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2769867388184,2786691465336), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820)⟩,⟨powerIntervalFromScaled (131445960664037463/1000000000000000000:ℚ) (502448912459,504733328389), powerIntervalFromScaled (591281658248442591/1000000000000000000:ℚ) (4609354366340,4614772115085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3086940199399,3104102846981), powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657)⟩,⟨powerIntervalFromScaled (55000130380337463/1000000000000000000:ℚ) (139116838511,140021801830), powerIntervalFromScaled (559574377126942591/1000000000000000000:ℚ) (4249708645773,4255227944488)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7308593026663,7319409960604), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8119144246305,8127127921786)⟩,⟨powerIntervalFromScaled (53751184942990937/1000000000000000000:ℚ) (134485733062,135367521697), powerIntervalFromScaled (127928836506060959/500000000000000000:ℚ) (1341000651116,1345093362287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4378853597109,4395943696428)⟩,⟨powerIntervalFromScaled (426869607478790937/1000000000000000000:ℚ) (2851541563682,2856973384522), powerIntervalFromScaled (303388958587560959/500000000000000000:ℚ) (4788508608358,4793859674829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4564314667776,4581232113657), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5417923205677,5433608585490)⟩,⟨powerIntervalFromScaled (323103118572590937/1000000000000000000:ℚ) (1891478505535,1896261798466), powerIntervalFromScaled (265142754450410959/500000000000000000:ℚ) (3925958135818,3931529444557)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8119144246305,8127127921786), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8541338144402,8547692821435)⟩,⟨powerIntervalFromScaled (26111637132572283/200000000000000000:ℚ) (497455136443,499724418541), powerIntervalFromScaled (13749765604314339/62500000000000000:ℚ) (1073405336407,1077044889610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4378853597109,4395943696428), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4684916764643,4701702788551)⟩,⟨powerIntervalFromScaled (103031437790252283/200000000000000000:ℚ) (3761995971971,3767578373027), powerIntervalFromScaled (37126582161789339/62500000000000000:ℚ) (4640913874340,4646320631085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5417923205677,5433608585490), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5873795404129,5888556151436)⟩,⟨powerIntervalFromScaled (79294370532552283/200000000000000000:ℚ) (2557358880048,2562653500169), powerIntervalFromScaled (30632397108239339/62500000000000000:ℚ) (3495619656153,3501196745650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8541338144402,8547692821435), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8974854393715,8979434362550)⟩,⟨powerIntervalFromScaled (132846675760623191/1000000000000000000:ℚ) (510360536781,512668774918), powerIntervalFromScaled (8555081869153879/40000000000000000:ℚ) (1029689877471,1033246363618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4684916764643,4701702788551), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778)⟩,⟨powerIntervalFromScaled (528960554737823191/1000000000000000000:ℚ) (3911508484490,3917081194512), powerIntervalFromScaled (23980767388189879/40000000000000000:ℚ) (4704316041124,4709699733992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5873795404129,5888556151436), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715)⟩,⟨powerIntervalFromScaled (394511600544123191/1000000000000000000:ℚ) (2538744026921,2544028296641), powerIntervalFromScaled (19225252830245879/40000000000000000:ℚ) (3396347359471,3401914714100)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8974854393715,8979434362550), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9195868355609,9199505381334)⟩,⟨powerIntervalFromScaled (5889089332116441/40000000000000000:ℚ) (593840398517,596389146831), powerIntervalFromScaled (92619520318710369/500000000000000000:ℚ) (833079265602,836225363311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5164544035923,5180666161283)⟩,⟨powerIntervalFromScaled (21964446212320441/40000000000000000:ℚ) (4133105648632,4138648144361), powerIntervalFromScaled (291266049334360369/500000000000000000:ℚ) (4509174538745,4514624998035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6594190010957,6607154603132)⟩,⟨powerIntervalFromScaled (16258492444924441/40000000000000000:ℚ) (2652905852086,2658250394613), powerIntervalFromScaled (223903945301160369/500000000000000000:ℚ) (3060077162441,3065578028319)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (398740079198,404846519700), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9195868355609,9199505381334), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9419724771019,9422381295646)⟩,⟨powerIntervalFromScaled (1397977332553507/10000000000000000:ℚ) (550204182848,552629612846), powerIntervalFromScaled (87836377713134951/500000000000000000:ℚ) (770449929108,773451186608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5164544035923,5180666161283), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5329915383464,5345758921786)⟩,⟨powerIntervalFromScaled (5474599706413507/10000000000000000:ℚ) (4114800212308,4120345900226), powerIntervalFromScaled (289402593697434951/500000000000000000:ℚ) (4466718006956,4472181315207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6594190010957,6607154603132), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6844120772844,6856373505828)⟩,⟨powerIntervalFromScaled (3963985122371507/10000000000000000:ℚ) (2556661641100,2561955877252), powerIntervalFromScaled (217920294945734951/500000000000000000:ℚ) (2940308652296,2945772597383)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9419724771019,9422381295646), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9646427512397,9648065608134)⟩,⟨powerIntervalFromScaled (64952791744365363/500000000000000000:ℚ) (493794462162,496052602043), powerIntervalFromScaled (163683784724559093/1000000000000000000:ℚ) (694218993584,697033434525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5329915383464,5345758921786), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5498042768761,5513578309905)⟩,⟨powerIntervalFromScaled (271677156655815363/500000000000000000:ℚ) (4069397320503,4074950391808), powerIntervalFromScaled (572664723480059093/1000000000000000000:ℚ) (4397048935072,4402531999221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6844120772844,6856373505828), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7098968523095,7110451192818)⟩,⟨powerIntervalFromScaled (191833512510165363/500000000000000000:ℚ) (2436556578259,2441780297827), powerIntervalFromScaled (421244184542059093/1000000000000000000:ℚ) (2796326690663,2801736422567)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (195388255403,199049116790), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9646427512397,9648065608134), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875980413942,9876561786453)⟩,⟨powerIntervalFromScaled (11758725150340849/100000000000000000:ℚ) (426356290414,428401436212), powerIntervalFromScaled (14931824712243667/100000000000000000:ℚ) (606313429552,608896514743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5498042768761,5513578309905), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5668931041155,5684128723115)⟩,⟨powerIntervalFromScaled (53683055783720849/100000000000000000:ℚ) (3997587708929,4003150886087), powerIntervalFromScaled (56415672148603667/100000000000000000:ℚ) (4301102090536,4306609616617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7098968523095,7110451192818), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7358743447935,7369396890151)⟩,⟨powerIntervalFromScaled (36830374113360849/100000000000000000:ℚ) (2294122575471,2299250981155), powerIntervalFromScaled (40406414605263667/100000000000000000:ℚ) (2629867558487,2635200548744)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875980413942,9876561786453), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10342003440609,10343651847816)⟩,⟨powerIntervalFromScaled (19826834517979207/250000000000000000:ℚ) (238594783001,239950449613), powerIntervalFromScaled (34233411041327679/250000000000000000:ℚ) (533670599736,536047951346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5668931041155,5684128723115), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6019009337898,6033439933439)⟩,⟨powerIntervalFromScaled (127582132377404207/250000000000000000:ℚ) (3710137970157,3715721645345), powerIntervalFromScaled (139409645361002679/250000000000000000:ℚ) (4228057424153,4233581400984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7358743447935,7369396890151), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7893114810366,7901928527698)⟩,⟨powerIntervalFromScaled (80869917520929207/250000000000000000:ℚ) (1894728498984,1899515064695), powerIntervalFromScaled (97164335191502679/250000000000000000:ℚ) (2483412175784,2488664450495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28006938436,28794320652), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10342003440609,10343651847816), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (10541498042798653/250000000000000000:ℚ) (94034170954,94702108032), powerIntervalFromScaled (46744827969662769/500000000000000000:ℚ) (304070144295,305685385044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6019009337898,6033439933439), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (121267557603523653/250000000000000000:ℚ) (3442681612744,3448254051057), powerIntervalFromScaled (262894533105212769/500000000000000000:ℚ) (3876990618362,3882566347583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7893114810366,7901928527698), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (69759735374298653/250000000000000000:ℚ) (1523865788445,1528220268461), powerIntervalFromScaled (169189259481812769/500000000000000000:ℚ) (2024747772744,2029658477000)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11806163514296,11815457481677)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14958536116320793/250000000000000000:ℚ) (157508538797,158503288499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7135991458685,7147358641319)⟩,⟨powerIntervalFromScaled (4129541358681/10000000000000:ℚ) (2715593546808,2720967993917), powerIntervalFromScaled (125922172679895793/250000000000000000:ℚ) (3639207712704,3644791347290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9615495379670,9617273920652)⟩,⟨powerIntervalFromScaled (414906519837/2500000000000:ℚ) (708511432547,711361829006), powerIntervalFromScaled (74244034497070793/250000000000000000:ℚ) (1670423371154,1674963346102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11806163514296,11815457481677), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14400844355913667/100000000000000000:ℚ) (574803878038,577299449845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7135991458685,7147358641319), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283)⟩,⟨powerIntervalFromScaled (34689086130956333/100000000000000000:ℚ) (2100268323028,2105245257540), powerIntervalFromScaled (18984123307807559/40000000000000000:ℚ) (3333747579902,3339306540902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9615495379670,9617273920652), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869)⟩,⟨powerIntervalFromScaled (5503144415096333/100000000000000000:ℚ) (139233596837,140139141361), powerIntervalFromScaled (9066107623867559/40000000000000000:ℚ) (1121617322007,1125345352833)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13372618684605,13391050360234)⟩,⟨powerIntervalFromScaled (59316007244023191/1000000000000000000:ℚ) (155502292345,156487414104), powerIntervalFromScaled (6069435887697879/40000000000000000:ℚ) (620838361435,623460940852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7936625129999,7945281403283), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8353838312127,8360928841357)⟩,⟨powerIntervalFromScaled (14051050187810121/40000000000000000:ℚ) (2139520580471,2144530300836), powerIntervalFromScaled (430927374984476809/1000000000000000000:ℚ) (2891584427047,2897031250530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11510637527315,11518314927781)⟩,⟨powerIntervalFromScaled (1421505842114121/40000000000000000:ℚ) (73082138007,73629394989), powerIntervalFromScaled (138626850962676809/1000000000000000000:ℚ) (543425413684,545831224263)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13372618684605,13391050360234), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13643687237204,13663791999436)⟩,⟨powerIntervalFromScaled (4554364323702179/50000000000000000:ℚ) (292623894193,294195452417), powerIntervalFromScaled (8931867140195589/62500000000000000:ℚ) (568352532697,570829867363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8353838312127,8360928841357), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8566683433410,8572937148410)⟩,⟨powerIntervalFromScaled (22885975678716911/62500000000000000:ℚ) (2274611061631,2279725383471), powerIntervalFromScaled (20539537538687821/50000000000000000:ℚ) (2694650747062,2700015450404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11510637527315,11518314927781), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11843625063779,11853126486973)⟩,⟨powerIntervalFromScaled (2384792312698161/62500000000000000:ℚ) (81157581812,81752312918), powerIntervalFromScaled (4755541462747821/50000000000000000:ℚ) (311873711245,313518355244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13643687237204,13663791999436), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13917618914389,13939440525693)⟩,⟨powerIntervalFromScaled (18863238305352283/200000000000000000:ℚ) (308040754050,309670993372), powerIntervalFromScaled (2980559315397429/20000000000000000:ℚ) (604576903937,607155232233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8566683433410,8572937148410), powerIntervalFromScaled (355453673/377904000:ℚ) (8782359627713,8787740054991)⟩,⟨powerIntervalFromScaled (7322841626006571/20000000000000000:ℚ) (2274304078801,2279418177029), powerIntervalFromScaled (82676837770527717/200000000000000000:ℚ) (2719762912509,2725139270130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11843625063779,11853126486973), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12181611838601,12193010294541)⟩,⟨powerIntervalFromScaled (512301146906571/20000000000000000:ℚ) (45105314730,45476348260), powerIntervalFromScaled (17138005163147717/200000000000000000:ℚ) (267429938355,268902906921)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13917618914389,13939440525693), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14194416684873,14217999227257)⟩,⟨powerIntervalFromScaled (95516073118927301/1000000000000000000:ℚ) (313834275689,315486259927), powerIntervalFromScaled (76568449202060959/500000000000000000:ℚ) (629305843771,631951207569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8782359627713,8787740054991), powerIntervalFromScaled (24452682079/25697472000:ℚ) (9000870882437,9005341168917)⟩,⟨powerIntervalFromScaled (184064453714939041/500000000000000000:ℚ) (2292517613597,2297644870320), powerIntervalFromScaled (418009855548672699/1000000000000000000:ℚ) (2764738543272,2770134896351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12181611838601,12193010294541), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12524605190747,12537974474091)⟩,⟨powerIntervalFromScaled (7432788456239041/500000000000000000:ℚ) (20226335344,20417537272), powerIntervalFromScaled (78084634459872699/1000000000000000000:ℚ) (233192804913,234525924101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14194416684873,14217999227257), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14474083492694,14499471365353)⟩,⟨powerIntervalFromScaled (2366668316395781/25000000000000000:ℚ) (309729720077,311366315616), powerIntervalFromScaled (77606414193897671/500000000000000000:ℚ) (641920113888,644599099650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (9000870882437,9005341168917), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9222221144275,9225744060756)⟩,⟨powerIntervalFromScaled (186079951035952329/500000000000000000:ℚ) (2329613538348,2334766917923), powerIntervalFromScaled (10617196189694219/25000000000000000:ℚ) (2830085869537,2835509301393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12524605190747,12537974474091), powerIntervalFromScaled (567930197/503872000:ℚ) (12872612373157,12888027055071)⟩,⟨powerIntervalFromScaled (2965801320202329/500000000000000000:ℚ) (5221597033,5281794590), powerIntervalFromScaled (1807860418919219/25000000000000000:ℚ) (208244325411,209470765486)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14474083492694,14499471365353), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14756622257648,14783860174657)⟩,⟨powerIntervalFromScaled (22937332403857683/250000000000000000:ℚ) (295764132817,297347741938), powerIntervalFromScaled (155233624721629217/1000000000000000000:ℚ) (642046888378,644726210118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9222221144275,9225744060756), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9446414320091,9448952264634)⟩,⟨powerIntervalFromScaled (378257166280670783/1000000000000000000:ℚ) (2386087111585,2391278543000), powerIntervalFromScaled (108359226306617317/250000000000000000:ℚ) (2916438665445,2921894377003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12872612373157,12888027055071), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13225640554857,13243175975070)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17099445584567317/250000000000000000:ℚ) (191835613124,192989437399)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14756622257648,14783860174657), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (86746202886390937/1000000000000000000:ℚ) (272302510902,273794818758), powerIntervalFromScaled (153178628173212659/1000000000000000000:ℚ) (629558618628,632204659920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9446414320091,9448952264634), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018)⟩,⟨powerIntervalFromScaled (386441330299587341/1000000000000000000:ℚ) (2462569959196,2467809699249), powerIntervalFromScaled (444274590869309063/1000000000000000000:ℚ) (3024556164981,3030046835541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13225640554857,13243175975070), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66351967392709063/1000000000000000000:ℚ) (183438579557,184554426935)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (616963241/503872000:ℚ) (15330327219441,15361400615549)⟩,⟨powerIntervalFromScaled (19910181425012599/250000000000000000:ℚ) (240074596795,241436407347), powerIntervalFromScaled (149028458621742591/1000000000000000000:ℚ) (604579850925,607158187301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9673454277766,9674969279018), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903344847025,9903798567467)⟩,⟨powerIntervalFromScaled (396731746186457409/1000000000000000000:ℚ) (2559830149821,2565126128546), powerIntervalFromScaled (114304358523587401/250000000000000000:ℚ) (3155320883626,3160846018939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13583696822999,13603429082037), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13946788184821,13968794136417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16548294892762401/250000000000000000:ℚ) (182791905346,183904804085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15330327219441,15361400615549), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15621499138388,15654558587779)⟩,⟨powerIntervalFromScaled (70417186169811731/1000000000000000000:ℚ) (200241833121,201433114772), powerIntervalFromScaled (14276485851503941/100000000000000000:ℚ) (567502679049,569977603011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903344847025,9903798567467), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10135443559366,10136089820227)⟩,⟨powerIntervalFromScaled (40908201824016059/100000000000000000:ℚ) (2678146137868,2683502988411), powerIntervalFromScaled (472281051071788269/1000000000000000000:ℚ) (3309734714560,3315289984441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13946788184821,13968794136417), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14314921569532,14339278813205)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67936717292188269/1000000000000000000:ℚ) (189932641835,191077909598)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15621499138388,15654558587779), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16212495987365,16249665700818)⟩,⟨powerIntervalFromScaled (16151532931892207/1000000000000000000:ℚ) (22857353751,23069147857), powerIntervalFromScaled (164272542616931363/1000000000000000000:ℚ) (697902617549,700726367822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10135443559366,10136089820227), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10607194204432,10610157965661)⟩,⟨powerIntervalFromScaled (399678230898768637/1000000000000000000:ℚ) (2587901221045,2593212378822), powerIntervalFromScaled (532454024970307793/1000000000000000000:ℚ) (3949644414032,3955213251416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14314921569532,14339278813205), powerIntervalFromScaled (1040238779/856582400:ℚ) (15066341745204,15095637318597)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (114506223953707793/1000000000000000000:ℚ) (409993083990,411984192063)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16212495987365,16249665700818), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16815048773228,16856514976054)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35403642053297319/250000000000000000:ℚ) (560775998225,563231772668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10607194204432,10610157965661), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11090247992197,11095688334337)⟩,⟨powerIntervalFromScaled (108617023989627681/250000000000000000:ℚ) (2926671325958,2932130603248), powerIntervalFromScaled (14461455135923049/25000000000000000:ℚ) (4462771805592,4468236277122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15066341745204,15095637318597), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15838011290848,15872564362958)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3313586283993049/25000000000000000:ℚ) (508644473038,510947559987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16815048773228,16856514976054), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17429179502166,17475130809211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (110248379630667147/1000000000000000000:ℚ) (387721768000,389637722280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11090247992197,11095688334337), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11584631196958,11592709995574)⟩,⟨powerIntervalFromScaled (477993701733032853/1000000000000000000:ℚ) (3368911134873,3374475028112), powerIntervalFromScaled (633231859034262537/1000000000000000000:ℚ) (5099371707792,5104583163526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15838011290848,15872564362958), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (158455529169162537/1000000000000000000:ℚ) (661784500669,664515671365)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17429179502166,17475130809211), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18054909847050,18105537230618)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22482568802962393/200000000000000000:ℚ) (398993359700,400947586114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11584631196958,11592709995574), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12090369609036,12101251489191)⟩,⟨powerIntervalFromScaled (530366051905256577/1000000000000000000:ℚ) (3926837071903,3932408292800), powerIntervalFromScaled (139373534907122393/200000000000000000:ℚ) (5872377661784,5877120849609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16629983009082,16670118463953), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17442308614142,17488356946476)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38466498664642393/200000000000000000:ℚ) (880523856242,883774879583)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18054909847050,18105537230618), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18692261157974,18747757916712)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86498763125260723/500000000000000000:ℚ) (753219160186,756179236713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12090369609036,12101251489191), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12607488553320,12621340845692)⟩,⟨powerIntervalFromScaled (591687408432935721/1000000000000000000:ℚ) (4614017232581,4619433377849), powerIntervalFromScaled (384725775025960723/500000000000000000:ℚ) (6795771331240,6799754026347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17442308614142,17488356946476), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18275038778447,18327335993424)⟩,⟨powerIntervalFromScaled (21087893659735721/1000000000000000000:ℚ) (33863835253,34157244380), powerIntervalFromScaled (117128824770660723/500000000000000000:ℚ) (1177525864045,1181352561666)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18692261157974,18747757916712), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19341254472295,19401816200984)⟩,⟨powerIntervalFromScaled (3717156593301747/100000000000000000:ℚ) (78088246528,78665084968), powerIntervalFromScaled (242586296437083617/1000000000000000000:ℚ) (1239748775332,1243680547687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12607488553320,12621340845692), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13136012906756,13153005605303)⟩,⟨powerIntervalFromScaled (66205262550111747/100000000000000000:ℚ) (5445119895345,5450142381845), powerIntervalFromScaled (851063556902483617/1000000000000000000:ℚ) (7884399585448,7887242593307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18275038778447,18327335993424), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19128223176193,19187110693229)⟩,⟨powerIntervalFromScaled (5864211670851747/100000000000000000:ℚ) (152905369464,153877969979), powerIntervalFromScaled (284308534389783617/1000000000000000000:ℚ) (1566471684385,1570882209812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19341254472295,19401816200984), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (160627276385362769/500000000000000000:ℚ) (1875549695998,1880316825558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13136012906756,13153005605303), powerIntervalFromScaled (232871063/200761500:ℚ) (13675967114844,13696272835935)⟩,⟨powerIntervalFromScaled (741550195499835139/1000000000000000000:ℚ) (6435700017749,6440003419307), powerIntervalFromScaled (470889354662312769/500000000000000000:ℚ) (9153819830529,9155047426487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19128223176193,19187110693229), powerIntervalFromScaled (371798021/267682000:ℚ) (20001910524208,20067735084426)⟩,⟨powerIntervalFromScaled (104403970650735139/1000000000000000000:ℚ) (357811249248,359623185607), powerIntervalFromScaled (171278841190462769/500000000000000000:ℚ) (2061713723576,2066657370937)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T20Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T20Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T20Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T20Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T20Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T20Pack4Fast.wy smallRowParametersB1T20Pack4Fast.wz smallRowParametersB1T20Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9264338273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5736434273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-245389/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9010792273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7446720273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-651007/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9095572273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2634748273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-2283/40000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9200077273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4772285273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-69121/200000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB1T17Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB1T18Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB1T19Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB1T20Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
