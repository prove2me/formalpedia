-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_24_25_26
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:40:48.786922+00:00
-- url     : https://prove2.me/submissions/f23110bf-c295-4e7b-b480-f0ae72259c81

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

def smallRowParametersB7T24Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7639565273129/8000000000000:ℚ),(5249765273129/8000000000000:ℚ),(-20081/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35516299658941299/40000000000000000:ℚ) (8405703038502,8407815794677)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787)⟩,⟨powerIntervalFromScaled (387894362819970029/500000000000000000:ℚ) (6901349158397,6905053869500), powerIntervalFromScaled (476555823451864671/500000000000000000:ℚ) (9322504759272,9323451192089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (1776981197/6424368000:ℚ) (607069313351,614921610760)⟩,⟨powerIntervalFromScaled (407806544071320029/500000000000000000:ℚ) (7424949235498,7428148921612), powerIntervalFromScaled (486131258048914671/500000000000000000:ℚ) (9597405370983,9597976075749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (837540147/2141456000:ℚ) (1291832846618,1304017315042)⟩,⟨powerIntervalFromScaled (373351758857220029/500000000000000000:ℚ) (6526662347619,6530693426838), powerIntervalFromScaled (463739796742564671/500000000000000000:ℚ) (8958540247641,8959966055724)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210)⟩,⟨powerIntervalFromScaled (6820592204814221/7812500000000000:ℚ) (8200831437006,8203185595374), powerIntervalFromScaled (229371477143342929/250000000000000000:ℚ) (8817878378748,8819483772747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (607069313351,614921610760), powerIntervalFromScaled (310303069/1027898880:ℚ) (734584530203,743435715755)⟩,⟨powerIntervalFromScaled (28722504386303759/31250000000000000:ℚ) (8840832254790,8842408563153), powerIntervalFromScaled (239258039536167929/250000000000000000:ℚ) (9378576260995,9379446996434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1291832846618,1304017315042), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1480837453636,1493868611365)⟩,⟨powerIntervalFromScaled (26377401587522509/31250000000000000:ℚ) (7806504948434,7809302756960), powerIntervalFromScaled (222138951204492929/250000000000000000:ℚ) (8414670383151,8416772406860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356)⟩,⟨powerIntervalFromScaled (437614056756970643/500000000000000000:ℚ) (8230932281471,8233251430940), powerIntervalFromScaled (919108188988679289/1000000000000000000:ℚ) (8840664321462,8842240842931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (734584530203,743435715755), powerIntervalFromScaled (1401204777/4282912000:ℚ) (875350851770,885185994983)⟩,⟨powerIntervalFromScaled (464020049175620643/500000000000000000:ℚ) (8966450170812,8967865784870), powerIntervalFromScaled (964908654818979289/1000000000000000000:ℚ) (9491546639696,9492263395111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1480837453636,1493868611365), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1683883423224,1697700392369)⟩,⟨powerIntervalFromScaled (423394329306320643/500000000000000000:ℚ) (7843170166665,7845927916032), powerIntervalFromScaled (890283362475679289/1000000000000000000:ℚ) (8438580347199,8440653687065)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825)⟩,⟨powerIntervalFromScaled (873274915981978597/1000000000000000000:ℚ) (8204112823181,8206463172865), powerIntervalFromScaled (916635709596964339/1000000000000000000:ℚ) (8805944213324,8807564695403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (875350851770,885185994983), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1029561668065,1040354817180)⟩,⟨powerIntervalFromScaled (933286600346478597/1000000000000000000:ℚ) (9040596207662,9041915775855), powerIntervalFromScaled (969162582051264339/1000000000000000000:ℚ) (9552736710967,9553369250822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1683883423224,1697700392369), powerIntervalFromScaled (159992501/342632960:ℚ) (1901120594353,1915653518297)⟩,⟨powerIntervalFromScaled (845756730234778597/1000000000000000000:ℚ) (7829211507640,7831984537028), powerIntervalFromScaled (888309324905864339/1000000000000000000:ℚ) (8411260765359,8413366871460)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1746886606138,1760923806713)⟩,⟨powerIntervalFromScaled (879699004784324383/1000000000000000000:ℚ) (8292426149271,8294673284155), powerIntervalFromScaled (180465684071070897/200000000000000000:ℚ) (8605881158067,8607751069604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1029561668065,1040354817180), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1111765895628,1123025022715)⟩,⟨powerIntervalFromScaled (943488883184124383/1000000000000000000:ℚ) (9185329791961,9186459352457), powerIntervalFromScaled (192411717803950897/200000000000000000:ℚ) (9450619690773,9451392455802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1901120594353,1915653518297), powerIntervalFromScaled (24648527087/51394944000:ℚ) (2015105804438,2029967796205)⟩,⟨powerIntervalFromScaled (852794605835124383/1000000000000000000:ℚ) (7924566699786,7927234634242), powerIntervalFromScaled (174980539278190897/200000000000000000:ℚ) (8226462045090,8228786403758)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1746886606138,1760923806713), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568)⟩,⟨powerIntervalFromScaled (875579383431558971/1000000000000000000:ℚ) (8235758515902,8238072037386), powerIntervalFromScaled (449042666417035033/500000000000000000:ℚ) (8546828287204,8548770545224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1111765895628,1123025022715), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070)⟩,⟨powerIntervalFromScaled (943267038781358971/1000000000000000000:ℚ) (9182174914903,9183308652481), powerIntervalFromScaled (480798701942535033/500000000000000000:ℚ) (9444002317736,9444784114790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24648527087/51394944000:ℚ) (2015105804438,2029967796205), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2132691923753,2147862302458)⟩,⟨powerIntervalFromScaled (849392127142558971/1000000000000000000:ℚ) (7878421524306,7881140525625), powerIntervalFromScaled (435631706502035033/500000000000000000:ℚ) (8176521648322,8178903963746)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2000871774985,2015694330126)⟩,⟨powerIntervalFromScaled (217609490387823149/250000000000000000:ℚ) (8165207669909,8167603054257), powerIntervalFromScaled (892826712005228573/1000000000000000000:ℚ) (8473820058482,8475850944228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1286480427718,1298639145314)⟩,⟨powerIntervalFromScaled (235535870008123149/250000000000000000:ℚ) (9166201896919,9167356758842), powerIntervalFromScaled (960241591733928573/1000000000000000000:ℚ) (9424556746621,9425365046064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2132691923753,2147862302458), powerIntervalFromScaled (8649276987/17131648000:ℚ) (2253895855563,2269352907515)⟩,⟨powerIntervalFromScaled (211268025953098149/250000000000000000:ℚ) (7819955051977,7822738194228), powerIntervalFromScaled (866712245165428573/1000000000000000000:ℚ) (8114203008144,8116657026853)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2000871774985,2015694330126), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521)⟩,⟨powerIntervalFromScaled (864278039079559573/1000000000000000000:ℚ) (8080933488529,8083425503950), powerIntervalFromScaled (886556287282011463/1000000000000000000:ℚ) (8387023141180,8389158209764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1286480427718,1298639145314), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1379032306187,1391622194756)⟩,⟨powerIntervalFromScaled (940122001056059573/1000000000000000000:ℚ) (9137485742109,9138678479987), powerIntervalFromScaled (957995422008711463/1000000000000000000:ℚ) (9392369169946,9393221210397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8649276987/17131648000:ℚ) (2253895855563,2269352907515), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2378734150791,2394455147030)⟩,⟨powerIntervalFromScaled (839838705828659573/1000000000000000000:ℚ) (7749311432440,7752171231211), powerIntervalFromScaled (861253879224211463/1000000000000000000:ℚ) (8039660889192,8042199766308)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396)⟩,⟨powerIntervalFromScaled (421363460055366077/500000000000000000:ℚ) (7788273316901,7791090952093), powerIntervalFromScaled (884870022575792897/1000000000000000000:ℚ) (8363729554451,8365892362055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1379032306187,1391622194756), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798)⟩,⟨powerIntervalFromScaled (463605721585266077/500000000000000000:ℚ) (8954756851718,8956187532138), powerIntervalFromScaled (960455388978992897/1000000000000000000:ℚ) (9427622267882,9428426393169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2378734150791,2394455147030), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2639378367793,2655555088118)⟩,⟨powerIntervalFromScaled (410229677719266077/500000000000000000:ℚ) (7489486379987,7492620044400), powerIntervalFromScaled (860485204518592897/1000000000000000000:ℚ) (8029180936468,8031731664030)⟩⟩])

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2718334199882,2734625065165)⟩,⟨powerIntervalFromScaled (824400980042158733/1000000000000000000:ℚ) (7542106255387,7545185494240), powerIntervalFromScaled (54141890956664401/62500000000000000:ℚ) (8108158906888,8110619843172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1784330746737,1798493855382)⟩,⟨powerIntervalFromScaled (918014101020458733/1000000000000000000:ℚ) (8825295135159,8826891140565), powerIntervalFromScaled (59407255623839401/62500000000000000:ℚ) (9285441279216,9286437480929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2639378367793,2655555088118), powerIntervalFromScaled (14598045323/25697472000:ℚ) (2914750513133,2931280266784)⟩,⟨powerIntervalFromScaled (804735459880258733/1000000000000000000:ℚ) (7280736643190,7284080918057), powerIntervalFromScaled (52752547942745651/62500000000000000:ℚ) (7806017441087,7808815780572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2718334199882,2734625065165), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383)⟩,⟨powerIntervalFromScaled (401030995972128237/500000000000000000:ℚ) (7245429390710,7248808438779), powerIntervalFromScaled (843737949129915971/1000000000000000000:ℚ) (7801926611977,7804729405178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1784330746737,1798493855382), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238)⟩,⟨powerIntervalFromScaled (452647701079378237/500000000000000000:ℚ) (8647250045156,8649068926021), powerIntervalFromScaled (937138294444415971/1000000000000000000:ℚ) (9095152624456,9096400960790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/25697472000:ℚ) (2914750513133,2931280266784), powerIntervalFromScaled (762384863/1284873600:ℚ) (3204971800638,3221744339022)⟩,⟨powerIntervalFromScaled (392717425240178237/500000000000000000:ℚ) (7027062868664,7030651406757), powerIntervalFromScaled (824096317804815971/1000000000000000000:ℚ) (7538034934644,7541118403517)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (411903806470012769/500000000000000000:ℚ) (7534177498529,7537264972268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (463430217964112769/500000000000000000:ℚ) (8949805169850,8951242223660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3204971800638,3221744339022), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (403596409968212769/500000000000000000:ℚ) (7313237574176,7316549620896)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661)⟩,⟨powerIntervalFromScaled (2826364249339/10000000000000:ℚ) (1578839084448,1583061970119), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870)⟩,⟨powerIntervalFromScaled (540851702213/1000000000000:ℚ) (4074485377203,4079782480250), powerIntervalFromScaled (219606621028726851/250000000000000000:ℚ) (8274908853156,8277176569643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604)⟩,⟨powerIntervalFromScaled (845853744599/2500000000000:ℚ) (2053375113448,2058084436682), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (266938269960929971/500000000000000000:ℚ) (3997951637733,4003259087559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (108008861811514967/500000000000000000:ℚ) (1066111102061,1069570181331), powerIntervalFromScaled (396438052504579971/500000000000000000:ℚ) (7124529233854,7128025461819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (294893116402929971/500000000000000000:ℚ) (4624065248789,4629229174973)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16845540032465,16886072419192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12482536257905299/40000000000000000:ℚ) (1824630925798,1829128218949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291)⟩,⟨powerIntervalFromScaled (7220005897698701/40000000000000000:ℚ) (820050300956,823023473650), powerIntervalFromScaled (567929846178981357/1000000000000000000:ℚ) (4375890443657,4381126932266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (453519761/377904000:ℚ) (14855796993003,14882918492964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (307100574266181357/1000000000000000000:ℚ) (1782396909700,1786850657685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16845540032465,16886072419192), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (508302524301455381/1000000000000000000:ℚ) (3721300484631,3726627347704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291), powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089)⟩,⟨powerIntervalFromScaled (80115498159344619/1000000000000000000:ℚ) (250332239812,251671602945), powerIntervalFromScaled (33542361477190047/62500000000000000:ℚ) (4028632768839,4033936323120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14855796993003,14882918492964), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15384999857021297/62500000000000000:ℚ) (1290246051671,1294074984834)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22222468973036,22304394081634)⟩,⟨powerIntervalFromScaled (37554769874935993/200000000000000000:ℚ) (868769858923,871846855458), powerIntervalFromScaled (500434956646258421/1000000000000000000:ℚ) (3637459473592,3642786441210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542)⟩,⟨powerIntervalFromScaled (139363381662941579/1000000000000000000:ℚ) (562014012959,564360130883), powerIntervalFromScaled (79292299064384007/200000000000000000:ℚ) (2588452453161,2593519713753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19233754422743,19291816291740)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199177177656858421/1000000000000000000:ℚ) (946909562341,950144891039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22222468973036,22304394081634), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144)⟩,⟨powerIntervalFromScaled (250547651231833433/1000000000000000000:ℚ) (1323979540348,1327858988417), powerIntervalFromScaled (116888317560221847/200000000000000000:ℚ) (4562979701791,4568163317117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955)⟩,⟨powerIntervalFromScaled (21812077483558153/200000000000000000:ℚ) (392821838737,394666165982), powerIntervalFromScaled (384441158824666567/1000000000000000000:ℚ) (2474612718342,2479618497450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19233754422743,19291816291740), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20829115529309,20899666592854)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (49027091354421847/200000000000000000:ℚ) (1282408743910,1286225759169)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996)⟩,⟨powerIntervalFromScaled (62278621262910717/200000000000000000:ℚ) (1818908423940,1823399900605), powerIntervalFromScaled (10418036750034867/15625000000000000:ℚ) (5531515518702,5536257136825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790)⟩,⟨powerIntervalFromScaled (323398169993627/3906250000000000:ℚ) (262633217329,264020067493), powerIntervalFromScaled (75324677019229283/200000000000000000:ℚ) (2401446138926,2406408421006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20829115529309,20899666592854), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22493222189701,22577405397875)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8973986215316609/31250000000000000:ℚ) (1615950958857,1620218633331)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27321482760710,27448322362562)⟩,⟨powerIntervalFromScaled (445317298554429311/1000000000000000000:ℚ) (3067369818058,3072619739017), powerIntervalFromScaled (637455762722364937/1000000000000000000:ℚ) (5180060928243,5184993787651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334)⟩,⟨powerIntervalFromScaled (140991351800435063/1000000000000000000:ℚ) (571630343085,574002512096), powerIntervalFromScaled (298015272570670689/1000000000000000000:ℚ) (1705894328957,1710265483602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22493222189701,22577405397875), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23351185345395,23442623204764)⟩,⟨powerIntervalFromScaled (69018194739429311/1000000000000000000:ℚ) (201337085620,202478114958), powerIntervalFromScaled (236885846942564937/1000000000000000000:ℚ) (1219855225603,1223574593651)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27321482760710,27448322362562), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (238384138035387231/500000000000000000:ℚ) (3388924465368,3394235052586), powerIntervalFromScaled (674695940592457823/1000000000000000000:ℚ) (5628025651624,5632709012804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (133244229939042177/1000000000000000000:ℚ) (526332978283,528580314747), powerIntervalFromScaled (147542401180662769/500000000000000000:ℚ) (1681445189299,1685788910690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23351185345395,23442623204764), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (39869267269637231/500000000000000000:ℚ) (248613430427,249946089264), powerIntervalFromScaled (252578093296657823/1000000000000000000:ℚ) (1339682810011,1343585346428)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T24Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T24Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (120138137/321218400:ℚ) (1171870017899,1183451973642)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (1851033307/6424368000:ℚ) (663579154247,671888018180)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453)⟩,⟨powerIntervalFromScaled (13829686046378703/62500000000000000:ℚ) (1104225543862,1107751979738), powerIntervalFromScaled (29648335735753299/40000000000000000:ℚ) (6456616567254,6460705261017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1171870017899,1183451973642), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (17668621206291203/62500000000000000:ℚ) (1579341088939,1583564588824), powerIntervalFromScaled (30465966509541299/40000000000000000:ℚ) (6718373918589,6722241785457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (663579154247,671888018180), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (21042344535572453/62500000000000000:ℚ) (2038639467542,2043336290631), powerIntervalFromScaled (32499129964149299/40000000000000000:ℚ) (7383296931818,7386538798242)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651)⟩,⟨powerIntervalFromScaled (261565795676770029/500000000000000000:ℚ) (3880954694695,3886273850105), powerIntervalFromScaled (20030716081983611/31250000000000000:ℚ) (5221984791852,5226896605935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (713423611/1284873600:ℚ) (2773204000763,2789567967035)⟩,⟨powerIntervalFromScaled (299074226257570029/500000000000000000:ℚ) (4720151960206,4725282559238), powerIntervalFromScaled (10973732130140243/15625000000000000:ℚ) (5967780229268,5972239724886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2256619014966,2272082157363)⟩,⟨powerIntervalFromScaled (324948516741170029/500000000000000000:ℚ) (5328412096452,5333268307620), powerIntervalFromScaled (369219992609949/488281250000000:ℚ) (6647792390067,6651721278152)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152)⟩,⟨powerIntervalFromScaled (558714115882736277/1000000000000000000:ℚ) (4272550215314,4277810978258), powerIntervalFromScaled (617150693007725311/1000000000000000000:ℚ) (4940800447248,4945843898272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2773204000763,2789567967035), powerIntervalFromScaled (2455702391/4282912000:ℚ) (2974347786522,2990937809230)⟩,⟨powerIntervalFromScaled (641048358774936277/1000000000000000000:ℚ) (5222763670386,5227675088863), powerIntervalFromScaled (692113927868325311/1000000000000000000:ℚ) (5841531302417,5846077337499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2256619014966,2272082157363), powerIntervalFromScaled (27077601149/51394944000:ℚ) (2473339545811,2489240414969)⟩,⟨powerIntervalFromScaled (691218098201036277/1000000000000000000:ℚ) (5830489384421,5835042801956), powerIntervalFromScaled (743772426448025311/1000000000000000000:ℚ) (6489270359377,6493332330506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656)⟩,⟨powerIntervalFromScaled (139502781848281503/250000000000000000:ℚ) (4264699317592,4269961777984), powerIntervalFromScaled (307518093835264671/500000000000000000:ℚ) (4916090534984,4921144466231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (2974347786522,2990937809230), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148)⟩,⟨powerIntervalFromScaled (162003212785981503/250000000000000000:ℚ) (5305860081922,5310728334190), powerIntervalFromScaled (348669514291064671/500000000000000000:ℚ) (5906066567355,5910568853303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/51394944000:ℚ) (2473339545811,2489240414969), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2700855743130,2717122258966)⟩,⟨powerIntervalFromScaled (174072529090531503/250000000000000000:ℚ) (5893093506559,5897604669333), powerIntervalFromScaled (373719926326614671/500000000000000000:ℚ) (6536066432364,6540089693454)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994)⟩,⟨powerIntervalFromScaled (4326517103420471/7812500000000000:ℚ) (4217700773461,4222972956843), powerIntervalFromScaled (152357252296092929/250000000000000000:ℚ) (4850755166089,4855835940155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3399612488292,3416479524549)⟩,⟨powerIntervalFromScaled (20369242483822509/31250000000000000:ℚ) (5351408552819,5356252343439), powerIntervalFromScaled (174856364885317929/250000000000000000:ℚ) (5931898508941,5936382996739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2700855743130,2717122258966), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2939246351563,2955801548014)⟩,⟨powerIntervalFromScaled (1363053822530899/1953125000000000:ℚ) (5912804903515,5917302562486), powerIntervalFromScaled (186913378791692929/250000000000000000:ℚ) (6538796017672,6542817005844)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4532805670177,4549287651571)⟩,⟨powerIntervalFromScaled (280814966346220643/500000000000000000:ℚ) (4305162312473,4310415801350), powerIntervalFromScaled (295167551926057543/500000000000000000:ℚ) (4630352955462,4635514788462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3399612488292,3416479524549), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3510746589672,3527644448690)⟩,⟨powerIntervalFromScaled (331897126490270643/500000000000000000:ℚ) (5495677895142,5500440528348), powerIntervalFromScaled (344190796513207543/500000000000000000:ℚ) (5795570378059,5800146942594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2939246351563,2955801548014), powerIntervalFromScaled (59732172613/102789888000:ℚ) (3062543474942,3079212657717)⟩,⟨powerIntervalFromScaled (354318716038920643/500000000000000000:ℚ) (6046375266047,6050778931511), powerIntervalFromScaled (367209103349657543/500000000000000000:ℚ) (6370392857170,6374550962284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4532805670177,4549287651571), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819)⟩,⟨powerIntervalFromScaled (55676049450021571/100000000000000000:ℚ) (4250743653461,4256009079572), powerIntervalFromScaled (585086540821579289/1000000000000000000:ℚ) (4570337458560,4575518764680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3510746589672,3527644448690), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911)⟩,⟨powerIntervalFromScaled (66315647579101571/100000000000000000:ℚ) (5487966017679,5492733128994), powerIntervalFromScaled (687292448872079289/1000000000000000000:ℚ) (5782179981808,5786765341923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59732172613/102789888000:ℚ) (3062543474942,3079212657717), powerIntervalFromScaled (894817157/1511616000:ℚ) (3188587600063,3205349752863)⟩,⟨powerIntervalFromScaled (70669458949581571/100000000000000000:ℚ) (6022174251282,6026595266299), powerIntervalFromScaled (732112760345079289/1000000000000000000:ℚ) (6341200920278,6345382144103)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4846782350659,4862911786678)⟩,⟨powerIntervalFromScaled (551030903396678597/1000000000000000000:ℚ) (4186992693524,4192270821005), powerIntervalFromScaled (578979820498881651/1000000000000000000:ℚ) (4500820933978,4506023369898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3738832505302,3755743604179)⟩,⟨powerIntervalFromScaled (661747721646578597/1000000000000000000:ℚ) (5470943749648,5475720689894), powerIntervalFromScaled (685435132377381651/1000000000000000000:ℚ) (5759367904139,5763968145203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3188587600063,3205349752863), powerIntervalFromScaled (61962960739/102789888000:ℚ) (3317387890640,3334221421068)⟩,⟨powerIntervalFromScaled (703899939957678597/1000000000000000000:ℚ) (5987416453797,5991862140278), powerIntervalFromScaled (728958195968581651/1000000000000000000:ℚ) (6301325916778,6305538405665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4846782350659,4862911786678), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261)⟩,⟨powerIntervalFromScaled (544445206921998763/1000000000000000000:ℚ) (4114092735483,4119383664679), powerIntervalFromScaled (572019432162364339/1000000000000000000:ℚ) (4421997741340,4427222255385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3738832505302,3755743604179), powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811)⟩,⟨powerIntervalFromScaled (659572299366998763/1000000000000000000:ℚ) (5444690467027,5449482416088), powerIntervalFromScaled (682814416698064339/1000000000000000000:ℚ) (5727227978946,5731848963923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/102789888000:ℚ) (3317387890640,3334221421068), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3448953373647,3465836120253)⟩,⟨powerIntervalFromScaled (700257416422798763/1000000000000000000:ℚ) (5942208816233,5946686154793), powerIntervalFromScaled (724958878164264339/1000000000000000000:ℚ) (6250887102690,6255138616537)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5172171451116,5187837209434)⟩,⟨powerIntervalFromScaled (537007664512224383/1000000000000000000:ℚ) (4032250716087,4037553788668), powerIntervalFromScaled (112842021652270897/200000000000000000:ℚ) (4334085567668,4339332306134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811), powerIntervalFromScaled (5610017971/8565824000:ℚ) (3974708928158,3991566593938)⟩,⟨powerIntervalFromScaled (656634726061824383/1000000000000000000:ℚ) (5409302732213,5414114622322), powerIntervalFromScaled (135887062845410897/200000000000000000:ℚ) (5685871196768,5690518490490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3448953373647,3465836120253), powerIntervalFromScaled (12838749773/20557977600:ℚ) (3583292943772,3600202182891)⟩,⟨powerIntervalFromScaled (695771167166524383/1000000000000000000:ℚ) (5886678414759,5891193951809), powerIntervalFromScaled (144023883692310897/200000000000000000:ℚ) (6190023820750,6194321641117)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5172171451116,5187837209434), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287)⟩,⟨powerIntervalFromScaled (528722767259658971/1000000000000000000:ℚ) (3941697727102,3947011432569), powerIntervalFromScaled (277778424168135033/500000000000000000:ℚ) (4237325943637,4242594158646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (3974708928158,3991566593938), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918)⟩,⟨powerIntervalFromScaled (652939746996558971/1000000000000000000:ℚ) (5364894353481,5369730793802), powerIntervalFromScaled (337651550316035033/500000000000000000:ℚ) (5635425804768,5640104599631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/20557977600:ℚ) (3583292943772,3600202182891), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034)⟩,⟨powerIntervalFromScaled (690445575384958971/1000000000000000000:ℚ) (5820972629699,5825532385726), powerIntervalFromScaled (357222349535335033/500000000000000000:ℚ) (6118895702532,6123246542039)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5509034372565,5524121336512)⟩,⟨powerIntervalFromScaled (129898815228173149/250000000000000000:ℚ) (3842689653119,3848011536818), powerIntervalFromScaled (546064947075228573/1000000000000000000:ℚ) (4131984872641,4137272831656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4218415315065,4235150358685)⟩,⟨powerIntervalFromScaled (162123089673848149/250000000000000000:ℚ) (5311596505135,5316461707703), powerIntervalFromScaled (670423343023928573/1000000000000000000:ℚ) (5576037472186,5580752515301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034), powerIntervalFromScaled (66424536991/102789888000:ℚ) (3860329287830,3877221125148)⟩,⟨powerIntervalFromScaled (171071320512273149/250000000000000000:ℚ) (5745259387609,5749868766687), powerIntervalFromScaled (707939900776928573/1000000000000000000:ℚ) (6037682945971,6042092859053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5509034372565,5524121336512), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5681787302238,5696540476672)⟩,⟨powerIntervalFromScaled (509630172864459573/1000000000000000000:ℚ) (3735507939981,3740834512789), powerIntervalFromScaled (535740027524011463/1000000000000000000:ℚ) (4018353586914,4023658484117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4218415315065,4235150358685), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056)⟩,⟨powerIntervalFromScaled (643297836026059573/1000000000000000000:ℚ) (5249557913713,5254455620773), powerIntervalFromScaled (664801933274011463/1000000000000000000:ℚ) (5507869529171,5512625051058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/102789888000:ℚ) (3860329287830,3877221125148), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4003043226721,4019890077763)⟩,⟨powerIntervalFromScaled (677295212755359573/1000000000000000000:ℚ) (5659727481432,5664391182026), powerIntervalFromScaled (700610535997511463/1000000000000000000:ℚ) (5946586677222,5951060972316)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5681787302238,5696540476672), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433)⟩,⟨powerIntervalFromScaled (240509066603516077/500000000000000000:ℚ) (3433144395878,3438459773045), powerIntervalFromScaled (530179889373892897/1000000000000000000:ℚ) (3957576843738,3962888900345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748)⟩,⟨powerIntervalFromScaled (312249621537766077/500000000000000000:ℚ) (5026978096986,5031983604427), powerIntervalFromScaled (664036936404492897/1000000000000000000:ℚ) (5498613272942,5503374197529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4003043226721,4019890077763), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4296904670771,4313586294645)⟩,⟨powerIntervalFromScaled (327328117392916077/500000000000000000:ℚ) (5385509725433,5390334834840), powerIntervalFromScaled (698054296925592897/1000000000000000000:ℚ) (5914918243326,5919414448854)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455)⟩,⟨powerIntervalFromScaled (418727196413158733/1000000000000000000:ℚ) (2803534479820,2808698356923), powerIntervalFromScaled (511974078559915971/1000000000000000000:ℚ) (3760632230451,3765958098747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748), powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758)⟩,⟨powerIntervalFromScaled (582931111182858733/1000000000000000000:ℚ) (4545762517046,4550951468807), powerIntervalFromScaled (655697347021515971/1000000000000000000:ℚ) (5398025843472,5402844017884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4296904670771,4313586294645), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4918590244574,4934625732392)⟩,⟨powerIntervalFromScaled (604400913319458733/1000000000000000000:ℚ) (4792402368363,4797506040850), powerIntervalFromScaled (685880902041015971/1000000000000000000:ℚ) (5764840376356,5769437059469)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (224881800559562769/500000000000000000:ℚ) (3112212473284,3117473671289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (307165099454762769/500000000000000000:ℚ) (4907849123217,4912906509992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4918590244574,4934625732392), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (317915487771412769/500000000000000000:ℚ) (5160784543887,5165726915375)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060)⟩,⟨powerIntervalFromScaled (112439003997/500000000000:ℚ) (1130589749034,1134161656329), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595)⟩,⟨powerIntervalFromScaled (330111165681/2000000000000:ℚ) (719599990057,722345543268), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609), powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131156898517485033/500000000000000000:ℚ) (1415783255929,1419793958601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078)⟩,⟨powerIntervalFromScaled (61995747622164967/500000000000000000:ℚ) (473805551421,475901003789), powerIntervalFromScaled (5617649399449683/15625000000000000:ℚ) (2243902634356,2248760165639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11567677869069,11575443597863)⟩,⟨powerIntervalFromScaled (12530823382914967/500000000000000000:ℚ) (45838037130,46196634803), powerIntervalFromScaled (2339459295723279/7812500000000000:ℚ) (1717911518020,1722295970072)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574)⟩,⟨powerIntervalFromScaled (127244514038636277/1000000000000000000:ℚ) (492073914100,494223103250), powerIntervalFromScaled (151149643245864671/500000000000000000:ℚ) (1741835848588,1746246411961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066)⟩,⟨powerIntervalFromScaled (59397506729535329/500000000000000000:ℚ) (445079856837,447088728178), powerIntervalFromScaled (256899917121663723/1000000000000000000:ℚ) (1373301172846,1377252245102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11567677869069,11575443597863), powerIntervalFromScaled (1143864817/1027898880:ℚ) (12610745210203,12624232790195)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (158470073395163723/1000000000000000000:ℚ) (678046314977,680691909775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (90716291335170029/500000000000000000:ℚ) (826246099405,829232703566), powerIntervalFromScaled (5816025210196493/15625000000000000:ℚ) (2360593017028,2365529614072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (1332326302697257/15625000000000000:ℚ) (274199929507,275630667692), powerIntervalFromScaled (118578978637079971/500000000000000000:ℚ) (1221902747928,1225625384526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1143864817/1027898880:ℚ) (12610745210203,12624232790195), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (58600114880529971/500000000000000000:ℚ) (436378393060,438360514308)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482)⟩,⟨powerIntervalFromScaled (33547212501257621/125000000000000000:ℚ) (1463847825955,1467923770332), powerIntervalFromScaled (14911124055065299/40000000000000000:ℚ) (2365713201946,2370653073887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12716109006751,12730197377612)⟩,⟨powerIntervalFromScaled (4140963908414701/40000000000000000:ℚ) (364035306616,365784760051), powerIntervalFromScaled (23280131573104879/125000000000000000:ℚ) (858429516533,861484816216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (60539423039/51394944000:ℚ) (14266774624342,14290156316173)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2098871845829299/40000000000000000:ℚ) (134905621224,135748797316)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788)⟩,⟨powerIntervalFromScaled (73397406055680219/250000000000000000:ℚ) (1669013774967,1673343350599), powerIntervalFromScaled (100572042238135657/250000000000000000:ℚ) (2644212577149,2649307286929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12716109006751,12730197377612), powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245)⟩,⟨powerIntervalFromScaled (23307144600439343/250000000000000000:ℚ) (312382631072,313953367255), powerIntervalFromScaled (44909921161544781/250000000000000000:ℚ) (814345810585,817306556875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60539423039/51394944000:ℚ) (14266774624342,14290156316173), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14843323680024,14870364846718)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18832847036385657/250000000000000000:ℚ) (228798607004,230052699030)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585)⟩,⟨powerIntervalFromScaled (317515290110292849/1000000000000000000:ℚ) (1871384797825,1875928646058), powerIntervalFromScaled (26908935159458373/62500000000000000:ℚ) (2919849734261,2925055784545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13628521126106,13647977917516)⟩,⟨powerIntervalFromScaled (5287280459722877/62500000000000000:ℚ) (271047027395,272465873953), powerIntervalFromScaled (174723855940207151/1000000000000000000:ℚ) (781998205365,784887378861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14843323680024,14870364846718), powerIntervalFromScaled (12554042233/10278988800:ℚ) (15432206558707,15463092704925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6057186961583373/62500000000000000:ℚ) (330590235673,332225288285)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771)⟩,⟨powerIntervalFromScaled (9046870820233621/25000000000000000:ℚ) (2265317409436,2270190095876), powerIntervalFromScaled (211875055547197303/500000000000000000:ℚ) (2852798088135,2857980663449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13628521126106,13647977917516), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13861957309240,13882833861324)⟩,⟨powerIntervalFromScaled (50677075825152697/500000000000000000:ℚ) (352942538550,354654564236), powerIntervalFromScaled (3744366105323879/25000000000000000:ℚ) (624390008429,626901029618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12554042233/10278988800:ℚ) (15432206558707,15463092704925), powerIntervalFromScaled (126655816393/102789888000:ℚ) (15731284969727,15764164051946)⟩,⟨powerIntervalFromScaled (764847476178621/25000000000000000:ℚ) (61343802830,61797642402), powerIntervalFromScaled (43389433705947303/500000000000000000:ℚ) (281322086053,282779493579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683)⟩,⟨powerIntervalFromScaled (373334161544418643/1000000000000000000:ℚ) (2370870024864,2375813178918), powerIntervalFromScaled (218216413212530901/500000000000000000:ℚ) (2978384278171,2983608997459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13861957309240,13882833861324), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564)⟩,⟨powerIntervalFromScaled (49369384943419099/500000000000000000:ℚ) (339717558769,341384299493), powerIntervalFromScaled (148171040343481357/1000000000000000000:ℚ) (614648202608,617134089313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126655816393/102789888000:ℚ) (15731284969727,15764164051946), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16033460912576,16068380361038)⟩,⟨powerIntervalFromScaled (38761725705218643/1000000000000000000:ℚ) (86675752725,87273339007), powerIntervalFromScaled (48056619630280901/500000000000000000:ℚ) (326602660839,328223755174)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075)⟩,⟨powerIntervalFromScaled (384462643338021219/1000000000000000000:ℚ) (2474814744686,2479820639518), powerIntervalFromScaled (448787766339255381/1000000000000000000:ℚ) (3102353231841,3107612031119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14335249433660,14359060178316)⟩,⟨powerIntervalFromScaled (96553842636644619/1000000000000000000:ℚ) (328792145800,330420912998), powerIntervalFromScaled (146998853766778781/1000000000000000000:ℚ) (607557878889,610025331453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16033460912576,16068380361038), powerIntervalFromScaled (128886604519/102789888000:ℚ) (16338739007774,16375746599647)⟩,⟨powerIntervalFromScaled (46593990505121219/1000000000000000000:ℚ) (113411489115,114148988104), powerIntervalFromScaled (105114799496455381/1000000000000000000:ℚ) (372235441999,374012246880)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520)⟩,⟨powerIntervalFromScaled (395257992730408547/1000000000000000000:ℚ) (2576981970413,2582043369949), powerIntervalFromScaled (115203107654749857/250000000000000000:ℚ) (3224528404881,3229813772592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14335249433660,14359060178316), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461)⟩,⟨powerIntervalFromScaled (23700506846725143/250000000000000000:ℚ) (320114251836,321712482365), powerIntervalFromScaled (146260516703191453/1000000000000000000:ℚ) (603105167501,605560982176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128886604519/102789888000:ℚ) (16338739007774,16375746599647), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16647123842483,16686267699785)⟩,⟨powerIntervalFromScaled (54088440708208547/1000000000000000000:ℚ) (141020299516,141892591002), powerIntervalFromScaled (28445270536374857/250000000000000000:ℚ) (417906671321,419831165469)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20263778807309,20329836899232)⟩,⟨powerIntervalFromScaled (208820750545731099/500000000000000000:ℚ) (2792921860943,2798081546673), powerIntervalFromScaled (113774627968924547/250000000000000000:ℚ) (3166287214935,3171560769036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14695846897116,14721941949148)⟩,⟨powerIntervalFromScaled (26422745783175453/250000000000000000:ℚ) (375219875718,377006569735), powerIntervalFromScaled (67017441756718901/500000000000000000:ℚ) (530901657764,533161833538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16647123842483,16686267699785), powerIntervalFromScaled (261119391227/205579776000:ℚ) (16802482711650,16842712854630)⟩,⟨powerIntervalFromScaled (36583199954181099/500000000000000000:ℚ) (219256772349,220472153656), powerIntervalFromScaled (26596526853874547/250000000000000000:ℚ) (378830370770,380628982381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20263778807309,20329836899232), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841)⟩,⟨powerIntervalFromScaled (21145418557281631/50000000000000000:ℚ) (2844523625764,2849703147106), powerIntervalFromScaled (115184654314836393/250000000000000000:ℚ) (3223773902712,3229059127174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14695846897116,14721941949148), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14817119983456,14843992545950)⟩,⟨powerIntervalFromScaled (26312920582438607/250000000000000000:ℚ) (372943767097,374722922198), powerIntervalFromScaled (6694240993683369/50000000000000000:ℚ) (530033578919,532291319545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261119391227/205579776000:ℚ) (16802482711650,16842712854630), powerIntervalFromScaled (26223478529/20557977600:ℚ) (16958619971031,16999948558588)⟩,⟨powerIntervalFromScaled (3838938078986631/50000000000000000:ℚ) (235248750431,236528681291), powerIntervalFromScaled (27585979733511393/250000000000000000:ℚ) (399593703629,401459895769)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20609956928098,20678757677746)⟩,⟨powerIntervalFromScaled (53511363180858061/125000000000000000:ℚ) (2895589039016,2900786855615), powerIntervalFromScaled (58286824372163953/125000000000000000:ℚ) (3280721108331,3286016430628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14817119983456,14843992545950), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14938930613265,14966588766695)⟩,⟨powerIntervalFromScaled (13115287015973547/125000000000000000:ℚ) (371240017425,373013516184), powerIntervalFromScaled (16730545235941939/125000000000000000:ℚ) (529799616774,532056700734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26223478529/20557977600:ℚ) (16958619971031,16999948558588), powerIntervalFromScaled (263350179353/205579776000:ℚ) (17115536184873,17157975418441)⟩,⟨powerIntervalFromScaled (10038204608745561/125000000000000000:ℚ) (251200615480,252543359226), powerIntervalFromScaled (14277046130851453/125000000000000000:ℚ) (420244252838,422176104086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20609956928098,20678757677746), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539)⟩,⟨powerIntervalFromScaled (43318883521489933/100000000000000000:ℚ) (2946099553862,2951314184318), powerIntervalFromScaled (471766154746250171/1000000000000000000:ℚ) (3337109508526,3342413419766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14938930613265,14966588766695), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063)⟩,⟨powerIntervalFromScaled (104703134101349829/1000000000000000000:ℚ) (370107766503,371877499983), powerIntervalFromScaled (13391379626840067/100000000000000000:ℚ) (530201164859,532459375760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263350179353/205579776000:ℚ) (17115536184873,17157975418441), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17273231915431,17316794038858)⟩,⟨powerIntervalFromScaled (8374676089239933/100000000000000000:ℚ) (267079107723,268482912910), powerIntervalFromScaled (118003171578150171/1000000000000000000:ℚ) (440752632648,442748232380)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20959298828880,21030894682021)⟩,⟨powerIntervalFromScaled (438201894550643969/1000000000000000000:ℚ) (2996037035300,3001267056429), powerIntervalFromScaled (119288252348353077/250000000000000000:ℚ) (3392920181273,3398231235467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063), powerIntervalFromScaled (48865293/40309760:ℚ) (15184165881782,15213419561588)⟩,⟨powerIntervalFromScaled (26148625662471923/250000000000000000:ℚ) (369546951306,371314817945), powerIntervalFromScaled (134093406787556031/1000000000000000000:ℚ) (531240321013,533501446251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17273231915431,17316794038858), powerIntervalFromScaled (265580967479/205579776000:ℚ) (17431707722989,17476405022410)⟩,⟨powerIntervalFromScaled (87101871612143969/1000000000000000000:ℚ) (282853066378,284316172321), powerIntervalFromScaled (30426010858078077/250000000000000000:ℚ) (461090927870,463148378795)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20959298828880,21030894682021), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208)⟩,⟨powerIntervalFromScaled (88625964074778869/200000000000000000:ℚ) (3045383750030,3050627796112), powerIntervalFromScaled (96490974957759123/200000000000000000:ℚ) (3448134596259,3453451409573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15184165881782,15213419561588), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15307591207057,15337654873670)⟩,⟨powerIntervalFromScaled (20919341013000877/200000000000000000:ℚ) (369558318717,371326223208), powerIntervalFromScaled (26876694867181131/200000000000000000:ℚ) (532919892932,535185722332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265580967479/205579776000:ℚ) (17431707722989,17476405022410), powerIntervalFromScaled (133348180771/102789888000:ℚ) (17590964165874,17636808969592)⟩,⟨powerIntervalFromScaled (18074141956958869/200000000000000000:ℚ) (298493215489,300013856843), powerIntervalFromScaled (25063740905439123/200000000000000000:ℚ) (481232577528,483349997789)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21311808678384,21386252399349)⟩,⟨powerIntervalFromScaled (223986176181939281/500000000000000000:ℚ) (3094122356949,3099379118949), powerIntervalFromScaled (30479466861282701/62500000000000000:ℚ) (3502734605919,3508055855901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15307591207057,15337654873670), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15431555448946,15462437285581)⟩,⟨powerIntervalFromScaled (6544377599767299/62500000000000000:ℚ) (370143435855,371913288030), powerIntervalFromScaled (67392138492210719/500000000000000000:ℚ) (535243401996,537515726446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (133348180771/102789888000:ℚ) (17590964165874,17636808969592), powerIntervalFromScaled (53562351121/41115955200:ℚ) (17751001800469,17798006478828)⟩,⟨powerIntervalFromScaled (46776509448639281/500000000000000000:ℚ) (313971983778,315548394312), powerIntervalFromScaled (8052929858026451/62500000000000000:ℚ) (501152273623,503327798516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21311808678384,21386252399349), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937)⟩,⟨powerIntervalFromScaled (226364616450444659/500000000000000000:ℚ) (3142235898189,3147504122972), powerIntervalFromScaled (19712100645284661/40000000000000000:ℚ) (3556702436985,3562026861787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15431555448946,15462437285581), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476)⟩,⟨powerIntervalFromScaled (4197392380559339/40000000000000000:ℚ) (371304697916,373078411617), powerIntervalFromScaled (67648045021455341/500000000000000000:ℚ) (538215085409,540495695469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53562351121/41115955200:ℚ) (17751001800469,17798006478828), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17911821181228,17959998146500)⟩,⟨powerIntervalFromScaled (48324272554694659/500000000000000000:ℚ) (329263351830,330893767557), powerIntervalFromScaled (5291531551536661/40000000000000000:ℚ) (520825872601,523057655968)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21667490618726,21744835288721)⟩,⟨powerIntervalFromScaled (11435005175255889/25000000000000000:ℚ) (3189707790699,3194986280221), powerIntervalFromScaled (3982781907685259/8000000000000000:ℚ) (3610020682508,3615347080087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15681102044047,15713644872393)⟩,⟨powerIntervalFromScaled (842170425377141/8000000000000000:ℚ) (373045333515,374824825453), powerIntervalFromScaled (3397979652909111/25000000000000000:ℚ) (541839896629,544130581122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17911821181228,17959998146500), powerIntervalFromScaled (270042543731/205579776000:ℚ) (18073422860693,18122784566952)⟩,⟨powerIntervalFromScaled (2491425929958389/25000000000000000:ℚ) (344342721533,346025383280), powerIntervalFromScaled (1085141330270059/8000000000000000:ℚ) (540230317531,542516532881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21667490618726,21744835288721), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715)⟩,⟨powerIntervalFromScaled (230992511153791761/500000000000000000:ℚ) (3236521818310,3241809428799), powerIntervalFromScaled (125701716044592881/250000000000000000:ℚ) (3662672294356,3667999521658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15681102044047,15713644872393), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15806685075388,15840070776269)⟩,⟨powerIntervalFromScaled (26429953516557119/250000000000000000:ℚ) (375369407471,377156596063), powerIntervalFromScaled (68326917580158239/500000000000000000:ℚ) (546123504140,548426048714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (270042543731/205579776000:ℚ) (18073422860693,18122784566952), powerIntervalFromScaled (135578968897/102789888000:ℚ) (18235807389507,18286366332512)⟩,⟨powerIntervalFromScaled (51289123252141761/500000000000000000:ℚ) (359186803754,360919959286), powerIntervalFromScaled (34727435389517881/250000000000000000:ℚ) (559343569446,561682410832)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22026348765784,22106647781216)⟩,⟨powerIntervalFromScaled (9329668578925829/20000000000000000:ℚ) (3282662124265,3287957765387), powerIntervalFromScaled (507679623435112161/1000000000000000000:ℚ) (3714640576115,3719967548252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15806685075388,15840070776269), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15932808379617,15967045237943)⟩,⟨powerIntervalFromScaled (106280630892187839/1000000000000000000:ℚ) (378281821093,380078625270), powerIntervalFromScaled (2750006090676171/20000000000000000:ℚ) (551072288592,553388474258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135578968897/102789888000:ℚ) (18235807389507,18286366332512), powerIntervalFromScaled (272273331857/205579776000:ℚ) (18398975316429,18450744033504)⟩,⟨powerIntervalFromScaled (2108238537561829/20000000000000000:ℚ) (373773521150,375555426888), powerIntervalFromScaled (142089248663912161/1000000000000000000:ℚ) (578144546485,580534229173)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22026348765784,22106647781216), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811)⟩,⟨powerIntervalFromScaled (29430948722859953/62500000000000000:ℚ) (3328113204175,3333415838181), powerIntervalFromScaled (20498629962511527/40000000000000000:ℚ) (3765909176396,3771234865803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15932808379617,15967045237943), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164)⟩,⟨powerIntervalFromScaled (4278161584076473/40000000000000000:ℚ) (381788309981,383596647965), powerIntervalFromScaled (8653678690683797/62500000000000000:ℚ) (556693338367,559024940001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (272273331857/205579776000:ℚ) (18398975316429,18450744033504), powerIntervalFromScaled (100510561/75580800:ℚ) (18562927188345,18615918258266)⟩,⟨powerIntervalFromScaled (6759864664391203/62500000000000000:ℚ) (388081923596,389910846018), powerIntervalFromScaled (5807236972331527/40000000000000000:ℚ) (596613069794,599051830745)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22388387209556,22471694280391)⟩,⟨powerIntervalFromScaled (475220029242595197/1000000000000000000:ℚ) (3372859899386,3378168540258), powerIntervalFromScaled (517164976521958421/1000000000000000000:ℚ) (3816462082519,3821785518103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16186677151657,16222641280596)⟩,⟨powerIntervalFromScaled (107740323457541579/1000000000000000000:ℚ) (385895439424,387717227462), powerIntervalFromScaled (139529761031304803/1000000000000000000:ℚ) (562994443637,565343228455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18562927188345,18615918258266), powerIntervalFromScaled (274504119983/205579776000:ℚ) (18727663550289,18781889593161)⟩,⟨powerIntervalFromScaled (110815728481395197/1000000000000000000:ℚ) (402092114253,403966331000), powerIntervalFromScaled (148184507798958421/1000000000000000000:ℚ) (614729815254,617215913451)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22388387209556,22471694280391), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163)⟩,⟨powerIntervalFromScaled (95891547088279519/200000000000000000:ℚ) (3416887390715,3422201103288), powerIntervalFromScaled (260888521924564069/500000000000000000:ℚ) (3866283614533,3871603880811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16186677151657,16222641280596), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16314423289387,16351263581830)⟩,⟨powerIntervalFromScaled (54319881542085931/500000000000000000:ℚ) (390610597483,392447748541), powerIntervalFromScaled (28142654069700481/200000000000000000:ℚ) (569984088990,572351814985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (274504119983/205579776000:ℚ) (18727663550289,18781889593161), powerIntervalFromScaled (137809757023/102789888000:ℚ) (18893184945448,18948658622596)⟩,⟨powerIntervalFromScaled (22677073902939519/200000000000000000:ℚ) (415785184649,417702985388), powerIntervalFromScaled (75549870496214069/500000000000000000:ℚ) (632476270289,635007986917)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22753610014521,22839979162657)⟩,⟨powerIntervalFromScaled (15112751811527469/31250000000000000:ℚ) (3460181192553,3465499091631), powerIntervalFromScaled (131575422901478379/250000000000000000:ℚ) (3915358419580,3920674655799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16314423289387,16351263581830), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16442711039856,16480435881387)⟩,⟨powerIntervalFromScaled (27413159130271621/250000000000000000:ℚ) (395941985880,397796408288), powerIntervalFromScaled (4437801389910031/31250000000000000:ℚ) (577671444704,580059859041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (18893184945448,18948658622596), powerIntervalFromScaled (276734908109/205579776000:ℚ) (19059491915182,19116225929030)⟩,⟨powerIntervalFromScaled (1810414392640297/15625000000000000:ℚ) (429143157444,431102844521), powerIntervalFromScaled (38481592060803379/250000000000000000:ℚ) (649834695126,652410333629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22753610014521,22839979162657), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744)⟩,⟨powerIntervalFromScaled (487670758927992673/1000000000000000000:ℚ) (3502727147294,3508048396755), powerIntervalFromScaled (530738662830659491/1000000000000000000:ℚ) (3963671466567,3968982865819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16442711039856,16480435881387), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729)⟩,⟨powerIntervalFromScaled (110779219270840509/1000000000000000000:ℚ) (401898608826,403772204863), powerIntervalFromScaled (143419138538507327/1000000000000000000:ℚ) (586066356769,588477194149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (276734908109/205579776000:ℚ) (19059491915182,19116225929030), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19226584999038,19284592092997)⟩,⟨powerIntervalFromScaled (118258948994092673/1000000000000000000:ℚ) (442148935812,444148824719), powerIntervalFromScaled (156664136355959491/1000000000000000000:ℚ) (666788087959,669405973983)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23122021219983,23211506777643)⟩,⟨powerIntervalFromScaled (491645602673786591/1000000000000000000:ℚ) (3544511420084,3549835231972), powerIntervalFromScaled (535087702989972461/1000000000000000000:ℚ) (4011208041124,4016513849447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16700912707809,16740431904259)⟩,⟨powerIntervalFromScaled (112019784348427539/1000000000000000000:ℚ) (408490259942,410384924371), powerIntervalFromScaled (144942005345713409/1000000000000000000:ℚ) (595179335754,597614316732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19226584999038,19284592092997), powerIntervalFromScaled (55793139247/41115955200:ℚ) (19394464734756,19453757693113)⟩,⟨powerIntervalFromScaled (120562421006886591/1000000000000000000:ℚ) (454786258530,456824678204), powerIntervalFromScaled (159312794536972461/1000000000000000000:ℚ) (683320153552,685978634793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23122021219983,23211506777643), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933)⟩,⟨powerIntervalFromScaled (99106471154149831/200000000000000000:ℚ) (3585520493869,3590846127478), powerIntervalFromScaled (21573942397306803/40000000000000000:ℚ) (4057953740846,4063253256316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16700912707809,16740431904259), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16830827287217,16871256339336)⟩,⟨powerIntervalFromScaled (4534984093081197/40000000000000000:ℚ) (415727507432,417645125977), powerIntervalFromScaled (29315699089330169/200000000000000000:ℚ) (605021544622,607482373888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55793139247/41115955200:ℚ) (19394464734756,19453757693113), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19563131658292,19623723306091)⟩,⟨powerIntervalFromScaled (24555341449609831/200000000000000000:ℚ) (467039660014,469114953002), powerIntervalFromScaled (6474883773938803/40000000000000000:ℚ) (699415274910,702112720867)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23493624840419,23586281448563)⟩,⟨powerIntervalFromScaled (249665393475704003/500000000000000000:ℚ) (3625741164724,3631067925670), powerIntervalFromScaled (543520983844545943/1000000000000000000:ℚ) (4103894470794,4109187042610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16830827287217,16871256339336), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16961284803225,17002632196277)⟩,⟨powerIntervalFromScaled (114843941384054057/1000000000000000000:ℚ) (423621677705,425564125456), powerIntervalFromScaled (74164428582745997/500000000000000000:ℚ) (615604785604,618093150215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19563131658292,19623723306091), powerIntervalFromScaled (281196484361/205579776000:ℚ) (19732586303824,19794489506760)⟩,⟨powerIntervalFromScaled (62450789971004003/500000000000000000:ℚ) (478894434712,481004957205), powerIntervalFromScaled (164341789664245943/1000000000000000000:ℚ) (715058487660,717793289312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23493624840419,23586281448563), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866)⟩,⟨powerIntervalFromScaled (100608133415015993/200000000000000000:ℚ) (3665160537443,3670487776728), powerIntervalFromScaled (109520945440954961/200000000000000000:ℚ) (4149016439247,4154301466798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16961284803225,17002632196277), powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364)⟩,⟨powerIntervalFromScaled (23285613469085039/200000000000000000:ℚ) (432184837602,434153977367), powerIntervalFromScaled (30038667328864007/200000000000000000:ℚ) (626941486232,629459053816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281196484361/205579776000:ℚ) (19732586303824,19794489506760), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19902829203767,19966056868072)⟩,⟨powerIntervalFromScaled (25387362683115993/200000000000000000:ℚ) (490336605282,492480727037), powerIntervalFromScaled (33344327325074961/200000000000000000:ℚ) (730235456868,733006026274)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23868424865806,23964307472566)⟩,⟨powerIntervalFromScaled (506661769089650807/1000000000000000000:ℚ) (3703766021396,3709093134461), powerIntervalFromScaled (110319908948661847/200000000000000000:ℚ) (4193306153687,4198583085616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17223829958136,17267039587854)⟩,⟨powerIntervalFromScaled (23625448745578153/200000000000000000:ℚ) (441429775429,443427456013), powerIntervalFromScaled (152172177882349193/1000000000000000000:ℚ) (639044684661,641593101564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19902829203767,19966056868072), powerIntervalFromScaled (283427272487/205579776000:ℚ) (20073860888787,20138425961120)⟩,⟨powerIntervalFromScaled (128882184059550807/1000000000000000000:ℚ) (501352894139,503528998307), powerIntervalFromScaled (33802278719741847/200000000000000000:ℚ) (744932456033,747737225875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23868424865806,23964307472566), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790)⟩,⟨powerIntervalFromScaled (510193867992280573/1000000000000000000:ℚ) (3741545326606,3746871752376), powerIntervalFromScaled (555505193399001883/1000000000000000000:ℚ) (4236750417000,4242018750260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17223829958136,17267039587854), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17355918251176,17400071825979)⟩,⟨powerIntervalFromScaled (119941731782098117/1000000000000000000:ℚ) (451369980984,453398035413), powerIntervalFromScaled (154265622774719427/1000000000000000000:ℚ) (651928014365,654508903763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283427272487/205579776000:ℚ) (20073860888787,20138425961120), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20245681887813,20311597355148)⟩,⟨powerIntervalFromScaled (130737470290380573/1000000000000000000:ℚ) (511930697982,514137180842), powerIntervalFromScaled (171210821134801883/1000000000000000000:ℚ) (759136348043,761973771098)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24246425261951,24345589121081)⟩,⟨powerIntervalFromScaled (102727348158585191/200000000000000000:ℚ) (3778486460071,3783811679990), powerIntervalFromScaled (559321432280534173/1000000000000000000:ℚ) (4279336323912,4284595602809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17355918251176,17400071825979), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17488550789103,17533656892962)⟩,⟨powerIntervalFromScaled (121871790531365827/1000000000000000000:ℚ) (462019624750,464079868421), powerIntervalFromScaled (31294782230014809/200000000000000000:ℚ) (665605688325,668220648303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20245681887813,20311597355148), powerIntervalFromScaled (285658060613/205579776000:ℚ) (20418292728047,20485571617567)⟩,⟨powerIntervalFromScaled (26500490502725191/200000000000000000:ℚ) (522058064975,524293335590), powerIntervalFromScaled (173319681929134173/1000000000000000000:ℚ) (772834567912,775703116479)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24246425261951,24345589121081), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404)⟩,⟨powerIntervalFromScaled (516990166477788219/1000000000000000000:ℚ) (3814577722292,3819901259353), powerIntervalFromScaled (563048022625968387/1000000000000000000:ℚ) (4321051257599,4326301072826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17488550789103,17533656892962), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014)⟩,⟨powerIntervalFromScaled (123917676813031613/1000000000000000000:ℚ) (473393536446,475487765220), powerIntervalFromScaled (158797280807011781/1000000000000000000:ℚ) (680092482821,682743084399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (285658060613/205579776000:ℚ) (20418292728047,20485571617567), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20591693934980,20660349313969)⟩,⟨powerIntervalFromScaled (134176913087388219/1000000000000000000:ℚ) (531723674305,533986154112), powerIntervalFromScaled (175337740782468387/1000000000000000000:ℚ) (786015107119,788913272395)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24627629970812,24730130640161)⟩,⟨powerIntervalFromScaled (520253925974352663/1000000000000000000:ℚ) (3849807704014,3855129121775), powerIntervalFromScaled (566684727765680667/1000000000000000000:ℚ) (4361882886509,4367122874177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17755449897410,17802486909346)⟩,⟨powerIntervalFromScaled (126079645315819333/1000000000000000000:ℚ) (485507183092,487637171324), powerIntervalFromScaled (161235967549947337/1000000000000000000:ℚ) (695403720908,698091506038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20591693934980,20660349313969), powerIntervalFromScaled (287888848739/205579776000:ℚ) (20765886032404,20835931008134)⟩,⟨powerIntervalFromScaled (135760636288052663/1000000000000000000:ℚ) (540916817887,543204940217), powerIntervalFromScaled (177264764562980667/1000000000000000000:ℚ) (798666499412,801592790822)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24627629970812,24730130640161), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24819435167929,24923625171197)⟩,⟨powerIntervalFromScaled (20937112084657123/40000000000000000:ℚ) (3884165283153,3889484184751), powerIntervalFromScaled (570231313084394017/1000000000000000000:ℚ) (4401819161358,4407049002013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17755449897410,17802486909346), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17889717114340,17937732554174)⟩,⟨powerIntervalFromScaled (128357948617905983/1000000000000000000:ℚ) (498376646763,500544145270), powerIntervalFromScaled (6551608208950877/40000000000000000:ℚ) (711555255687,714281735212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (287888848739/205579776000:ℚ) (20765886032404,20835931008134), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20940869542420,21012317262049)⟩,⟨powerIntervalFromScaled (5490136331025123/40000000000000000:ℚ) (549627384000,551939593545), powerIntervalFromScaled (179100522169594017/1000000000000000000:ℚ) (810777807961,813730752442)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24819435167929,24923625171197), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771)⟩,⟨powerIntervalFromScaled (510244270721133433/1000000000000000000:ℚ) (3742085308553,3747411720485), powerIntervalFromScaled (296600180590814189/500000000000000000:ℚ) (4663220226428,4668370917237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17889717114340,17937732554174), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244)⟩,⟨powerIntervalFromScaled (58558697135535811/500000000000000000:ℚ) (435927908398,437908637950), powerIntervalFromScaled (182727534637766567/1000000000000000000:ℚ) (834875091089,837880289322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20940869542420,21012317262049), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21293212880269,21367505688179)⟩,⟨powerIntervalFromScaled (122387708170233433/1000000000000000000:ℚ) (464879586491,466948413550), powerIntervalFromScaled (99322244861214189/500000000000000000:ℚ) (943212357786,946440412005)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25594686268659,25705774011172)⟩,⟨powerIntervalFromScaled (257899382784309271/500000000000000000:ℚ) (3801742869901,3807067062280), powerIntervalFromScaled (9375069065934867/15625000000000000:ℚ) (4741562477115,4746685262494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18432244566935,18484260778288)⟩,⟨powerIntervalFromScaled (1908545360446383/15625000000000000:ℚ) (463544003493,465608825355), powerIntervalFromScaled (94378877340690729/500000000000000000:ℚ) (875427892764,878518765079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21293212880269,21367505688179), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21648728092033,21725919052825)⟩,⟨powerIntervalFromScaled (62287342515909271/500000000000000000:ℚ) (477064576485,479169689150), powerIntervalFromScaled (6313091387035359/31250000000000000:ℚ) (966710035378,969983968526)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25594686268659,25705774011172), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199)⟩,⟨powerIntervalFromScaled (65123662740939859/125000000000000000:ℚ) (3857759660779,3863080535498), powerIntervalFromScaled (303222267532433289/500000000000000000:ℚ) (4816092431698,4821186931109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18432244566935,18484260778288), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847)⟩,⟨powerIntervalFromScaled (63822785935166711/500000000000000000:ℚ) (494341234591,496497023693), powerIntervalFromScaled (24406858530610141/125000000000000000:ℚ) (919793403465,922974887908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21648728092033,21725919052825), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22007419294957,22087561788524)⟩,⟨powerIntervalFromScaled (15799185533114859/125000000000000000:ℚ) (487273651838,489408817771), powerIntervalFromScaled (102512449148683289/500000000000000000:ℚ) (987794927913,991109323496)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26382809051829,26501020973714)⟩,⟨powerIntervalFromScaled (525814236458339121/1000000000000000000:ℚ) (3910062050511,3915378764714), powerIntervalFromScaled (1196326001865029/1953125000000000:ℚ) (4886724907671,4891791060087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18983521062464,19039678501126)⟩,⟨powerIntervalFromScaled (1043869799249259/7812500000000000:ℚ) (528475800974,530729166524), powerIntervalFromScaled (202220649825560879/1000000000000000000:ℚ) (968120506719,971397167246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22007419294957,22087561788524), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22369290580392,22452438300269)⟩,⟨powerIntervalFromScaled (127842488162739121/1000000000000000000:ℚ) (495455674268,497614701859), powerIntervalFromScaled (6489395175324839/31250000000000000:ℚ) (1006400588048,1009750145932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26382809051829,26501020973714), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952)⟩,⟨powerIntervalFromScaled (106054390482510717/200000000000000000:ℚ) (3958580785025,3963892734283), powerIntervalFromScaled (19319555946363637/31250000000000000:ℚ) (4953378911346,4958416958749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18983521062464,19039678501126), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190)⟩,⟨powerIntervalFromScaled (4376815437267613/31250000000000000:ℚ) (566111344431,568468591173), powerIntervalFromScaled (41931369304789283/200000000000000000:ℚ) (1020564384506,1023940375326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22369290580392,22452438300269), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22734346014146,22820552965886)⟩,⟨powerIntervalFromScaled (25784021053770717/200000000000000000:ℚ) (501568401340,503745127639), powerIntervalFromScaled (6560138414907387/31250000000000000:ℚ) (1022467725812,1025847246900)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27183834136655,27309399051810)⟩,⟨powerIntervalFromScaled (267180429386443219/500000000000000000:ℚ) (4003250935894,4008557737141), powerIntervalFromScaled (623563431647164937/1000000000000000000:ℚ) (5015977584160,5020988054818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19543566823598,19604007480145)⟩,⟨powerIntervalFromScaled (146975725519335063/1000000000000000000:ℚ) (607418241983,609885330304), powerIntervalFromScaled (108782589456756781/500000000000000000:ℚ) (1077286063963,1080765093425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22734346014146,22820552965886), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23102589636840,23191910136404)⟩,⟨powerIntervalFromScaled (64812384761843219/500000000000000000:ℚ) (505578336665,507766614470), powerIntervalFromScaled (211814540106564937/1000000000000000000:ℚ) (1035944068019,1039348438297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27183834136655,27309399051810), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27589194514553,27718522467144)⟩,⟨powerIntervalFromScaled (538079389434829311/1000000000000000000:ℚ) (4044011858086,4049313332338), powerIntervalFromScaled (628530128937850761/1000000000000000000:ℚ) (5074448156552,5079431848078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19543566823598,19604007480145), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323)⟩,⟨powerIntervalFromScaled (154370075344249239/1000000000000000000:ℚ) (652572950759,655155455954), powerIntervalFromScaled (225947341870870689/1000000000000000000:ℚ) (1138451985215,1142037279372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23102589636840,23191910136404), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23474025464244,23566514136414)⟩,⟨powerIntervalFromScaled (129954939453329311/1000000000000000000:ℚ) (507460651213,509654335501), powerIntervalFromScaled (213329295864850761/1000000000000000000:ℚ) (1046784255487,1050208429517)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27589194514553,27718522467144), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (251769725727537231/500000000000000000:ℚ) (3670470622419,3675797879107), powerIntervalFromScaled (674695940592457823/1000000000000000000:ℚ) (5628025651624,5632709012804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (133244229939042177/1000000000000000000:ℚ) (526332978283,528580314747), powerIntervalFromScaled (136345778168512769/500000000000000000:ℚ) (1498347549216,1502468908373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23474025464244,23566514136414), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (46011273212087231/500000000000000000:ℚ) (306496950419,308046570643), powerIntervalFromScaled (252578093296657823/1000000000000000000:ℚ) (1339682810011,1343585346428)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T24Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T24Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T24Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T24Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T24Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T24Pack4Fast.wy smallRowParametersB7T24Pack4Fast.wz smallRowParametersB7T24Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T25Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7867106273129/8000000000000:ℚ),(4915218273129/8000000000000:ℚ),(-23713/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (379754819/3212184000:ℚ) (95168292323,97222155991)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39089708004033299/40000000000000000:ℚ) (9669305060444,9669775603675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (95168292323,97222155991), powerIntervalFromScaled (3002232961/12848736000:ℚ) (420255187140,426409864213)⟩,⟨powerIntervalFromScaled (417232131398670029/500000000000000000:ℚ) (7676974741654,7679912069416), powerIntervalFromScaled (492628489001014671/500000000000000000:ℚ) (9785363151477,9785670389742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (1776981197/6424368000:ℚ) (607069313351,614921610760)⟩,⟨powerIntervalFromScaled (407806544071320029/500000000000000000:ℚ) (7424949235498,7428148921612), powerIntervalFromScaled (486131258048914671/500000000000000000:ℚ) (9597405370983,9597976075749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787)⟩,⟨powerIntervalFromScaled (387894362819970029/500000000000000000:ℚ) (6901349158397,6905053869500), powerIntervalFromScaled (476555823451864671/500000000000000000:ℚ) (9322504759272,9323451192089)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (420255187140,426409864213), powerIntervalFromScaled (7487679607/25697472000:ℚ) (680010997021,688448356637)⟩,⟨powerIntervalFromScaled (28894339883547509/31250000000000000:ℚ) (8918203728938,8919681364121), powerIntervalFromScaled (996341589125279289/1000000000000000000:ℚ) (9946601934621,9946678998047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (607069313351,614921610760), powerIntervalFromScaled (1401204777/4282912000:ℚ) (875350851770,885185994983)⟩,⟨powerIntervalFromScaled (28279534763716259/31250000000000000:ℚ) (8642362667502,8644187592128), powerIntervalFromScaled (977660176504179289/1000000000000000000:ℚ) (9675339918119,9675802019127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356)⟩,⟨powerIntervalFromScaled (13314580118775317/15625000000000000:ℚ) (7915588928641,7918266828910), powerIntervalFromScaled (938113926932879289/1000000000000000000:ℚ) (9108988168299,9110218364898)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (680010997021,688448356637), powerIntervalFromScaled (968151347/3023232000:ℚ) (835465415032,845033174172)⟩,⟨powerIntervalFromScaled (952818764647278597/1000000000000000000:ℚ) (9318320190838,9319272253379), powerIntervalFromScaled (988696567526164339/1000000000000000000:ℚ) (9835307063601,9835543412406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (875350851770,885185994983), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1029561668065,1040354817180)⟩,⟨powerIntervalFromScaled (933286600346478597/1000000000000000000:ℚ) (9040596207662,9041915775855), powerIntervalFromScaled (969162582051264339/1000000000000000000:ℚ) (9552736710967,9553369250822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825)⟩,⟨powerIntervalFromScaled (873274915981978597/1000000000000000000:ℚ) (8204112823181,8206463172865), powerIntervalFromScaled (916635709596964339/1000000000000000000:ℚ) (8805944213324,8807564695403)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541)⟩ ![
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (835465415032,845033174172), powerIntervalFromScaled (34400359483/102789888000:ℚ) (919719600671,929842336743)⟩,⟨powerIntervalFromScaled (962807151781324383/1000000000000000000:ℚ) (9461363650109,9462121736493), powerIntervalFromScaled (196293642864610897/200000000000000000:ℚ) (9730442051074,9730826818015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1029561668065,1040354817180), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1111765895628,1123025022715)⟩,⟨powerIntervalFromScaled (943488883184124383/1000000000000000000:ℚ) (9185329791961,9186459352457), powerIntervalFromScaled (192411717803950897/200000000000000000:ℚ) (9450619690773,9451392455802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1746886606138,1760923806713)⟩,⟨powerIntervalFromScaled (879699004784324383/1000000000000000000:ℚ) (8292426149271,8294673284155), powerIntervalFromScaled (180465684071070897/200000000000000000:ℚ) (8605881158067,8607751069604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (34400359483/102789888000:ℚ) (919719600671,929842336743), powerIntervalFromScaled (747574441/2141456000:ℚ) (1008371890313,1019040108434)⟩,⟨powerIntervalFromScaled (962274346544958971/1000000000000000000:ℚ) (9453716016821,9454484553388), powerIntervalFromScaled (490401016690385033/500000000000000000:ℚ) (9720795320955,9721193659403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1111765895628,1123025022715), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070)⟩,⟨powerIntervalFromScaled (943267038781358971/1000000000000000000:ℚ) (9182174914903,9183308652481), powerIntervalFromScaled (480798701942535033/500000000000000000:ℚ) (9444002317736,9444784114790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1746886606138,1760923806713), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568)⟩,⟨powerIntervalFromScaled (875579383431558971/1000000000000000000:ℚ) (8235758515902,8238072037386), powerIntervalFromScaled (449042666417035033/500000000000000000:ℚ) (8546828287204,8548770545224)⟩⟩])))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1008371890313,1019040108434), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1199003876260,1210726869532)⟩,⟨powerIntervalFromScaled (237733676902673149/250000000000000000:ℚ) (9291415815219,9292404008747), powerIntervalFromScaled (985806275749211463/1000000000000000000:ℚ) (9793333743035,9793629692644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1379032306187,1391622194756)⟩,⟨powerIntervalFromScaled (233211293772073149/250000000000000000:ℚ) (9034350359631,9035678052448), powerIntervalFromScaled (966903618973711463/1000000000000000000:ℚ) (9520227500069,9520904852927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521)⟩,⟨powerIntervalFromScaled (214250303277948149/250000000000000000:ℚ) (7981735024933,7984339155280), powerIntervalFromScaled (899488739245011463/1000000000000000000:ℚ) (8566345898295,8568264310064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1199003876260,1210726869532), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1407616839499,1420334016365)⟩,⟨powerIntervalFromScaled (471990731306916077/500000000000000000:ℚ) (9192336047966,9193456326526), powerIntervalFromScaled (978458231971692897/1000000000000000000:ℚ) (9686879566533,9687325509470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1379032306187,1391622194756), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798)⟩,⟨powerIntervalFromScaled (463605721585266077/500000000000000000:ℚ) (8954756851718,8956187532138), powerIntervalFromScaled (960455388978992897/1000000000000000000:ℚ) (9427622267882,9428426393169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396)⟩,⟨powerIntervalFromScaled (421363460055366077/500000000000000000:ℚ) (7788273316901,7791090952093), powerIntervalFromScaled (884870022575792897/1000000000000000000:ℚ) (8363729554451,8365892362055)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1407616839499,1420334016365), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1879731761581,1894199489003)⟩,⟨powerIntervalFromScaled (908443537658358733/1000000000000000000:ℚ) (8691213141661,8692977478290), powerIntervalFromScaled (974809685168215971/1000000000000000000:ℚ) (9634158096927,9634677699334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238)⟩,⟨powerIntervalFromScaled (895549604334858733/1000000000000000000:ℚ) (8511598754738,8513583892363), powerIntervalFromScaled (958108855236315971/1000000000000000000:ℚ) (9393993833308,9394843669753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383)⟩,⟨powerIntervalFromScaled (792316194120358733/1000000000000000000:ℚ) (7117180735442,7120683990670), powerIntervalFromScaled (873863020561515971/1000000000000000000:ℚ) (8212185212613,8214526184656)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1879731761581,1894199489003), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (469858411921062769/500000000000000000:ℚ) (9131733410620,9132933720027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (463430217964112769/500000000000000000:ℚ) (8949805169850,8951242223660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (411903806470012769/500000000000000000:ℚ) (7534177498529,7537264972268)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (306420629/377904000:ℚ) (6331135286121,6344424428848)⟩,⟨powerIntervalFromScaled (308279723197/625000000000:ℚ) (3561395587642,3566720232266), powerIntervalFromScaled (219606621028726851/250000000000000000:ℚ) (8274908853156,8277176569643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870)⟩,⟨powerIntervalFromScaled (540851702213/1000000000000:ℚ) (4074485377203,4079782480250), powerIntervalFromScaled (219606621028726851/250000000000000000:ℚ) (8274908853156,8277176569643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661)⟩,⟨powerIntervalFromScaled (2826364249339/10000000000000:ℚ) (1578839084448,1583061970119), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6331135286121,6344424428848), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (44711102597864967/500000000000000000:ℚ) (293927675124,295431647090), powerIntervalFromScaled (372580611084629971/500000000000000000:ℚ) (6506978804897,6511026184670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (108008861811514967/500000000000000000:ℚ) (1066111102061,1069570181331), powerIntervalFromScaled (396438052504579971/500000000000000000:ℚ) (7124529233854,7128025461819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (266938269960929971/500000000000000000:ℚ) (3997951637733,4003259087559)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13726420832771,13746470812071)⟩,⟨powerIntervalFromScaled (75870170578701/40000000000000000:ℚ) (1055937685,1070020983), powerIntervalFromScaled (441629651601581357/1000000000000000000:ℚ) (3030334613208,3035574505671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291)⟩,⟨powerIntervalFromScaled (7220005897698701/40000000000000000:ℚ) (820050300956,823023473650), powerIntervalFromScaled (567929846178981357/1000000000000000000:ℚ) (4375890443657,4381126932266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16845540032465,16886072419192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12482536257905299/40000000000000000:ℚ) (1824630925798,1829128218949)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13726420832771,13746470812071), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22443600858471297/62500000000000000:ℚ) (2239965502490,2244820215356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291), powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089)⟩,⟨powerIntervalFromScaled (80115498159344619/1000000000000000000:ℚ) (250332239812,251671602945), powerIntervalFromScaled (33542361477190047/62500000000000000:ℚ) (4028632768839,4033936323120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16845540032465,16886072419192), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (508302524301455381/1000000000000000000:ℚ) (3721300484631,3726627347704)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300), powerIntervalFromScaled (34185525937/25697472000:ℚ) (18576998477813,18630094771168)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31819295602024007/200000000000000000:ℚ) (681965192299,684620368394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542)⟩,⟨powerIntervalFromScaled (139363381662941579/1000000000000000000:ℚ) (562014012959,564360130883), powerIntervalFromScaled (79292299064384007/200000000000000000:ℚ) (2588452453161,2593519713753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22222468973036,22304394081634)⟩,⟨powerIntervalFromScaled (37554769874935993/200000000000000000:ℚ) (868769858923,871846855458), powerIntervalFromScaled (500434956646258421/1000000000000000000:ℚ) (3637459473592,3642786441210)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (34185525937/25697472000:ℚ) (18576998477813,18630094771168), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20370527511610,20437428431513)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39782328127601847/200000000000000000:ℚ) (945065990476,948297694453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955)⟩,⟨powerIntervalFromScaled (21812077483558153/200000000000000000:ℚ) (392821838737,394666165982), powerIntervalFromScaled (384441158824666567/1000000000000000000:ℚ) (2474612718342,2479618497450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22222468973036,22304394081634), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144)⟩,⟨powerIntervalFromScaled (250547651231833433/1000000000000000000:ℚ) (1323979540348,1327858988417), powerIntervalFromScaled (116888317560221847/200000000000000000:ℚ) (4562979701791,4568163317117)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20370527511610,20437428431513), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22253484018459,22335667020690)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2054638446653371/7812500000000000:ℚ) (1421147330478,1425165429982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790)⟩,⟨powerIntervalFromScaled (323398169993627/3906250000000000:ℚ) (262633217329,264020067493), powerIntervalFromScaled (75324677019229283/200000000000000000:ℚ) (2401446138926,2406408421006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996)⟩,⟨powerIntervalFromScaled (62278621262910717/200000000000000000:ℚ) (1818908423940,1823399900605), powerIntervalFromScaled (10418036750034867/15625000000000000:ℚ) (5531515518702,5536257136825)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22253484018459,22335667020690), powerIntervalFromScaled (25262373433/17131648000:ℚ) (23228692657303,23319085666521)⟩,⟨powerIntervalFromScaled (45044377615229311/1000000000000000000:ℚ) (107943989827,108653702809), powerIntervalFromScaled (224532093118264937/1000000000000000000:ℚ) (1128050105123,1131617671313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334)⟩,⟨powerIntervalFromScaled (140991351800435063/1000000000000000000:ℚ) (571630343085,574002512096), powerIntervalFromScaled (298015272570670689/1000000000000000000:ℚ) (1705894328957,1710265483602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27321482760710,27448322362562)⟩,⟨powerIntervalFromScaled (445317298554429311/1000000000000000000:ℚ) (3067369818058,3072619739017), powerIntervalFromScaled (637455762722364937/1000000000000000000:ℚ) (5180060928243,5184993787651)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/17131648000:ℚ) (23228692657303,23319085666521), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (33744632865037231/500000000000000000:ℚ) (194854986777,195968560192), powerIntervalFromScaled (252578093296657823/1000000000000000000:ℚ) (1339682810011,1343585346428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (133244229939042177/1000000000000000000:ℚ) (526332978283,528580314747), powerIntervalFromScaled (147542401180662769/500000000000000000:ℚ) (1681445189299,1685788910690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27321482760710,27448322362562), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (238384138035387231/500000000000000000:ℚ) (3388924465368,3394235052586), powerIntervalFromScaled (674695940592457823/1000000000000000000:ℚ) (5628025651624,5632709012804)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T25Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T25Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (49037531/100380750:ℚ) (2097753177764,2112835114463)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (428014890571058421/1000000000000000000:ℚ) (2894837967536,2900035524550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (120138137/321218400:ℚ) (1171870017899,1183451973642)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2097753177764,2112835114463), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (9517176254166203/62500000000000000:ℚ) (639674464667,642224477631), powerIntervalFromScaled (26762433870081299/40000000000000000:ℚ) (5559490904576,5564215884531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1171870017899,1183451973642), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (17668621206291203/62500000000000000:ℚ) (1579341088939,1583564588824), powerIntervalFromScaled (30465966509541299/40000000000000000:ℚ) (6718373918589,6722241785457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453)⟩,⟨powerIntervalFromScaled (13829686046378703/62500000000000000:ℚ) (1104225543862,1107751979738), powerIntervalFromScaled (29648335735753299/40000000000000000:ℚ) (6456616567254,6460705261017)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4173475215512,4190237839222)⟩,⟨powerIntervalFromScaled (229040732648220029/500000000000000000:ℚ) (3196650274025,3201930178631), powerIntervalFromScaled (279302754716199/488281250000000:ℚ) (4421914281029,4427138817379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (713423611/1284873600:ℚ) (2773204000763,2789567967035)⟩,⟨powerIntervalFromScaled (299074226257570029/500000000000000000:ℚ) (4720151960206,4725282559238), powerIntervalFromScaled (10973732130140243/15625000000000000:ℚ) (5967780229268,5972239724886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651)⟩,⟨powerIntervalFromScaled (261565795676770029/500000000000000000:ℚ) (3880954694695,3886273850105), powerIntervalFromScaled (20030716081983611/31250000000000000:ℚ) (5221984791852,5226896605935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4173475215512,4190237839222), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4681654645578,4697981509805)⟩,⟨powerIntervalFromScaled (470343988717436277/1000000000000000000:ℚ) (3322423912487,3327725720607), powerIntervalFromScaled (288713142841564671/500000000000000000:ℚ) (4483189805554,4488397354533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2773204000763,2789567967035), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148)⟩,⟨powerIntervalFromScaled (620152648583136277/1000000000000000000:ℚ) (4975948068438,4980976304549), powerIntervalFromScaled (358726703579014671/500000000000000000:ℚ) (6156575182725,6160898083859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656)⟩,⟨powerIntervalFromScaled (530150924832336277/1000000000000000000:ℚ) (3957261003959,3962573094263), powerIntervalFromScaled (321245086148714671/500000000000000000:ℚ) (5239932596158,5244835251599)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4681654645578,4697981509805), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4947630616401,4963626742080)⟩,⟨powerIntervalFromScaled (7767203714519067/15625000000000000:ℚ) (3602113730504,3607439907902), powerIntervalFromScaled (137393406230492929/250000000000000000:ℚ) (4170826659992,4176107785930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3399612488292,3416479524549)⟩,⟨powerIntervalFromScaled (20369242483822509/31250000000000000:ℚ) (5351408552819,5356252343439), powerIntervalFromScaled (174856364885317929/250000000000000000:ℚ) (5931898508941,5936382996739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994)⟩,⟨powerIntervalFromScaled (4326517103420471/7812500000000000:ℚ) (4217700773461,4222972956843), powerIntervalFromScaled (152357252296092929/250000000000000000:ℚ) (4850755166089,4855835940155)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4947630616401,4963626742080), powerIntervalFromScaled (190739977/256974720:ℚ) (5221579410554,5237166412571)⟩,⟨powerIntervalFromScaled (246421028296220643/500000000000000000:ℚ) (3557119329304,3562443773996), powerIntervalFromScaled (543604046199179289/1000000000000000000:ℚ) (4104810689022,4110103114761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3399612488292,3416479524549), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911)⟩,⟨powerIntervalFromScaled (326242804429220643/500000000000000000:ℚ) (5359444234835,5364283651598), powerIntervalFromScaled (698405859010079289/1000000000000000000:ℚ) (5919270469840,5923763678697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819)⟩,⟨powerIntervalFromScaled (273044813783820643/500000000000000000:ℚ) (4132257690185,4137545603042), powerIntervalFromScaled (600359369835779289/1000000000000000000:ℚ) (4745660670559,4750781944358)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5221579410554,5237166412571), powerIntervalFromScaled (6435622921/8565824000:ℚ) (5361554756446,5376907078921)⟩,⟨powerIntervalFromScaled (499631374172378597/1000000000000000000:ℚ) (3628930048736,3634256871345), powerIntervalFromScaled (525659014919481651/1000000000000000000:ℚ) (3908375989525,3913692853714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3738832505302,3755743604179)⟩,⟨powerIntervalFromScaled (661747721646578597/1000000000000000000:ℚ) (5470943749648,5475720689894), powerIntervalFromScaled (685435132377381651/1000000000000000000:ℚ) (5759367904139,5763968145203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4846782350659,4862911786678)⟩,⟨powerIntervalFromScaled (551030903396678597/1000000000000000000:ℚ) (4186992693524,4192270821005), powerIntervalFromScaled (578979820498881651/1000000000000000000:ℚ) (4500820933978,4506023369898)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (6435622921/8565824000:ℚ) (5361554756446,5376907078921), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5503536586942,5518633770431)⟩,⟨powerIntervalFromScaled (494977651404998763/1000000000000000000:ℚ) (3579658717437,3584984132410), powerIntervalFromScaled (520542191583664339/1000000000000000000:ℚ) (3852924235148,3858245442909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3738832505302,3755743604179), powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811)⟩,⟨powerIntervalFromScaled (659572299366998763/1000000000000000000:ℚ) (5444690467027,5449482416088), powerIntervalFromScaled (682814416698064339/1000000000000000000:ℚ) (5727227978946,5731848963923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4846782350659,4862911786678), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261)⟩,⟨powerIntervalFromScaled (544445206921998763/1000000000000000000:ℚ) (4114092735483,4119383664679), powerIntervalFromScaled (572019432162364339/1000000000000000000:ℚ) (4421997741340,4427222255385)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541)⟩ ![
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5503536586942,5518633770431), powerIntervalFromScaled (19772610889/25697472000:ℚ) (5647529236984,5662350539225)⟩,⟨powerIntervalFromScaled (489556331533124383/1000000000000000000:ℚ) (3522529137953,3527851691170), powerIntervalFromScaled (102932219426410897/200000000000000000:ℚ) (3789499616973,3794824376038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811), powerIntervalFromScaled (5610017971/8565824000:ℚ) (3974708928158,3991566593938)⟩,⟨powerIntervalFromScaled (656634726061824383/1000000000000000000:ℚ) (5409302732213,5414114622322), powerIntervalFromScaled (135887062845410897/200000000000000000:ℚ) (5685871196768,5690518490490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5172171451116,5187837209434)⟩,⟨powerIntervalFromScaled (537007664512224383/1000000000000000000:ℚ) (4032250716087,4037553788668), powerIntervalFromScaled (112842021652270897/200000000000000000:ℚ) (4334085567668,4339332306134)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (19772610889/25697472000:ℚ) (5647529236984,5662350539225), powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536)⟩,⟨powerIntervalFromScaled (483372217634758971/1000000000000000000:ℚ) (3457716435514,3463034117388), powerIntervalFromScaled (254010534874735033/500000000000000000:ℚ) (3718290773183,3723617687681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (3974708928158,3991566593938), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918)⟩,⟨powerIntervalFromScaled (652939746996558971/1000000000000000000:ℚ) (5364894353481,5369730793802), powerIntervalFromScaled (337651550316035033/500000000000000000:ℚ) (5635425804768,5640104599631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5172171451116,5187837209434), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287)⟩,⟨powerIntervalFromScaled (528722767259658971/1000000000000000000:ℚ) (3941697727102,3947011432569), powerIntervalFromScaled (277778424168135033/500000000000000000:ℚ) (4237325943637,4242594158646)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483)⟩ ![
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536), powerIntervalFromScaled (4047670603/5139494400:ℚ) (5941564125563,5955770318568)⟩,⟨powerIntervalFromScaled (119107590676773149/250000000000000000:ℚ) (3385416231828,3390726403421), powerIntervalFromScaled (500627737605628573/1000000000000000000:ℚ) (3639506638058,3644833636172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4218415315065,4235150358685)⟩,⟨powerIntervalFromScaled (162123089673848149/250000000000000000:ℚ) (5311596505135,5316461707703), powerIntervalFromScaled (670423343023928573/1000000000000000000:ℚ) (5576037472186,5580752515301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5509034372565,5524121336512)⟩,⟨powerIntervalFromScaled (129898815228173149/250000000000000000:ℚ) (3842689653119,3848011536818), powerIntervalFromScaled (546064947075228573/1000000000000000000:ℚ) (4131984872641,4137272831656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (4047670603/5139494400:ℚ) (5941564125563,5955770318568), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6091614826749,6105481237316)⟩,⟨powerIntervalFromScaled (468736096800059573/1000000000000000000:ℚ) (3305845100951,3311144421908), powerIntervalFromScaled (492487052224211463/1000000000000000000:ℚ) (3553376915534,3558701179150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4218415315065,4235150358685), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056)⟩,⟨powerIntervalFromScaled (643297836026059573/1000000000000000000:ℚ) (5249557913713,5254455620773), powerIntervalFromScaled (664801933274011463/1000000000000000000:ℚ) (5507869529171,5512625051058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5509034372565,5524121336512), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5681787302238,5696540476672)⟩,⟨powerIntervalFromScaled (509630172864459573/1000000000000000000:ℚ) (3735507939981,3740834512789), powerIntervalFromScaled (535740027524011463/1000000000000000000:ℚ) (4018353586914,4023658484117)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6091614826749,6105481237316), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6397803601625,6410924621703)⟩,⟨powerIntervalFromScaled (222461201040016077/500000000000000000:ℚ) (3063397073897,3068645950235), powerIntervalFromScaled (489197136922792897/1000000000000000000:ℚ) (3518754217319,3524076534452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748)⟩,⟨powerIntervalFromScaled (312249621537766077/500000000000000000:ℚ) (5026978096986,5031983604427), powerIntervalFromScaled (664036936404492897/1000000000000000000:ℚ) (5498613272942,5503374197529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5681787302238,5696540476672), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433)⟩,⟨powerIntervalFromScaled (240509066603516077/500000000000000000:ℚ) (3433144395878,3438459773045), powerIntervalFromScaled (530179889373892897/1000000000000000000:ℚ) (3957576843738,3962888900345)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6397803601625,6410924621703), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7034645048891,7046004444371)⟩,⟨powerIntervalFromScaled (393263042121558733/1000000000000000000:ℚ) (2558003702272,2563055242026), powerIntervalFromScaled (475791008955615971/1000000000000000000:ℚ) (3378781566108,3384090937294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748), powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758)⟩,⟨powerIntervalFromScaled (582931111182858733/1000000000000000000:ℚ) (4545762517046,4550951468807), powerIntervalFromScaled (655697347021515971/1000000000000000000:ℚ) (5398025843472,5402844017884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455)⟩,⟨powerIntervalFromScaled (418727196413158733/1000000000000000000:ℚ) (2803534479820,2808698356923), powerIntervalFromScaled (511974078559915971/1000000000000000000:ℚ) (3760632230451,3765958098747)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7034645048891,7046004444371), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (212112747555562769/500000000000000000:ℚ) (2857474551516,2862658837466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (307165099454762769/500000000000000000:ℚ) (4907849123217,4912906509992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (224881800559562769/500000000000000000:ℚ) (3112212473284,3117473671289)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (429021187/401523000:ℚ) (11545885287890,11553535987768)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060)⟩,⟨powerIntervalFromScaled (112439003997/500000000000:ℚ) (1130589749034,1134161656329), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11545885287890,11553535987768), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13313555839744,13331126449418)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (75253319194835033/500000000000000000:ℚ) (628852867381,631375329174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078)⟩,⟨powerIntervalFromScaled (61995747622164967/500000000000000000:ℚ) (473805551421,475901003789), powerIntervalFromScaled (5617649399449683/15625000000000000:ℚ) (2243902634356,2248760165639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609), powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131156898517485033/500000000000000000:ℚ) (1415783255929,1419793958601)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13313555839744,13331126449418), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14248470547972,14271737807061)⟩,⟨powerIntervalFromScaled (16117723672336277/1000000000000000000:ℚ) (24053394891,24264198837), powerIntervalFromScaled (83283793970214671/500000000000000000:ℚ) (729250003703,732018264672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066)⟩,⟨powerIntervalFromScaled (59397506729535329/500000000000000000:ℚ) (445079856837,447088728178), powerIntervalFromScaled (256899917121663723/1000000000000000000:ℚ) (1373301172846,1377252245102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574)⟩,⟨powerIntervalFromScaled (127244514038636277/1000000000000000000:ℚ) (492073914100,494223103250), powerIntervalFromScaled (151149643245864671/500000000000000000:ℚ) (1741835848588,1746246411961)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14248470547972,14271737807061), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (23286152007920029/500000000000000000:ℚ) (113334386458,114071496318), powerIntervalFromScaled (3297214367340243/15625000000000000:ℚ) (1030284542483,1033678508240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (1332326302697257/15625000000000000:ℚ) (274199929507,275630667692), powerIntervalFromScaled (118578978637079971/500000000000000000:ℚ) (1221902747928,1225625384526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (90716291335170029/500000000000000000:ℚ) (826246099405,829232703566), powerIntervalFromScaled (5816025210196493/15625000000000000:ℚ) (2360593017028,2365529614072)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15715205242740,15747976500759)⟩,⟨powerIntervalFromScaled (13532623199907621/125000000000000000:ℚ) (388622719856,390453404106), powerIntervalFromScaled (7930152584173299/40000000000000000:ℚ) (940503717572,943726429043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12716109006751,12730197377612)⟩,⟨powerIntervalFromScaled (4140963908414701/40000000000000000:ℚ) (364035306616,365784760051), powerIntervalFromScaled (23280131573104879/125000000000000000:ℚ) (858429516533,861484816216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482)⟩,⟨powerIntervalFromScaled (33547212501257621/125000000000000000:ℚ) (1463847825955,1467923770332), powerIntervalFromScaled (14911124055065299/40000000000000000:ℚ) (2365713201946,2370653073887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15715205242740,15747976500759), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16221368549410,16257570152676)⟩,⟨powerIntervalFromScaled (30067484738180219/250000000000000000:ℚ) (453175423040,455208959975), powerIntervalFromScaled (53512979685335657/250000000000000000:ℚ) (1051968154638,1055401741421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12716109006751,12730197377612), powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245)⟩,⟨powerIntervalFromScaled (23307144600439343/250000000000000000:ℚ) (312382631072,313953367255), powerIntervalFromScaled (44909921161544781/250000000000000000:ℚ) (814345810585,817306556875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788)⟩,⟨powerIntervalFromScaled (73397406055680219/250000000000000000:ℚ) (1669013774967,1673343350599), powerIntervalFromScaled (100572042238135657/250000000000000000:ℚ) (2644212577149,2649307286929)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16221368549410,16257570152676), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16736193757329,16775959581977)⟩,⟨powerIntervalFromScaled (130607569250492849/1000000000000000000:ℚ) (511187809209,513392168979), powerIntervalFromScaled (14262604943158373/62500000000000000:ℚ) (1155083100368,1158696453302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13628521126106,13647977917516)⟩,⟨powerIntervalFromScaled (5287280459722877/62500000000000000:ℚ) (271047027395,272465873953), powerIntervalFromScaled (174723855940207151/1000000000000000000:ℚ) (781998205365,784887378861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585)⟩,⟨powerIntervalFromScaled (317515290110292849/1000000000000000000:ℚ) (1871384797825,1875928646058), powerIntervalFromScaled (26908935159458373/62500000000000000:ℚ) (2919849734261,2925055784545)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16736193757329,16775959581977), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16996861217979,17038459856785)⟩,⟨powerIntervalFromScaled (4024815472733621/25000000000000000:ℚ) (693871037562,696555122756), powerIntervalFromScaled (107104223947897303/500000000000000000:ℚ) (1053092116037,1056527738780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13628521126106,13647977917516), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13861957309240,13882833861324)⟩,⟨powerIntervalFromScaled (50677075825152697/500000000000000000:ℚ) (352942538550,354654564236), powerIntervalFromScaled (3744366105323879/25000000000000000:ℚ) (624390008429,626901029618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771)⟩,⟨powerIntervalFromScaled (9046870820233621/25000000000000000:ℚ) (2265317409436,2270190095876), powerIntervalFromScaled (211875055547197303/500000000000000000:ℚ) (2852798088135,2857980663449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16996861217979,17038459856785), powerIntervalFromScaled (826156537/642436800:ℚ) (17259702094861,17303167614792)⟩,⟨powerIntervalFromScaled (165319350530418643/1000000000000000000:ℚ) (721280503120,724030024228), powerIntervalFromScaled (109795982317980901/500000000000000000:ℚ) (1091977988051,1095482990970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13861957309240,13882833861324), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564)⟩,⟨powerIntervalFromScaled (49369384943419099/500000000000000000:ℚ) (339717558769,341384299493), powerIntervalFromScaled (148171040343481357/1000000000000000000:ℚ) (614648202608,617134089313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683)⟩,⟨powerIntervalFromScaled (373334161544418643/1000000000000000000:ℚ) (2370870024864,2375813178918), powerIntervalFromScaled (218216413212530901/500000000000000000:ℚ) (2978384278171,2983608997459)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17259702094861,17303167614792), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17524719002447,17570085667752)⟩,⟨powerIntervalFromScaled (169218108733621219/1000000000000000000:ℚ) (746263814684,749071661744), powerIntervalFromScaled (224548706306955381/1000000000000000000:ℚ) (1128172034932,1131739809731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14335249433660,14359060178316)⟩,⟨powerIntervalFromScaled (96553842636644619/1000000000000000000:ℚ) (328792145800,330420912998), powerIntervalFromScaled (146998853766778781/1000000000000000000:ℚ) (607557878889,610025331453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075)⟩,⟨powerIntervalFromScaled (384462643338021219/1000000000000000000:ℚ) (2474814744686,2479820639518), powerIntervalFromScaled (448787766339255381/1000000000000000000:ℚ) (3102353231841,3107612031119)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17524719002447,17570085667752), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17791914539959,17839216811215)⟩,⟨powerIntervalFromScaled (172686440175508547/1000000000000000000:ℚ) (768713196786,771572417971), powerIntervalFromScaled (57268998322124857/250000000000000000:ℚ) (1161553698281,1165177873857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14335249433660,14359060178316), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461)⟩,⟨powerIntervalFromScaled (23700506846725143/250000000000000000:ℚ) (320114251836,321712482365), powerIntervalFromScaled (146260516703191453/1000000000000000000:ℚ) (603105167501,605560982176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520)⟩,⟨powerIntervalFromScaled (395257992730408547/1000000000000000000:ℚ) (2576981970413,2582043369949), powerIntervalFromScaled (115203107654749857/250000000000000000:ℚ) (3224528404881,3229813772592)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858)⟩ ![
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17791914539959,17839216811215), powerIntervalFromScaled (896758377/685265920:ℚ) (17926330103074,17974613161118)⟩,⟨powerIntervalFromScaled (93822734827981099/500000000000000000:ℚ) (867902303648,870977486705), powerIntervalFromScaled (54894034516074547/250000000000000000:ℚ) (1091863020149,1095367820937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14695846897116,14721941949148)⟩,⟨powerIntervalFromScaled (26422745783175453/250000000000000000:ℚ) (375219875718,377006569735), powerIntervalFromScaled (67017441756718901/500000000000000000:ℚ) (530901657764,533161833538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20263778807309,20329836899232)⟩,⟨powerIntervalFromScaled (208820750545731099/500000000000000000:ℚ) (2792921860943,2798081546673), powerIntervalFromScaled (113774627968924547/250000000000000000:ℚ) (3166287214935,3171560769036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (896758377/685265920:ℚ) (17926330103074,17974613161118), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18061291291570,18110563824741)⟩,⟨powerIntervalFromScaled (9458175036106631/50000000000000000:ℚ) (878178219952,881274802667), powerIntervalFromScaled (55351361387336393/250000000000000000:ℚ) (1105176785163,1108704877421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14695846897116,14721941949148), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14817119983456,14843992545950)⟩,⟨powerIntervalFromScaled (26312920582438607/250000000000000000:ℚ) (372943767097,374722922198), powerIntervalFromScaled (6694240993683369/50000000000000000:ℚ) (530033578919,532291319545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20263778807309,20329836899232), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841)⟩,⟨powerIntervalFromScaled (21145418557281631/50000000000000000:ℚ) (2844523625764,2849703147106), powerIntervalFromScaled (115184654314836393/250000000000000000:ℚ) (3223773902712,3229059127174)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448)⟩ ![
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18061291291570,18110563824741), powerIntervalFromScaled (3983683553/3023232000:ℚ) (18196798426146,18247069147065)⟩,⟨powerIntervalFromScaled (23821596115483061/125000000000000000:ℚ) (887751976357,890868339539), powerIntervalFromScaled (27890717738651453/125000000000000000:ℚ) (1117743506789,1121293370274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14817119983456,14843992545950), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14938930613265,14966588766695)⟩,⟨powerIntervalFromScaled (13115287015973547/125000000000000000:ℚ) (371240017425,373013516184), powerIntervalFromScaled (16730545235941939/125000000000000000:ℚ) (529799616774,532056700734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20609956928098,20678757677746)⟩,⟨powerIntervalFromScaled (53511363180858061/125000000000000000:ℚ) (2895589039016,2900786855615), powerIntervalFromScaled (58286824372163953/125000000000000000:ℚ) (3280721108331,3286016430628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983683553/3023232000:ℚ) (18196798426146,18247069147065), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18332851826586,18384129472092)⟩,⟨powerIntervalFromScaled (19187298501969933/100000000000000000:ℚ) (896613884230,899748423654), powerIntervalFromScaled (224736714901550171/1000000000000000000:ℚ) (1129552183274,1133122318020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14938930613265,14966588766695), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063)⟩,⟨powerIntervalFromScaled (104703134101349829/1000000000000000000:ℚ) (370107766503,371877499983), powerIntervalFromScaled (13391379626840067/100000000000000000:ℚ) (530201164859,532459375760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20609956928098,20678757677746), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539)⟩,⟨powerIntervalFromScaled (43318883521489933/100000000000000000:ℚ) (2946099553862,2951314184318), powerIntervalFromScaled (471766154746250171/1000000000000000000:ℚ) (3337109508526,3342413419766)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18332851826586,18384129472092), powerIntervalFromScaled (68188362527/51394944000:ℚ) (18469451811764,18521745142858)⟩,⟨powerIntervalFromScaled (193063862727643969/1000000000000000000:ℚ) (904754893860,907906018967), powerIntervalFromScaled (56559513869278077/250000000000000000:ℚ) (1140592415425,1144181340393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063), powerIntervalFromScaled (48865293/40309760:ℚ) (15184165881782,15213419561588)⟩,⟨powerIntervalFromScaled (26148625662471923/250000000000000000:ℚ) (369546951306,371314817945), powerIntervalFromScaled (134093406787556031/1000000000000000000:ℚ) (531240321013,533501446251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20959298828880,21030894682021)⟩,⟨powerIntervalFromScaled (438201894550643969/1000000000000000000:ℚ) (2996037035300,3001267056429), powerIntervalFromScaled (119288252348353077/250000000000000000:ℚ) (3392920181273,3398231235467)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (68188362527/51394944000:ℚ) (18469451811764,18521745142858), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18606598699644,18659916501436)⟩,⟨powerIntervalFromScaled (38829023732458869/200000000000000000:ℚ) (912166588016,915332720576), powerIntervalFromScaled (45525891542319123/200000000000000000:ℚ) (1150854400192,1154460651885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15184165881782,15213419561588), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15307591207057,15337654873670)⟩,⟨powerIntervalFromScaled (20919341013000877/200000000000000000:ℚ) (369558318717,371326223208), powerIntervalFromScaled (26876694867181131/200000000000000000:ℚ) (532919892932,535185722332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20959298828880,21030894682021), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208)⟩,⟨powerIntervalFromScaled (88625964074778869/200000000000000000:ℚ) (3045383750030,3050627796112), powerIntervalFromScaled (96490974957759123/200000000000000000:ℚ) (3448134596259,3453451409573)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102)⟩ ![
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18606598699644,18659916501436), powerIntervalFromScaled (22884701551/17131648000:ℚ) (18744292807294,18798643888942)⟩,⟨powerIntervalFromScaled (97558236137139281/500000000000000000:ℚ) (918841176553,922020749301), powerIntervalFromScaled (14306913671238951/62500000000000000:ℚ) (1160328925129,1163951056183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15307591207057,15337654873670), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15431555448946,15462437285581)⟩,⟨powerIntervalFromScaled (6544377599767299/62500000000000000:ℚ) (370143435855,371913288030), powerIntervalFromScaled (67392138492210719/500000000000000000:ℚ) (535243401996,537515726446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21311808678384,21386252399349)⟩,⟨powerIntervalFromScaled (223986176181939281/500000000000000000:ℚ) (3094122356949,3099379118949), powerIntervalFromScaled (30479466861282701/62500000000000000:ℚ) (3502734605919,3508055855901)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (22884701551/17131648000:ℚ) (18744292807294,18798643888942), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18882534450885,18937927645540)⟩,⟨powerIntervalFromScaled (97988822895944659/500000000000000000:ℚ) (924771492039,927962947284), powerIntervalFromScaled (9203249547696661/40000000000000000:ℚ) (1169007363709,1172643941455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15431555448946,15462437285581), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476)⟩,⟨powerIntervalFromScaled (4197392380559339/40000000000000000:ℚ) (371304697916,373078411617), powerIntervalFromScaled (67648045021455341/500000000000000000:ℚ) (538215085409,540495695469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21311808678384,21386252399349), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937)⟩,⟨powerIntervalFromScaled (226364616450444659/500000000000000000:ℚ) (3142235898189,3147504122972), powerIntervalFromScaled (19712100645284661/40000000000000000:ℚ) (3556702436985,3562026861787)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760)⟩ ![
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18882534450885,18937927645540), powerIntervalFromScaled (69119846779/51394944000:ℚ) (19021323945700,19077768110451)⟩,⟨powerIntervalFromScaled (4918209104100889/25000000000000000:ℚ) (929950986352,933152774560), powerIntervalFromScaled (1849128165069259/8000000000000000:ℚ) (1176881671435,1180531276442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15681102044047,15713644872393)⟩,⟨powerIntervalFromScaled (842170425377141/8000000000000000:ℚ) (373045333515,374824825453), powerIntervalFromScaled (3397979652909111/25000000000000000:ℚ) (541839896629,544130581122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21667490618726,21744835288721)⟩,⟨powerIntervalFromScaled (11435005175255889/25000000000000000:ℚ) (3189707790699,3194986280221), powerIntervalFromScaled (3982781907685259/8000000000000000:ℚ) (3610020682508,3615347080087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (69119846779/51394944000:ℚ) (19021323945700,19077768110451), powerIntervalFromScaled (11558786307/8565824000:ℚ) (19160661606141,19218165621957)⟩,⟨powerIntervalFromScaled (98684177502491761/500000000000000000:ℚ) (934373728209,937584306562), powerIntervalFromScaled (58022417625642881/250000000000000000:ℚ) (1183944382744,1187605607326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15681102044047,15713644872393), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15806685075388,15840070776269)⟩,⟨powerIntervalFromScaled (26429953516557119/250000000000000000:ℚ) (375369407471,377156596063), powerIntervalFromScaled (68326917580158239/500000000000000000:ℚ) (546123504140,548426048714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21667490618726,21744835288721), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715)⟩,⟨powerIntervalFromScaled (230992511153791761/500000000000000000:ℚ) (3236521818310,3241809428799), powerIntervalFromScaled (125701716044592881/250000000000000000:ℚ) (3662672294356,3667999521658)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (19160661606141,19218165621957), powerIntervalFromScaled (13917117781/10278988800:ℚ) (19300547745727,19359120517406)⟩,⟨powerIntervalFromScaled (3957946970829829/20000000000000000:ℚ) (938034401622,941252232553), powerIntervalFromScaled (232926897054112161/1000000000000000000:ℚ) (1190188608641,1193860055353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15806685075388,15840070776269), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15932808379617,15967045237943)⟩,⟨powerIntervalFromScaled (106280630892187839/1000000000000000000:ℚ) (378281821093,380078625270), powerIntervalFromScaled (2750006090676171/20000000000000000:ℚ) (551072288592,553388474258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22026348765784,22106647781216)⟩,⟨powerIntervalFromScaled (9329668578925829/20000000000000000:ℚ) (3282662124265,3287957765387), powerIntervalFromScaled (507679623435112161/1000000000000000000:ℚ) (3714640576115,3719967548252)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (13917117781/10278988800:ℚ) (19300547745727,19359120517406), powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219)⟩,⟨powerIntervalFromScaled (12394692347503703/62500000000000000:ℚ) (940928305223,944151854932), powerIntervalFromScaled (9346096472143527/40000000000000000:ℚ) (1195608035073,1199288315175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15932808379617,15967045237943), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164)⟩,⟨powerIntervalFromScaled (4278161584076473/40000000000000000:ℚ) (381788309981,383596647965), powerIntervalFromScaled (8653678690683797/62500000000000000:ℚ) (556693338367,559024940001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22026348765784,22106647781216), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811)⟩,⟨powerIntervalFromScaled (29430948722859953/62500000000000000:ℚ) (3328113204175,3333415838181), powerIntervalFromScaled (20498629962511527/40000000000000000:ℚ) (3765909176396,3771234865803)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219), powerIntervalFromScaled (23350443677/17131648000:ℚ) (19581966712068,19642703804894)⟩,⟨powerIntervalFromScaled (198621277357795197/1000000000000000000:ℚ) (943051352484,946279089438), powerIntervalFromScaled (234265928972258421/1000000000000000000:ℚ) (1200196922010,1203884653921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16186677151657,16222641280596)⟩,⟨powerIntervalFromScaled (107740323457541579/1000000000000000000:ℚ) (385895439424,387717227462), powerIntervalFromScaled (139529761031304803/1000000000000000000:ℚ) (562994443637,565343228455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22388387209556,22471694280391)⟩,⟨powerIntervalFromScaled (475220029242595197/1000000000000000000:ℚ) (3372859899386,3378168540258), powerIntervalFromScaled (517164976521958421/1000000000000000000:ℚ) (3816462082519,3821785518103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (23350443677/17131648000:ℚ) (19581966712068,19642703804894), powerIntervalFromScaled (35142101047/25697472000:ℚ) (19723500161525,19785332867013)⟩,⟨powerIntervalFromScaled (39763137138519519/200000000000000000:ℚ) (944400072794,947630466202), powerIntervalFromScaled (117383582717064069/500000000000000000:ℚ) (1203950103216,1207643910938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16186677151657,16222641280596), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16314423289387,16351263581830)⟩,⟨powerIntervalFromScaled (54319881542085931/500000000000000000:ℚ) (390610597483,392447748541), powerIntervalFromScaled (28142654069700481/200000000000000000:ℚ) (569984088990,572351814985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22388387209556,22471694280391), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163)⟩,⟨powerIntervalFromScaled (95891547088279519/200000000000000000:ℚ) (3416887390715,3422201103288), powerIntervalFromScaled (260888521924564069/500000000000000000:ℚ) (3866283614533,3871603880811)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (35142101047/25697472000:ℚ) (19723500161525,19785332867013), powerIntervalFromScaled (70517073157/51394944000:ℚ) (19865583335543,19928520653248)⟩,⟨powerIntervalFromScaled (6215563835521219/31250000000000000:ℚ) (944971613402,948203131680), powerIntervalFromScaled (58788960166253379/250000000000000000:ℚ) (1206862986711,1210561498245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16314423289387,16351263581830), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16442711039856,16480435881387)⟩,⟨powerIntervalFromScaled (27413159130271621/250000000000000000:ℚ) (395941985880,397796408288), powerIntervalFromScaled (4437801389910031/31250000000000000:ℚ) (577671444704,580059859041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22753610014521,22839979162657)⟩,⟨powerIntervalFromScaled (15112751811527469/31250000000000000:ℚ) (3460181192553,3465499091631), powerIntervalFromScaled (131575422901478379/250000000000000000:ℚ) (3915358419580,3920674655799)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (70517073157/51394944000:ℚ) (19865583335543,19928520653248), powerIntervalFromScaled (1179165737/856582400:ℚ) (20008216543334,20072267496365)⟩,⟨powerIntervalFromScaled (198868091030192673/1000000000000000000:ℚ) (944763742221,947994851439), powerIntervalFromScaled (235431676692759491/1000000000000000000:ℚ) (1208931555915,1212633401647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16442711039856,16480435881387), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729)⟩,⟨powerIntervalFromScaled (110779219270840509/1000000000000000000:ℚ) (401898608826,403772204863), powerIntervalFromScaled (143419138538507327/1000000000000000000:ℚ) (586066356769,588477194149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22753610014521,22839979162657), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744)⟩,⟨powerIntervalFromScaled (487670758927992673/1000000000000000000:ℚ) (3502727147294,3508048396755), powerIntervalFromScaled (530738662830659491/1000000000000000000:ℚ) (3963671466567,3968982865819)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20008216543334,20072267496365), powerIntervalFromScaled (70982815283/51394944000:ℚ) (20151400093263,20216573728231)⟩,⟨powerIntervalFromScaled (198725575436486591/1000000000000000000:ℚ) (943774851503,947004013817), powerIntervalFromScaled (235594398048772461/1000000000000000000:ℚ) (1210152371459,1213856182540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16700912707809,16740431904259)⟩,⟨powerIntervalFromScaled (112019784348427539/1000000000000000000:ℚ) (408490259942,410384924371), powerIntervalFromScaled (144942005345713409/1000000000000000000:ℚ) (595179335754,597614316732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23122021219983,23211506777643)⟩,⟨powerIntervalFromScaled (491645602673786591/1000000000000000000:ℚ) (3544511420084,3549835231972), powerIntervalFromScaled (535087702989972461/1000000000000000000:ℚ) (4011208041124,4016513849447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (70982815283/51394944000:ℚ) (20151400093263,20216573728231), powerIntervalFromScaled (35607843173/25697472000:ℚ) (20295134292855,20361439679817)⟩,⟨powerIntervalFromScaled (39694048619749831/200000000000000000:ℚ) (942003962396,945229634471), powerIntervalFromScaled (9425749268842803/40000000000000000:ℚ) (1210522573682,1214226980386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16700912707809,16740431904259), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16830827287217,16871256339336)⟩,⟨powerIntervalFromScaled (4534984093081197/40000000000000000:ℚ) (415727507432,417645125977), powerIntervalFromScaled (29315699089330169/200000000000000000:ℚ) (605021544622,607482373888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23122021219983,23211506777643), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933)⟩,⟨powerIntervalFromScaled (99106471154149831/200000000000000000:ℚ) (3585520493869,3590846127478), powerIntervalFromScaled (21573942397306803/40000000000000000:ℚ) (4057953740846,4063253256316)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (35607843173/25697472000:ℚ) (20295134292855,20361439679817), powerIntervalFromScaled (23816185803/17131648000:ℚ) (20439419448797,20506865681206)⟩,⟨powerIntervalFromScaled (99050921699154003/500000000000000000:ℚ) (939450730405,942671361825), powerIntervalFromScaled (235579407108845943/1000000000000000000:ℚ) (1210039885809,1213743515878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16830827287217,16871256339336), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16961284803225,17002632196277)⟩,⟨powerIntervalFromScaled (114843941384054057/1000000000000000000:ℚ) (423621677705,425564125456), powerIntervalFromScaled (74164428582745997/500000000000000000:ℚ) (615604785604,618093150215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23493624840419,23586281448563)⟩,⟨powerIntervalFromScaled (249665393475704003/500000000000000000:ℚ) (3625741164724,3631067925670), powerIntervalFromScaled (543520983844545943/1000000000000000000:ℚ) (4103894470794,4109187042610)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (23816185803/17131648000:ℚ) (20439419448797,20506865681206), powerIntervalFromScaled (527069327/377904000:ℚ) (20584255866946,20652852061597)⟩,⟨powerIntervalFromScaled (39524025582575993/200000000000000000:ℚ) (936115451764,939329483433), powerIntervalFromScaled (47080231195574961/200000000000000000:ℚ) (1208702617814,1212404094788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16961284803225,17002632196277), powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364)⟩,⟨powerIntervalFromScaled (23285613469085039/200000000000000000:ℚ) (432184837602,434153977367), powerIntervalFromScaled (30038667328864007/200000000000000000:ℚ) (626941486232,629459053816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23493624840419,23586281448563), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866)⟩,⟨powerIntervalFromScaled (100608133415015993/200000000000000000:ℚ) (3665160537443,3670487776728), powerIntervalFromScaled (109520945440954961/200000000000000000:ℚ) (4149016439247,4154301466798)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20584255866946,20652852061597), powerIntervalFromScaled (14382859907/10278988800:ℚ) (20729643852333,20799399149309)⟩,⟨powerIntervalFromScaled (197024850377450807/1000000000000000000:ℚ) (931999070773,935204933307), powerIntervalFromScaled (47021742483521847/200000000000000000:ℚ) (1206509670992,1210207612524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17223829958136,17267039587854)⟩,⟨powerIntervalFromScaled (23625448745578153/200000000000000000:ℚ) (441429775429,443427456013), powerIntervalFromScaled (152172177882349193/1000000000000000000:ℚ) (639044684661,641593101564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23868424865806,23964307472566)⟩,⟨powerIntervalFromScaled (506661769089650807/1000000000000000000:ℚ) (3703766021396,3709093134461), powerIntervalFromScaled (110319908948661847/200000000000000000:ℚ) (4193306153687,4198583085616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (14382859907/10278988800:ℚ) (20729643852333,20799399149309), powerIntervalFromScaled (12024528433/8565824000:ℚ) (20875583709167,20946507271790)⟩,⟨powerIntervalFromScaled (196315766644980573/1000000000000000000:ℚ) (927103188110,930299300223), powerIntervalFromScaled (234701812799001883/1000000000000000000:ℚ) (1203460543239,1207153559403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17223829958136,17267039587854), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17355918251176,17400071825979)⟩,⟨powerIntervalFromScaled (119941731782098117/1000000000000000000:ℚ) (451369980984,453398035413), powerIntervalFromScaled (154265622774719427/1000000000000000000:ℚ) (651928014365,654508903763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23868424865806,23964307472566), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790)⟩,⟨powerIntervalFromScaled (510193867992280573/1000000000000000000:ℚ) (3741545326606,3746871752376), powerIntervalFromScaled (555505193399001883/1000000000000000000:ℚ) (4236750417000,4242018750260)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (12024528433/8565824000:ℚ) (20875583709167,20946507271790), powerIntervalFromScaled (18153228181/12848736000:ℚ) (21169120249934,21242407926507)⟩,⟨powerIntervalFromScaled (179906011199388219/1000000000000000000:ℚ) (816110096110,819074691811), powerIntervalFromScaled (249003312823134173/1000000000000000000:ℚ) (1312074934752,1315936699905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17355918251176,17400071825979), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014)⟩,⟨powerIntervalFromScaled (108457966026165827/1000000000000000000:ℚ) (389656101608,391490149413), powerIntervalFromScaled (172060534599711781/1000000000000000000:ℚ) (764646410387,767496396312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404)⟩,⟨powerIntervalFromScaled (498050117343288219/1000000000000000000:ℚ) (3612164651733,3617491104692), powerIntervalFromScaled (578507733412834173/1000000000000000000:ℚ) (4495460890116,4500664891046)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (21169120249934,21242407926507), powerIntervalFromScaled (1461573097/1027898880:ℚ) (21464867906674,21540556628045)⟩,⟨powerIntervalFromScaled (7103073201145123/40000000000000000:ℚ) (800721274832,803652106788), powerIntervalFromScaled (247727326554080667/1000000000000000000:ℚ) (1302264562626,1306111638017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17889717114340,17937732554174)⟩,⟨powerIntervalFromScaled (112555080833019333/1000000000000000000:ℚ) (411344946326,413248686909), powerIntervalFromScaled (7086496212190877/40000000000000000:ℚ) (797992884155,800917685373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24819435167929,24923625171197)⟩,⟨powerIntervalFromScaled (20173099528781123/40000000000000000:ℚ) (3678865044283,3684192305809), powerIntervalFromScaled (586034180869280667/1000000000000000000:ℚ) (4581155112719,4586332992648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (1461573097/1027898880:ℚ) (21464867906674,21540556628045), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21762829083980,21840955965052)⟩,⟨powerIntervalFromScaled (174787544595633433/1000000000000000000:ℚ) (782414644592,785304751669), powerIntervalFromScaled (122994758704864189/500000000000000000:ℚ) (1288940904523,1292767857797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17889717114340,17937732554174), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244)⟩,⟨powerIntervalFromScaled (58558697135535811/500000000000000000:ℚ) (435927908398,437908637950), powerIntervalFromScaled (182727534637766567/1000000000000000000:ℚ) (834875091089,837880289322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24819435167929,24923625171197), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771)⟩,⟨powerIntervalFromScaled (510244270721133433/1000000000000000000:ℚ) (3742085308553,3747411720485), powerIntervalFromScaled (296600180590814189/500000000000000000:ℚ) (4663220226428,4668370917237)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21762829083980,21840955965052), powerIntervalFromScaled (37005069551/25697472000:ℚ) (22063006173760,22143608512680)⟩,⟨powerIntervalFromScaled (85768152701459271/500000000000000000:ℚ) (761245501779,764087740506), powerIntervalFromScaled (3809185474541117/15625000000000000:ℚ) (1272123242038,1275924511119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18432244566935,18484260778288)⟩,⟨powerIntervalFromScaled (1908545360446383/15625000000000000:ℚ) (463544003493,465608825355), powerIntervalFromScaled (94378877340690729/500000000000000000:ℚ) (875427892764,878518765079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25594686268659,25705774011172)⟩,⟨powerIntervalFromScaled (257899382784309271/500000000000000000:ℚ) (3801742869901,3807067062280), powerIntervalFromScaled (9375069065934867/15625000000000000:ℚ) (4741562477115,4746685262494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (37005069551/25697472000:ℚ) (22063006173760,22143608512680), powerIntervalFromScaled (18618970307/12848736000:ℚ) (22365401555378,22448516832745)⟩,⟨powerIntervalFromScaled (20977661554702359/125000000000000000:ℚ) (737282160349,740069180696), powerIntervalFromScaled (120560201359733289/500000000000000000:ℚ) (1251840936763,1255610801359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18432244566935,18484260778288), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847)⟩,⟨powerIntervalFromScaled (63822785935166711/500000000000000000:ℚ) (494341234591,496497023693), powerIntervalFromScaled (24406858530610141/125000000000000000:ℚ) (919793403465,922974887908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25594686268659,25705774011172), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199)⟩,⟨powerIntervalFromScaled (65123662740939859/125000000000000000:ℚ) (3857759660779,3863080535498), powerIntervalFromScaled (303222267532433289/500000000000000000:ℚ) (4816092431698,4821186931109)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (18618970307/12848736000:ℚ) (22365401555378,22448516832745), powerIntervalFromScaled (12490270559/8565824000:ℚ) (22670017595808,22755683473876)⟩,⟨powerIntervalFromScaled (163640714204839121/1000000000000000000:ℚ) (710606741179,713330963156), powerIntervalFromScaled (3718518171423357/15625000000000000:ℚ) (1228133789708,1231866342634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18983521062464,19039678501126)⟩,⟨powerIntervalFromScaled (1043869799249259/7812500000000000:ℚ) (528475800974,530729166524), powerIntervalFromScaled (202220649825560879/1000000000000000000:ℚ) (968120506719,971397167246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26382809051829,26501020973714)⟩,⟨powerIntervalFromScaled (525814236458339121/1000000000000000000:ℚ) (3910062050511,3915378764714), powerIntervalFromScaled (1196326001865029/1953125000000000:ℚ) (4886724907671,4891791060087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (12490270559/8565824000:ℚ) (22670017595808,22755683473876), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22976856649764,23065110971668)⟩,⟨powerIntervalFromScaled (31798561362090717/200000000000000000:ℚ) (681316118503,683969709934), powerIntervalFromScaled (7324382182976137/31250000000000000:ℚ) (1201052463960,1204741582354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18983521062464,19039678501126), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190)⟩,⟨powerIntervalFromScaled (4376815437267613/31250000000000000:ℚ) (566111344431,568468591173), powerIntervalFromScaled (41931369304789283/200000000000000000:ℚ) (1020564384506,1023940375326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26382809051829,26501020973714), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952)⟩,⟨powerIntervalFromScaled (106054390482510717/200000000000000000:ℚ) (3958580785025,3963892734283), powerIntervalFromScaled (19319555946363637/31250000000000000:ℚ) (4953378911346,4958416958749)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22976856649764,23065110971668), powerIntervalFromScaled (6361570811/4282912000:ℚ) (23597213156687,23690758615307)⟩,⟨powerIntervalFromScaled (117381640745729311/1000000000000000000:ℚ) (437365473864,439350642173), powerIntervalFromScaled (261699387996864937/1000000000000000000:ℚ) (1410941552163,1414945553048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323)⟩,⟨powerIntervalFromScaled (118424431101535063/1000000000000000000:ℚ) (443053053800,445055716569), powerIntervalFromScaled (254059371253270689/1000000000000000000:ℚ) (1351175673323,1355094938339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27589194514553,27718522467144)⟩,⟨powerIntervalFromScaled (497866666433129311/1000000000000000000:ℚ) (3610221185372,3615547588208), powerIntervalFromScaled (664475773180564937/1000000000000000000:ℚ) (5503922479243,5508680307702)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (6361570811/4282912000:ℚ) (23597213156687,23690758615307), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (52170657834237231/500000000000000000:ℚ) (368240902936,370004417209), powerIntervalFromScaled (252578093296657823/1000000000000000000:ℚ) (1339682810011,1343585346428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (133244229939042177/1000000000000000000:ℚ) (526332978283,528580314747), powerIntervalFromScaled (136345778168512769/500000000000000000:ℚ) (1498347549216,1502468908373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27589194514553,27718522467144), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (251769725727537231/500000000000000000:ℚ) (3670470622419,3675797879107), powerIntervalFromScaled (674695940592457823/1000000000000000000:ℚ) (5628025651624,5632709012804)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T25Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T25Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T25Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T25Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T25Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T25Pack4Fast.wy smallRowParametersB7T25Pack4Fast.wz smallRowParametersB7T25Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T26Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(8091524273129/8000000000000:ℚ),(3788604273129/8000000000000:ℚ),(-16149/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (31885837/160609200:ℚ) (294621026338,299423211452)⟩,⟨powerIntervalFromScaled (14731051316787231/500000000000000000:ℚ) (58057097830,58491282085), powerIntervalFromScaled (709089018828858421/1000000000000000000:ℚ) (6052004839451,6056404449009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (723704047/6424368000:ℚ) (85658938543,87549845207)⟩,⟨powerIntervalFromScaled (4282946927037231/500000000000000000:ℚ) (9552859147,9649465985), powerIntervalFromScaled (623782084055258421/1000000000000000000:ℚ) (5018547174121,5023556488551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (3978399/2141456000:ℚ) (11128027,11850271)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (566198641870158421/1000000000000000000:ℚ) (4356418276374,4361659611455)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (294621026338,299423211452), powerIntervalFromScaled (12240313/200761500:ℚ) (22466962452,23104322534)⟩,⟨powerIntervalFromScaled (32583116920872453/62500000000000000:ℚ) (3861444140403,3866764755463), powerIntervalFromScaled (36351139426945299/40000000000000000:ℚ) (8695894763058,8697653272320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723704047/6424368000:ℚ) (85658938543,87549845207), powerIntervalFromScaled (379754819/3212184000:ℚ) (95168292323,97222155991)⟩,⟨powerIntervalFromScaled (32119880461766203/62500000000000000:ℚ) (3781510292949,3786835390954), powerIntervalFromScaled (35503645961965299/40000000000000000:ℚ) (8401328546428,8403446533149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (11128027,11850271), powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129)⟩,⟨powerIntervalFromScaled (30085394529653703/62500000000000000:ℚ) (3436775222194,3442090955892), powerIntervalFromScaled (35153402069029299/40000000000000000:ℚ) (8280531849454,8282792965147)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB7T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (22466962452,23104322534), powerIntervalFromScaled (306312941/1606092000:ℚ) (269936081505,274446053431)⟩,⟨powerIntervalFromScaled (424830321937770029/500000000000000000:ℚ) (7882060117446,7884775106250), powerIntervalFromScaled (496263555494564671/500000000000000000:ℚ) (9891022055797,9891178891422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (95168292323,97222155991), powerIntervalFromScaled (3002232961/12848736000:ℚ) (420255187140,426409864213)⟩,⟨powerIntervalFromScaled (417232131398670029/500000000000000000:ℚ) (7676974741654,7679912069416), powerIntervalFromScaled (492628489001014671/500000000000000000:ℚ) (9785363151477,9785670389742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787)⟩,⟨powerIntervalFromScaled (387894362819970029/500000000000000000:ℚ) (6901349158397,6905053869500), powerIntervalFromScaled (476555823451864671/500000000000000000:ℚ) (9322504759272,9323451192089)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (269936081505,274446053431), powerIntervalFromScaled (821016319/3212184000:ℚ) (511048358217,518067661265)⟩,⟨powerIntervalFromScaled (29426779556585009/31250000000000000:ℚ) (9159287829514,9160451822833), powerIntervalFromScaled (1011373499688779289/1000000000000000000:ℚ) (10166338914735,10166581961349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (420255187140,426409864213), powerIntervalFromScaled (7487679607/25697472000:ℚ) (680010997021,688448356637)⟩,⟨powerIntervalFromScaled (28894339883547509/31250000000000000:ℚ) (8918203728938,8919681364121), powerIntervalFromScaled (996341589125279289/1000000000000000000:ℚ) (9946601934621,9946678998047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356)⟩,⟨powerIntervalFromScaled (13314580118775317/15625000000000000:ℚ) (7915588928641,7918266828910), powerIntervalFromScaled (938113926932879289/1000000000000000000:ℚ) (9108988168299,9110218364898)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (511048358217,518067661265), powerIntervalFromScaled (74016923/256974720:ℚ) (663102344095,671407451550)⟩,⟨powerIntervalFromScaled (970181336909478597/1000000000000000000:ℚ) (9567409259228,9568021521008), powerIntervalFromScaled (1005592831406564339/1000000000000000000:ℚ) (10081688050639,10081806911721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (680010997021,688448356637), powerIntervalFromScaled (968151347/3023232000:ℚ) (835465415032,845033174172)⟩,⟨powerIntervalFromScaled (952818764647278597/1000000000000000000:ℚ) (9318320190838,9319272253379), powerIntervalFromScaled (988696567526164339/1000000000000000000:ℚ) (9835307063601,9835543412406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825)⟩,⟨powerIntervalFromScaled (873274915981978597/1000000000000000000:ℚ) (8204112823181,8206463172865), powerIntervalFromScaled (916635709596964339/1000000000000000000:ℚ) (8805944213324,8807564695403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (663102344095,671407451550), powerIntervalFromScaled (257351689/803046000:ℚ) (836786735513,846363491092)⟩,⟨powerIntervalFromScaled (971155036346424383/1000000000000000000:ℚ) (9581439537481,9582032378417), powerIntervalFromScaled (503231879519185033/500000000000000000:ℚ) (10094427481615,10094564966124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (835465415032,845033174172), powerIntervalFromScaled (747574441/2141456000:ℚ) (1008371890313,1019040108434)⟩,⟨powerIntervalFromScaled (953887374612224383/1000000000000000000:ℚ) (9333590867003,9334522371967), powerIntervalFromScaled (494613725972335033/500000000000000000:ℚ) (9843022813247,9843248177733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568)⟩,⟨powerIntervalFromScaled (867192411498824383/1000000000000000000:ℚ) (8120770773082,8123217267498), powerIntervalFromScaled (455043828988485033/500000000000000000:ℚ) (8714200898468,8715936586528)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (836786735513,846363491092), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1032521706631,1043332146445)⟩,⟨powerIntervalFromScaled (241918544979848149/250000000000000000:ℚ) (9531312875145,9531974965133), powerIntervalFromScaled (1002964791229211463/1000000000000000000:ℚ) (10043277264810,10043340115742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1008371890313,1019040108434), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1199003876260,1210726869532)⟩,⟨powerIntervalFromScaled (237733676902673149/250000000000000000:ℚ) (9291415815219,9292404008747), powerIntervalFromScaled (985806275749211463/1000000000000000000:ℚ) (9793333743035,9793629692644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521)⟩,⟨powerIntervalFromScaled (214250303277948149/250000000000000000:ℚ) (7981735024933,7984339155280), powerIntervalFromScaled (899488739245011463/1000000000000000000:ℚ) (8566345898295,8568264310064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1032521706631,1043332146445), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1250693786137,1262677673341)⟩,⟨powerIntervalFromScaled (479873548458116077/500000000000000000:ℚ) (9417467662107,9418285608855), powerIntervalFromScaled (995106448934592897/1000000000000000000:ℚ) (9928594238070,9928697196691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1199003876260,1210726869532), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1407616839499,1420334016365)⟩,⟨powerIntervalFromScaled (471990731306916077/500000000000000000:ℚ) (9192336047966,9193456326526), powerIntervalFromScaled (978458231971692897/1000000000000000000:ℚ) (9686879566533,9687325509470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396)⟩,⟨powerIntervalFromScaled (421363460055366077/500000000000000000:ℚ) (7788273316901,7791090952093), powerIntervalFromScaled (884870022575792897/1000000000000000000:ℚ) (8363729554451,8365892362055)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1250693786137,1262677673341), powerIntervalFromScaled (144618763/321218400:ℚ) (1755758650755,1769826015116)⟩,⟨powerIntervalFromScaled (920880885047058733/1000000000000000000:ℚ) (8865584145140,8867128993035), powerIntervalFromScaled (990501990504415971/1000000000000000000:ℚ) (9861554447469,9861753394202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1407616839499,1420334016365), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1879731761581,1894199489003)⟩,⟨powerIntervalFromScaled (908443537658358733/1000000000000000000:ℚ) (8691213141661,8692977478290), powerIntervalFromScaled (974809685168215971/1000000000000000000:ℚ) (9634158096927,9634677699334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383)⟩,⟨powerIntervalFromScaled (792316194120358733/1000000000000000000:ℚ) (7117180735442,7120683990670), powerIntervalFromScaled (873863020561515971/1000000000000000000:ℚ) (8212185212613,8214526184656)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1755758650755,1769826015116), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (476057067462362769/500000000000000000:ℚ) (9308255190442,9309220782843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1879731761581,1894199489003), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (469858411921062769/500000000000000000:ℚ) (9131733410620,9132933720027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (411903806470012769/500000000000000000:ℚ) (7534177498529,7537264972268)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T26Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (674132563/803046000:ℚ) (6828583803728,6840543277062)⟩,⟨powerIntervalFromScaled (2218178361469/5000000000000:ℚ) (3050463568276,3055708992079), powerIntervalFromScaled (219606621028726851/250000000000000000:ℚ) (8274908853156,8277176569643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (306420629/377904000:ℚ) (6331135286121,6344424428848)⟩,⟨powerIntervalFromScaled (308279723197/625000000000:ℚ) (3561395587642,3566720232266), powerIntervalFromScaled (219606621028726851/250000000000000000:ℚ) (8274908853156,8277176569643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661)⟩,⟨powerIntervalFromScaled (2826364249339/10000000000000:ℚ) (1578839084448,1583061970119), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6828583803728,6840543277062), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (347708185204279971/500000000000000000:ℚ) (5882293794167,5886812315155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6331135286121,6344424428848), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (44711102597864967/500000000000000000:ℚ) (293927675124,295431647090), powerIntervalFromScaled (372580611084629971/500000000000000000:ℚ) (6506978804897,6511026184670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (266938269960929971/500000000000000000:ℚ) (3997951637733,4003259087559)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22940779114013299/40000000000000000:ℚ) (4438947907551,4444167844231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39937661084171297/62500000000000000:ℚ) (5198433301485,5203356998335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26568741971925299/40000000000000000:ℚ) (5500810295477,5505569939742)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23696670063716,23791070911745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649102639657358421/1000000000000000000:ℚ) (5318900218304,5323761524976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20370527511610,20437428431513)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (313738391634158421/1000000000000000000:ℚ) (1838955408475,1843467147560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144)⟩,⟨powerIntervalFromScaled (62396420269733433/1000000000000000000:ℚ) (173753562663,174775529379), powerIntervalFromScaled (699268338797258421/1000000000000000000:ℚ) (5929951971107,5934437805741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23696670063716,23791070911745), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (57143503185687231/500000000000000000:ℚ) (420623977740,422557022316), powerIntervalFromScaled (6906975357184621/7812500000000000:ℚ) (8353000734072,8355176286501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20370527511610,20437428431513), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7218359350372367/15625000000000000:ℚ) (3236419233272,3241706824851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (82011029542337231/500000000000000000:ℚ) (713027148405,715757127535), powerIntervalFromScaled (6906975357184621/7812500000000000:ℚ) (8353000734072,8355176286501)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB7T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T26Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T26Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (322836769/535364000:ℚ) (3319920966577,3336755667662)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343090962675358421/1000000000000000000:ℚ) (2095618249551,2100362562257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (49037531/100380750:ℚ) (2097753177764,2112835114463)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (428014890571058421/1000000000000000000:ℚ) (2894837967536,2900035524550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3319920966577,3336755667662), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4252164467550,4268877354752)⟩,⟨powerIntervalFromScaled (6047035469509953/62500000000000000:ℚ) (329781175803,331413402022), powerIntervalFromScaled (390928042874055381/1000000000000000000:ℚ) (2535846796457,2540886566990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2097753177764,2112835114463), powerIntervalFromScaled (120138137/214145600:ℚ) (2836340640452,2852782557112)⟩,⟨powerIntervalFromScaled (14897627954759953/62500000000000000:ℚ) (1230976036446,1234713097406), powerIntervalFromScaled (513144821755355381/1000000000000000000:ℚ) (3773201288581,3778526713177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2106458581403,2121562803081)⟩,⟨powerIntervalFromScaled (19467751417453703/62500000000000000:ℚ) (1819684264794,1824176531568), powerIntervalFromScaled (585292368397155381/1000000000000000000:ℚ) (4572686368936,4577866934249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4252164467550,4268877354752), powerIntervalFromScaled (120138137/160609200:ℚ) (5310370635762,5325810736666)⟩,⟨powerIntervalFromScaled (188432155065918643/1000000000000000000:ℚ) (873222802925,876309087848), powerIntervalFromScaled (18144788710937299/40000000000000000:ℚ) (3151268711500,3156538968918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2836340640452,2852782557112), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (349647745811818643/1000000000000000000:ℚ) (2154380029114,2159170967821), powerIntervalFromScaled (23808084019329299/40000000000000000:ℚ) (4686225579583,4691368271941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2106458581403,2121562803081), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453)⟩,⟨powerIntervalFromScaled (418647902487218643/1000000000000000000:ℚ) (2802758955840,2807922528629), powerIntervalFromScaled (26727612255525299/40000000000000000:ℚ) (5548926923923,5553658210711)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5310370635762,5325810736666), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5887447108464,5901771613728)⟩,⟨powerIntervalFromScaled (143464043922920029/500000000000000000:ℚ) (1613982792205,1618248122640), powerIntervalFromScaled (6416392238027743/15625000000000000:ℚ) (2724876727726,2730008142805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4173475215512,4190237839222)⟩,⟨powerIntervalFromScaled (229040732648220029/500000000000000000:ℚ) (3196650274025,3201930178631), powerIntervalFromScaled (279302754716199/488281250000000:ℚ) (4421914281029,4427138817379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651)⟩,⟨powerIntervalFromScaled (261565795676770029/500000000000000000:ℚ) (3880954694695,3886273850105), powerIntervalFromScaled (20030716081983611/31250000000000000:ℚ) (5221984791852,5226896605935)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5887447108464,5901771613728), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6188100580107,6201739540965)⟩,⟨powerIntervalFromScaled (319968185601436277/1000000000000000000:ℚ) (1892541517109,1897105873488), powerIntervalFromScaled (380689617098225311/1000000000000000000:ℚ) (2439415580812,2444400832243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4173475215512,4190237839222), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4423615201591,4440196768412)⟩,⟨powerIntervalFromScaled (496122462856736277/1000000000000000000:ℚ) (3591759704892,3597085555980), powerIntervalFromScaled (552086806393425311/1000000000000000000:ℚ) (4198718465454,4203994361528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152)⟩,⟨powerIntervalFromScaled (558714115882736277/1000000000000000000:ℚ) (4272550215314,4277810978258), powerIntervalFromScaled (617150693007725311/1000000000000000000:ℚ) (4940800447248,4945843898272)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6188100580107,6201739540965), powerIntervalFromScaled (878544601/1070728000:ℚ) (6496875531298,6509740852231)⟩,⟨powerIntervalFromScaled (79257064258906503/250000000000000000:ℚ) (1867192975419,1871732719334), powerIntervalFromScaled (187981874611814671/500000000000000000:ℚ) (2395304362435,2400262847773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4423615201591,4440196768412), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4681654645578,4697981509805)⟩,⟨powerIntervalFromScaled (124551047819556503/250000000000000000:ℚ) (3613797155334,3619123649227), powerIntervalFromScaled (276206143537614671/500000000000000000:ℚ) (4202335004149,4207610202432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656)⟩,⟨powerIntervalFromScaled (139502781848281503/250000000000000000:ℚ) (4264699317592,4269961777984), powerIntervalFromScaled (307518093835264671/500000000000000000:ℚ) (4916090534984,4921144466231)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6496875531298,6509740852231), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6654318810161,6666763600166)⟩,⟨powerIntervalFromScaled (1276513093439923/3906250000000000:ℚ) (1951750662637,1956370604165), powerIntervalFromScaled (178431711685479009/500000000000000000:ℚ) (2219636092343,2224476092437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4681654645578,4697981509805), powerIntervalFromScaled (18375384511/25697472000:ℚ) (4813648278921,4829819426133)⟩,⟨powerIntervalFromScaled (15952555291372509/31250000000000000:ℚ) (3744630044388,3749956389589), powerIntervalFromScaled (269192755971479009/500000000000000000:ℚ) (4047373239351,4052674247696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4230178465527,4246905926625)⟩,⟨powerIntervalFromScaled (17774159977335009/31250000000000000:ℚ) (4385385292131,4390619372046), powerIntervalFromScaled (299120448102679009/500000000000000000:ℚ) (4721217670753,4726347884176)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6654318810161,6666763600166), powerIntervalFromScaled (431016251/513949440:ℚ) (6813804682720,6825806111795)⟩,⟨powerIntervalFromScaled (20170267296875779/62500000000000000:ℚ) (1916402673576,1920989748763), powerIntervalFromScaled (88076802115917929/250000000000000000:ℚ) (2178359767031,2183169062540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18375384511/25697472000:ℚ) (4813648278921,4829819426133), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4947630616401,4963626742080)⟩,⟨powerIntervalFromScaled (31808888357594529/62500000000000000:ℚ) (3728143807903,3733470540943), powerIntervalFromScaled (134093565396917929/250000000000000000:ℚ) (4025304815479,4030608808699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4230178465527,4246905926625), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994)⟩,⟨powerIntervalFromScaled (35352210326882029/62500000000000000:ℚ) (4350088586435,4355331469837), powerIntervalFromScaled (148680310731767929/250000000000000000:ℚ) (4680695977942,4685840607765)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6813804682720,6825806111795), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6975337147458,6986872121052)⟩,⟨powerIntervalFromScaled (158935742872170643/500000000000000000:ℚ) (1874452398290,1878999241466), powerIntervalFromScaled (173481186791807543/500000000000000000:ℚ) (2130251807484,2135023885574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4947630616401,4963626742080), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5083606171234,5099407678485)⟩,⟨powerIntervalFromScaled (253308965000520643/500000000000000000:ℚ) (3703297879193,3708624997289), powerIntervalFromScaled (266789890107757543/500000000000000000:ℚ) (3994705660066,4000013502147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4532805670177,4549287651571)⟩,⟨powerIntervalFromScaled (280814966346220643/500000000000000000:ℚ) (4305162312473,4310415801350), powerIntervalFromScaled (295167551926057543/500000000000000000:ℚ) (4630352955462,4635514788462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6975337147458,6986872121052), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7138920167582,7149965328530)⟩,⟨powerIntervalFromScaled (31223303192911571/100000000000000000:ℚ) (1826079955183,1830578717033), powerIntervalFromScaled (340833393093479289/1000000000000000000:ℚ) (2075504926483,2080232734915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5083606171234,5099407678485), powerIntervalFromScaled (190739977/256974720:ℚ) (5221579410554,5237166412571)⟩,⟨powerIntervalFromScaled (50351292352501571/100000000000000000:ℚ) (3670188143612,3675515399654), powerIntervalFromScaled (530006490715879289/1000000000000000000:ℚ) (3955686161103,3960998418877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4532805670177,4549287651571), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819)⟩,⟨powerIntervalFromScaled (55676049450021571/100000000000000000:ℚ) (4250743653461,4256009079572), powerIntervalFromScaled (585086540821579289/1000000000000000000:ℚ) (4570337458560,4575518764680)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7138920167582,7149965328530), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7472253554520,7482247977696)⟩,⟨powerIntervalFromScaled (289097284294878597/1000000000000000000:ℚ) (1631838582957,1636125052414), powerIntervalFromScaled (342805650470064339/1000000000000000000:ℚ) (2093072946278,2097815185906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5221579410554,5237166412571), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5503536586942,5518633770431)⟩,⟨powerIntervalFromScaled (485458705021378597/1000000000000000000:ℚ) (3479541441796,3484860958755), powerIntervalFromScaled (534539726172864339/1000000000000000000:ℚ) (4005208618985,4010515178064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261)⟩,⟨powerIntervalFromScaled (534926260538378597/1000000000000000000:ℚ) (4009440224170,4014746255063), powerIntervalFromScaled (587860531752264339/1000000000000000000:ℚ) (4602026310219,4607197475430)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7472253554520,7482247977696), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7813835869164,7822683021417)⟩,⟨powerIntervalFromScaled (273523083313924383/1000000000000000000:ℚ) (1505026705554,1509156723207), powerIntervalFromScaled (162774318997935033/500000000000000000:ℚ) (1940952499006,1945562499614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5503536586942,5518633770431), powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536)⟩,⟨powerIntervalFromScaled (474985245702024383/1000000000000000000:ℚ) (3370425895343,3375734231670), powerIntervalFromScaled (261210167376835033/500000000000000000:ℚ) (3873248901400,3878568650303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287)⟩,⟨powerIntervalFromScaled (520335795326924383/1000000000000000000:ℚ) (3850692738720,3856014097217), powerIntervalFromScaled (285984672941485033/500000000000000000:ℚ) (4421432131089,4426656796257)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7813835869164,7822683021417), powerIntervalFromScaled (397992053/428291200:ℚ) (8521868789716,8528123690032)⟩,⟨powerIntervalFromScaled (54798756390173149/250000000000000000:ℚ) (1089095683679,1092595613765), powerIntervalFromScaled (316975032681292897/1000000000000000000:ℚ) (1866735060956,1871274355690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6397803601625,6410924621703)⟩,⟨powerIntervalFromScaled (107728733098398149/250000000000000000:ℚ) (2923535584607,2928742860215), powerIntervalFromScaled (519004919662592897/1000000000000000000:ℚ) (3836313495302,3841635780177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433)⟩,⟨powerIntervalFromScaled (116752665880148149/250000000000000000:ℚ) (3288083461659,3293379984475), powerIntervalFromScaled (564442129132192897/1000000000000000000:ℚ) (4336689467932,4341935584944)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8521868789716,8528123690032), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9263257017584,9266509475065)⟩,⟨powerIntervalFromScaled (171212539052158733/1000000000000000000:ℚ) (759147475383,761984923867), powerIntervalFromScaled (263384490146515971/1000000000000000000:ℚ) (1424233089079,1428255430412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6397803601625,6410924621703), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7034645048891,7046004444371)⟩,⟨powerIntervalFromScaled (393263042121558733/1000000000000000000:ℚ) (2558003702272,2563055242026), powerIntervalFromScaled (475791008955615971/1000000000000000000:ℚ) (3378781566108,3384090937294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455)⟩,⟨powerIntervalFromScaled (418727196413158733/1000000000000000000:ℚ) (2803534479820,2808698356923), powerIntervalFromScaled (511974078559915971/1000000000000000000:ℚ) (3760632230451,3765958098747)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9263257017584,9266509475065), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (30615256079270289/1000000000000000000:ℚ) (61406369946,61860581154), powerIntervalFromScaled (100682149120912769/500000000000000000:ℚ) (962137337858,965402408401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7034645048891,7046004444371), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (212112747555562769/500000000000000000:ℚ) (2857474551516,2862658837466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (224881800559562769/500000000000000000:ℚ) (3112212473284,3117473671289)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1573797636551/5000000000000:ℚ) (1847705485840,1852225969593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (429021187/401523000:ℚ) (11545885287890,11553535987768)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15374957107431,15405464816953)⟩,⟨powerIntervalFromScaled (221969650023378597/1000000000000000000:ℚ) (1109293343930,1112828590622), powerIntervalFromScaled (178970237571585033/500000000000000000:ℚ) (2229429133860,2234276254867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11545885287890,11553535987768), powerIntervalFromScaled (473147337/428291200:ℚ) (12412756337241,12425126035889)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63469389146521403/1000000000000000000:ℚ) (178135566981,179176849411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609), powerIntervalFromScaled (1172335571/1027898880:ℚ) (13301798442588,13319299306411)⟩,⟨powerIntervalFromScaled (4710662618078597/1000000000000000000:ℚ) (3988132315,4033559088), powerIntervalFromScaled (74661962044485033/500000000000000000:ℚ) (621647027920,624150994496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15374957107431,15405464816953), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16384140712644,16421461131115)⟩,⟨powerIntervalFromScaled (8611856958760009/31250000000000000:ℚ) (1521584221642,1525735518762), powerIntervalFromScaled (425133220950779289/1000000000000000000:ℚ) (2866410770763,2871598294758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12412756337241,12425126035889), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13313555839744,13331126449418)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (116099752781079289/1000000000000000000:ℚ) (430405660832,432369275201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/1027898880:ℚ) (13301798442588,13319299306411), powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871)⟩,⟨powerIntervalFromScaled (1066618065562817/15625000000000000:ℚ) (198129331910,199256812840), powerIntervalFromScaled (227906911426379289/1000000000000000000:ℚ) (1152904164461,1156513861123)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16384140712644,16421461131115), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16901724832782,16942652380314)⟩,⟨powerIntervalFromScaled (87759103380781503/250000000000000000:ℚ) (2166890867517,2171691431388), powerIntervalFromScaled (216829522632864671/500000000000000000:ℚ) (2950772278458,2955988400684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13313555839744,13331126449418), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13776737314344,13797093429111)⟩,⟨powerIntervalFromScaled (10994481558281503/250000000000000000:ℚ) (104231095521,104921710985), powerIntervalFromScaled (59551575072714671/500000000000000000:ℚ) (446767350023,448781380327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871), powerIntervalFromScaled (61962960739/51394944000:ℚ) (15004776398405,15032861130332)⟩,⟨powerIntervalFromScaled (38776179149856503/250000000000000000:ℚ) (657114628821,659708486415), powerIntervalFromScaled (121339960133764671/500000000000000000:ℚ) (1263686370583,1267474633637)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16901724832782,16942652380314), powerIntervalFromScaled (331943657/256974720:ℚ) (17427998780285,17472669435570)⟩,⟨powerIntervalFromScaled (374934622976136277/1000000000000000000:ℚ) (2385732228218,2390684750740), powerIntervalFromScaled (461321271501625311/1000000000000000000:ℚ) (3229731167464,3235017516011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13776737314344,13797093429111), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14248470547972,14271737807061)⟩,⟨powerIntervalFromScaled (62435871132336277/1000000000000000000:ℚ) (173914069425,174936746459), powerIntervalFromScaled (141228108650725311/1000000000000000000:ℚ) (573033133647,575409083170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (15004776398405,15032861130332), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574)⟩,⟨powerIntervalFromScaled (185239779538436277/1000000000000000000:ℚ) (851695992159,854737066106), powerIntervalFromScaled (276959807202025311/1000000000000000000:ℚ) (1532730998903,1536896474484)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17427998780285,17472669435570), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17962983454834,18011534773814)⟩,⟨powerIntervalFromScaled (397272546433651899/1000000000000000000:ℚ) (2596191572034,2601262745475), powerIntervalFromScaled (7616556940490243/15625000000000000:ℚ) (3500512246161,3505833339736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14248470547972,14271737807061), powerIntervalFromScaled (614351017/513949440:ℚ) (14728778127218,14755083851705)⟩,⟨powerIntervalFromScaled (79319723202351899/1000000000000000000:ℚ) (246708198324,248033405538), powerIntervalFromScaled (5056704749389861/31250000000000000:ℚ) (699052100859,701748673579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16201752049818,16237819329183)⟩,⟨powerIntervalFromScaled (214180001856851899/1000000000000000000:ℚ) (1052887830412,1056323083238), powerIntervalFromScaled (9690253116508611/31250000000000000:ℚ) (1807783573473,1812263667875)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17962983454834,18011534773814), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18233748779561,18284292502606)⟩,⟨powerIntervalFromScaled (217353138800289563/500000000000000000:ℚ) (2961187567729,2966406976523), powerIntervalFromScaled (484546203857337229/1000000000000000000:ℚ) (3469991197586,3475309935995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14728778127218,14755083851705), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14972154276112,15000027499437)⟩,⟨powerIntervalFromScaled (55642872419489563/500000000000000000:ℚ) (404585908113,406468112164), powerIntervalFromScaled (156119703540437229/1000000000000000000:ℚ) (663405773691,666015281500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16201752049818,16237819329183), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16508746142923,16546928111998)⟩,⟨powerIntervalFromScaled (129291568549489563/500000000000000000:ℚ) (1386465437897,1390435189228), powerIntervalFromScaled (310809764796537229/1000000000000000000:ℚ) (1813932924373,1818419322632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18233748779561,18284292502606), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (222550063587370029/500000000000000000:ℚ) (3065184825888,3070434173232), powerIntervalFromScaled (496024409400587371/1000000000000000000:ℚ) (3590722747197,3596048563227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14972154276112,15000027499437), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (59470338414920029/500000000000000000:ℚ) (445877323008,447888633498), powerIntervalFromScaled (164812900617387371/1000000000000000000:ℚ) (718054909138,720796809202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16508746142923,16546928111998), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (136299931755470029/500000000000000000:ℚ) (1497611609727,1501732012218), powerIntervalFromScaled (326016794560187371/1000000000000000000:ℚ) (1945031309349,1949645075159)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18781838203874,18836471848837)⟩,⟨powerIntervalFromScaled (227545613202832641/500000000000000000:ℚ) (3166213169141,3171486707241), powerIntervalFromScaled (20284133976485299/40000000000000000:ℚ) (3708482543131,3713809600739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15465365098397,15496470883678)⟩,⟨powerIntervalFromScaled (63094755090132641/500000000000000000:ℚ) (486125336417,488257137579), powerIntervalFromScaled (6924130115849299/40000000000000000:ℚ) (771425185980,774290548465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17132066645344,17174623270568)⟩,⟨powerIntervalFromScaled (143153112295532641/500000000000000000:ℚ) (1608875352566,1613134583931), powerIntervalFromScaled (13636739663409299/40000000000000000:ℚ) (2076261982481,2080990417222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18781838203874,18836471848837), powerIntervalFromScaled (1017399767/755808000:ℚ) (19059167379879,19115898927695)⟩,⟨powerIntervalFromScaled (58084571350157621/125000000000000000:ℚ) (3264104366254,3269396891021), powerIntervalFromScaled (517779733365965021/1000000000000000000:ℚ) (3823091168566,3828414236466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15465365098397,15496470883678), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15715205242740,15747976500759)⟩,⟨powerIntervalFromScaled (16628657531695121/125000000000000000:ℚ) (525092961968,527336803719), powerIntervalFromScaled (180987490672365021/1000000000000000000:ℚ) (823286739475,826266936669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17132066645344,17174623270568), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482)⟩,⟨powerIntervalFromScaled (37462426868532621/125000000000000000:ℚ) (1719995542822,1724382288500), powerIntervalFromScaled (355511777444665021/1000000000000000000:ℚ) (2207365577909,2212196567273)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19059167379879,19115898927695), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19338689558943,19397554559384)⟩,⟨powerIntervalFromScaled (236926617709310239/500000000000000000:ℚ) (3358698112685,3364004945928), powerIntervalFromScaled (132012589853035657/250000000000000000:ℚ) (3934376897527,3939691332027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15715205242740,15747976500759), powerIntervalFromScaled (125027083/100774400:ℚ) (15967205495155,16001675291760)⟩,⟨powerIntervalFromScaled (69728510852360239/500000000000000000:ℚ) (562565743238,564913362243), powerIntervalFromScaled (47115608162435657/250000000000000000:ℚ) (873427780748,876514492439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17767860319074,17814987570710)⟩,⟨powerIntervalFromScaled (156388353487360239/500000000000000000:ℚ) (1830726755651,1835230216153), powerIntervalFromScaled (92448415136185657/250000000000000000:ℚ) (2338096541066,2343018558232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19338689558943,19397554559384), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19620407243867,19681441436973)⟩,⟨powerIntervalFromScaled (120654592643255219/250000000000000000:ℚ) (3449841729843,3455158700720), powerIntervalFromScaled (537912109477872423/1000000000000000000:ℚ) (4042175411135,4047477138223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15967205495155,16001675291760), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16221368549410,16257570152676)⟩,⟨powerIntervalFromScaled (36367491048555219/250000000000000000:ℚ) (598349029416,600792360454), powerIntervalFromScaled (195524981048172423/1000000000000000000:ℚ) (921652797760,924838011014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17767860319074,17814987570710), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788)⟩,⟨powerIntervalFromScaled (81383861646530219/250000000000000000:ℚ) (1940837608086,1945447502457), powerIntervalFromScaled (383761231259372423/1000000000000000000:ℚ) (2468221811807,2473223917772)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (73/128:ℚ) (2939856290437,2956412108412)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19620407243867,19681441436973), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19762090179357,19824222430532)⟩,⟨powerIntervalFromScaled (125239771833296793/250000000000000000:ℚ) (3643026129979,3648353176625), powerIntervalFromScaled (33314247746627123/62500000000000000:ℚ) (3988672068182,3993980629243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16221368549410,16257570152676), powerIntervalFromScaled (21487475173/17131648000:ℚ) (16349261964574,16386342009614)⟩,⟨powerIntervalFromScaled (40263804471871793/250000000000000000:ℚ) (694265202938,696950240126), powerIntervalFromScaled (11827495115889623/62500000000000000:ℚ) (878696540870,881794198355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18252912562885,18303598011599)⟩,⟨powerIntervalFromScaled (86990734686821793/250000000000000000:ℚ) (2139231920408,2144011064099), powerIntervalFromScaled (23810345128295873/62500000000000000:ℚ) (2441998711017,2446985493855)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2939856290437,2956412108412), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19762090179357,19824222430532), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19904322923593,19967562238804)⟩,⟨powerIntervalFromScaled (505137491439501043/1000000000000000000:ℚ) (3687499761788,3692826999374), powerIntervalFromScaled (537541569864109947/1000000000000000000:ℚ) (4038108458992,4043410741706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21487475173/17131648000:ℚ) (16349261964574,16386342009614), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16477697082995,16515663962204)⟩,⟨powerIntervalFromScaled (163854669961201043/1000000000000000000:ℚ) (711964405004,714691857774), powerIntervalFromScaled (192351742204109947/1000000000000000000:ℚ) (899883946055,903025160403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18252912562885,18303598011599), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18416162823412,18468059365745)⟩,⟨powerIntervalFromScaled (354219729792301043/1000000000000000000:ℚ) (2195656188139,2200478486732), powerIntervalFromScaled (387591282558209947/1000000000000000000:ℚ) (2504289888644,2509312412402)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (75/128:ℚ) (3118285105875,3134998283832)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19904322923593,19967562238804), powerIntervalFromScaled (23604427199/17131648000:ℚ) (20047105785557,20111461194309)⟩,⟨powerIntervalFromScaled (63651458861231149/125000000000000000:ℚ) (3731027616446,3736354289243), powerIntervalFromScaled (541951058219484221/1000000000000000000:ℚ) (4086589566989,4091884842136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16477697082995,16515663962204), powerIntervalFromScaled (12985633529/10278988800:ℚ) (16606674236851,16645536367618)⟩,⟨powerIntervalFromScaled (20818635853756149/125000000000000000:ℚ) (729131679891,731899663556), powerIntervalFromScaled (195358575550384221/1000000000000000000:ℚ) (920507160563,923690077012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18416162823412,18468059365745), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18580197086281,18633317305354)⟩,⟨powerIntervalFromScaled (45049457608968649/125000000000000000:ℚ) (2251803551602,2256666708638), powerIntervalFromScaled (394136669323984221/1000000000000000000:ℚ) (2566309203840,2571365083549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3118285105875,3134998283832), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (20047105785557,20111461194309), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20190439073384,20255919628671)⟩,⟨powerIntervalFromScaled (513181292865192849/1000000000000000000:ℚ) (3773593053589,3778918463381), powerIntervalFromScaled (4370048558101457/8000000000000000:ℚ) (4134097686397,4139385287265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12985633529/10278988800:ℚ) (16606674236851,16645536367618), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16736193757329,16775959581977)⟩,⟨powerIntervalFromScaled (169138137994592849/1000000000000000000:ℚ) (745748670398,748555327195), powerIntervalFromScaled (1586080520746257/8000000000000000:ℚ) (940547034300,943769831301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18580197086281,18633317305354), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585)⟩,⟨powerIntervalFromScaled (366490422937592849/1000000000000000000:ℚ) (2307649430444,2312551215224), powerIntervalFromScaled (3204810788432657/8000000000000000:ℚ) (2628031502258,2633118423469)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20190439073384,20255919628671), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20478758154977,20546516255993)⟩,⟨powerIntervalFromScaled (12660428762871121/25000000000000000:ℚ) (3701154064247,3706481204286), powerIntervalFromScaled (282507043908297303/500000000000000000:ℚ) (4343110494411,4348355069299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16736193757329,16775959581977), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16996861217979,17038459856785)⟩,⟨powerIntervalFromScaled (4024815472733621/25000000000000000:ℚ) (693871037562,696555122756), powerIntervalFromScaled (107104223947897303/500000000000000000:ℚ) (1053092116037,1056527738780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771)⟩,⟨powerIntervalFromScaled (9046870820233621/25000000000000000:ℚ) (2265317409436,2270190095876), powerIntervalFromScaled (211875055547197303/500000000000000000:ℚ) (2852798088135,2857980663449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20478758154977,20546516255993), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20769282616756,20839354755983)⟩,⟨powerIntervalFromScaled (513509044230218643/1000000000000000000:ℚ) (3777114265665,3782439539754), powerIntervalFromScaled (286605339377530901/500000000000000000:ℚ) (4435456877910,4440677765005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16996861217979,17038459856785), powerIntervalFromScaled (826156537/642436800:ℚ) (17259702094861,17303167614792)⟩,⟨powerIntervalFromScaled (165319350530418643/1000000000000000000:ℚ) (721280503120,724030024228), powerIntervalFromScaled (109795982317980901/500000000000000000:ℚ) (1091977988051,1095482990970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683)⟩,⟨powerIntervalFromScaled (373334161544418643/1000000000000000000:ℚ) (2370870024864,2375813178918), powerIntervalFromScaled (218216413212530901/500000000000000000:ℚ) (2978384278171,2983608997459)⟩⟩])

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20769282616756,20839354755983), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21062014893902,21134437749821)⟩,⟨powerIntervalFromScaled (520176160923121219/1000000000000000000:ℚ) (3848967097592,3854288571370), powerIntervalFromScaled (580983914513855381/1000000000000000000:ℚ) (4523597694261,4528793377025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17259702094861,17303167614792), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17524719002447,17570085667752)⟩,⟨powerIntervalFromScaled (169218108733621219/1000000000000000000:ℚ) (746263814684,749071661744), powerIntervalFromScaled (224548706306955381/1000000000000000000:ℚ) (1128172034932,1131739809731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075)⟩,⟨powerIntervalFromScaled (384462643338021219/1000000000000000000:ℚ) (2474814744686,2479820639518), powerIntervalFromScaled (448787766339255381/1000000000000000000:ℚ) (3102353231841,3107612031119)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21062014893902,21134437749821), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21356957408552,21431767844812)⟩,⟨powerIntervalFromScaled (526416029321008547/1000000000000000000:ℚ) (3916601065889,3921917188460), powerIntervalFromScaled (147082774162049857/250000000000000000:ℚ) (4607408684947,4612578096297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17524719002447,17570085667752), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17791914539959,17839216811215)⟩,⟨powerIntervalFromScaled (172686440175508547/1000000000000000000:ℚ) (768713196786,771572417971), powerIntervalFromScaled (57268998322124857/250000000000000000:ℚ) (1161553698281,1165177873857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520)⟩,⟨powerIntervalFromScaled (395257992730408547/1000000000000000000:ℚ) (2576981970413,2582043369949), powerIntervalFromScaled (115203107654749857/250000000000000000:ℚ) (3224528404881,3229813772592)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21356957408552,21431767844812), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21654112569956,21731347634554)⟩,⟨powerIntervalFromScaled (26611311563496631/50000000000000000:ℚ) (3979911003815,3985220585353), powerIntervalFromScaled (148812396351974547/250000000000000000:ℚ) (4686771742237,4691914242718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17791914539959,17839216811215), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18061291291570,18110563824741)⟩,⟨powerIntervalFromScaled (8786097220531631/50000000000000000:ℚ) (788532410772,791436195815), powerIntervalFromScaled (58292801106649547/250000000000000000:ℚ) (1192012660468,1195687084277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841)⟩,⟨powerIntervalFromScaled (20285898792306631/50000000000000000:ℚ) (2677209946595,2682320095962), powerIntervalFromScaled (118126094034149547/250000000000000000:ℚ) (3344740594480,3350045561612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21654112569956,21731347634554), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21953482774619,22033179699094)⟩,⟨powerIntervalFromScaled (53760439940069933/100000000000000000:ℚ) (4038797969684,4044100158614), powerIntervalFromScaled (75217099639013953/125000000000000000:ℚ) (4761574805269,4766690160794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18061291291570,18110563824741), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18332851826586,18384129472092)⟩,⟨powerIntervalFromScaled (17832227156209933/100000000000000000:ℚ) (805636322505,808577984518), powerIntervalFromScaled (29603971801488953/125000000000000000:ℚ) (1219448480290,1223167198440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539)⟩,⟨powerIntervalFromScaled (41584040808509933/100000000000000000:ℚ) (2775344296061,2780496911139), powerIntervalFromScaled (60482651782076453/125000000000000000:ℚ) (3462827534340,3468145663795)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21953482774619,22033179699094), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22255070406456,22337266605085)⟩,⟨powerIntervalFromScaled (108509642989558869/200000000000000000:ℚ) (4093169160097,4098463419864), powerIntervalFromScaled (151947550424953077/250000000000000000:ℚ) (4831711770280,4836800129441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18332851826586,18384129472092), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18606598699644,18659916501436)⟩,⟨powerIntervalFromScaled (36097024028898869/200000000000000000:ℚ) (819950568841,822923524780), powerIntervalFromScaled (60013797833728077/250000000000000000:ℚ) (1243770298832,1247527535071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208)⟩,⟨powerIntervalFromScaled (85124630393498869/200000000000000000:ℚ) (2871237613262,2876426869483), powerIntervalFromScaled (123720152103028077/250000000000000000:ℚ) (3578633537441,3583958912750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22255070406456,22337266605085), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22558877836934,22643610905939)⟩,⟨powerIntervalFromScaled (273527702854044659/500000000000000000:ℚ) (4142937837665,4148223923091), powerIntervalFromScaled (38337957527470201/62500000000000000:ℚ) (4897082413911,4902144284876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18606598699644,18659916501436), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18882534450885,18937927645540)⟩,⟨powerIntervalFromScaled (91104117513444659/500000000000000000:ℚ) (831411310216,834409060179), powerIntervalFromScaled (15177437149976451/62500000000000000:ℚ) (1264896606755,1268686740476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937)⟩,⟨powerIntervalFromScaled (217532057558244659/500000000000000000:ℚ) (2964749107162,2969969627632), powerIntervalFromScaled (31597516989957701/62500000000000000:ℚ) (3692009179886,3697336393334)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22558877836934,22643610905939), powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580)⟩,⟨powerIntervalFromScaled (32759255417547453/62500000000000000:ℚ) (3891975843613,3897294111720), powerIntervalFromScaled (5197379149172459/8000000000000000:ℚ) (5325721770135,5330579425001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18882534450885,18937927645540), powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219)⟩,⟨powerIntervalFromScaled (9782109254741203/62500000000000000:ℚ) (665853251421,668468824288), powerIntervalFromScaled (2187420183283659/8000000000000000:ℚ) (1504258649774,1508387673950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811)⟩,⟨powerIntervalFromScaled (26074099432628703/62500000000000000:ℚ) (2788469148257,2793627058049), powerIntervalFromScaled (4417926881357259/8000000000000000:ℚ) (4200430092671,4205705659057)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23796352546819,23891612671153)⟩,⟨powerIntervalFromScaled (529625909305092673/1000000000000000000:ℚ) (3951537424443,3956850119057), powerIntervalFromScaled (659156815598158421/1000000000000000000:ℚ) (5439680886865,5444475679094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219), powerIntervalFromScaled (1179165737/856582400:ℚ) (20008216543334,20072267496365)⟩,⟨powerIntervalFromScaled (156408025186792673/1000000000000000000:ℚ) (665196309501,667810255693), powerIntervalFromScaled (277222298119358421/1000000000000000000:ℚ) (1534853548345,1539021710424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744)⟩,⟨powerIntervalFromScaled (433006777071592673/1000000000000000000:ℚ) (2944290973795,2949505023982), powerIntervalFromScaled (572529284257258421/1000000000000000000:ℚ) (4427756655953,4432979625337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23796352546819,23891612671153), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24428469460337,24529223363312)⟩,⟨powerIntervalFromScaled (106662687543015993/200000000000000000:ℚ) (3991793096149,3997101286947), powerIntervalFromScaled (666859361556872461/1000000000000000000:ℚ) (5532788207965,5537529073600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20008216543334,20072267496365), powerIntervalFromScaled (527069327/377904000:ℚ) (20584255866946,20652852061597)⟩,⟨powerIntervalFromScaled (30899967473315993/200000000000000000:ℚ) (653374439048,655958950970), powerIntervalFromScaled (279222231385372461/1000000000000000000:ℚ) (1551055755954,1555244285367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866)⟩,⟨powerIntervalFromScaled (89483972920775993/200000000000000000:ℚ) (3088549408799,3093804773414), powerIntervalFromScaled (591425802612272461/1000000000000000000:ℚ) (4642855678761,4648013312909)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24428469460337,24529223363312), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25719554167234,25831763209200)⟩,⟨powerIntervalFromScaled (471147699961933433/1000000000000000000:ℚ) (3330720699205,3336023707024), powerIntervalFromScaled (147669023681341847/200000000000000000:ℚ) (6420213309241,6424331512526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20584255866946,20652852061597), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21762829083980,21840955965052)⟩,⟨powerIntervalFromScaled (86726340622833433/1000000000000000000:ℚ) (281073366659,282529847292), powerIntervalFromScaled (67852878798381847/200000000000000000:ℚ) (2061562364857,2066278567022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771)⟩,⟨powerIntervalFromScaled (396363259335033433/1000000000000000000:ℚ) (2587515571968,2592582356607), powerIntervalFromScaled (137295047552761847/200000000000000000:ℚ) (5772139263164,5776731189183)⟩⟩])

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25719554167234,25831763209200), powerIntervalFromScaled (3387186643/2141456000:ℚ) (27046560292000,27170857219540)⟩,⟨powerIntervalFromScaled (92789292790610717/200000000000000000:ℚ) (3256615054484,3261906278391), powerIntervalFromScaled (11664261579009867/15625000000000000:ℚ) (6524226544714,6528259645756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21762829083980,21840955965052), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22976856649764,23065110971668)⟩,⟨powerIntervalFromScaled (13654791125530717/200000000000000000:ℚ) (198173426391,199301094069), powerIntervalFromScaled (5249033066709867/15625000000000000:ℚ) (2032102396389,2036793624798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952)⟩,⟨powerIntervalFromScaled (82507283158670717/200000000000000000:ℚ) (2743190534244,2748329797555), powerIntervalFromScaled (11246619948403617/15625000000000000:ℚ) (6185808350458,6190109346131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (27046560292000,27170857219540), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (224638014599887231/500000000000000000:ℚ) (3107285109436,3112545114287), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22976856649764,23065110971668), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (21152832488087231/500000000000000000:ℚ) (98492339812,99153056538), powerIntervalFromScaled (325171505787364937/1000000000000000000:ℚ) (1937668702672,1942275662946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (211395345331787231/500000000000000000:ℚ) (2843367408678,2848546500506), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T26Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T26Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T26Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T26Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T26Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T26Pack4Fast.wy smallRowParametersB7T26Pack4Fast.wz smallRowParametersB7T26Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7639565273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5249765273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-20081/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7867106273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4915218273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-23713/125000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8091524273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3788604273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-16149/200000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T24Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T25Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB7T26Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
