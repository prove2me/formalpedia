-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_14_15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:00:19.677458+00:00
-- url     : https://prove2.me/submissions/1b534349-8553-4189-9c30-c6196e21b603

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

def smallRowParametersB9T14Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(5851526273129/8000000000000:ℚ),(4556198273129/8000000000000:ℚ),(54197/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (559686231/4282912000:ℚ) (113671616939,116008545853)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (747574441/6424368000:ℚ) (88066933827,89981791536)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (113671616939,116008545853), powerIntervalFromScaled (6508454567/25697472000:ℚ) (487407768951,494147465856)⟩,⟨powerIntervalFromScaled (119422765643890771/250000000000000000:ℚ) (3409093790172,3414325297115), powerIntervalFromScaled (357670008400147427/500000000000000000:ℚ) (6138749073043,6143018851943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (88066933827,89981791536), powerIntervalFromScaled (2978362567/12848736000:ℚ) (401104699037,407011404423)⟩,⟨powerIntervalFromScaled (121601167179715771/250000000000000000:ℚ) (3500050625072,3505290194100), powerIntervalFromScaled (358950242555747427/500000000000000000:ℚ) (6170781354295,6175027619531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770), powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596)⟩,⟨powerIntervalFromScaled (107265091475390771/250000000000000000:ℚ) (2915537158588,2920662047940), powerIntervalFromScaled (343474737518647427/500000000000000000:ℚ) (5787103272023,5791615253444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (487407768951,494147465856), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1161639261182,1173061976697)⟩,⟨powerIntervalFromScaled (303755955569979513/500000000000000000:ℚ) (4838618386888,4843626139545), powerIntervalFromScaled (833521431924196209/1000000000000000000:ℚ) (7670182681116,7673082167457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (401104699037,407011404423), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (313097903839229513/500000000000000000:ℚ) (5056892748863,5061808153847), powerIntervalFromScaled (842151738915596209/1000000000000000000:ℚ) (7786136556473,7788913348440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (270361288582929513/500000000000000000:ℚ) (4083617467563,4088832101412), powerIntervalFromScaled (785250967873996209/1000000000000000000:ℚ) (7031810318084,7035339542088)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1161639261182,1173061976697), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1380274797604,1392755254938)⟩,⟨powerIntervalFromScaled (185319899509566113/250000000000000000:ℚ) (6465663810286,6469682646176), powerIntervalFromScaled (15971689144829247/20000000000000000:ℚ) (7206402302050,7209767190153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1163218805182,1174649797533)⟩,⟨powerIntervalFromScaled (190772535944691113/250000000000000000:ℚ) (6744620343737,6748406388233), powerIntervalFromScaled (16343275107889247/20000000000000000:ℚ) (7451909754398,7455033402025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425)⟩,⟨powerIntervalFromScaled (167580199822391113/250000000000000000:ℚ) (5584184065882,5588822079217), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1380274797604,1392755254938), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1619621250755,1633078426169)⟩,⟨powerIntervalFromScaled (749820984736118721/1000000000000000000:ℚ) (6574467759088,6578397795727), powerIntervalFromScaled (201677177835462687/250000000000000000:ℚ) (7313439177927,7316700329929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1163218805182,1174649797533), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766)⟩,⟨powerIntervalFromScaled (775018848476418721/1000000000000000000:ℚ) (6898742259602,6902392598523), powerIntervalFromScaled (207103577646012687/250000000000000000:ℚ) (7601822524909,7604793178513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425), powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965)⟩,⟨powerIntervalFromScaled (674859975756518721/1000000000000000000:ℚ) (5639349972789,5643954746486), powerIntervalFromScaled (183998414933537687/250000000000000000:ℚ) (6398614982986,6402687244676)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1619621250755,1633078426169), powerIntervalFromScaled (31007339963/68526592000:ℚ) (1747156585658,1761066581224)⟩,⟨powerIntervalFromScaled (153422164854358619/200000000000000000:ℚ) (6796446550234,6800187515249), powerIntervalFromScaled (796841712402920011/1000000000000000000:ℚ) (7183506202709,7186892988149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766), powerIntervalFromScaled (43108678441/102789888000:ℚ) (1478262281437,1491163802044)⟩,⟨powerIntervalFromScaled (158820220437958619/200000000000000000:ℚ) (7147546434819,7150967401574), powerIntervalFromScaled (821936712097420011/1000000000000000000:ℚ) (7515394693090,7518454070033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2514207520961,2530035241684)⟩,⟨powerIntervalFromScaled (138042791645158619/200000000000000000:ℚ) (5827205451415,5831691315117), powerIntervalFromScaled (722090444816720011/1000000000000000000:ℚ) (6223311672875,6227518865702)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (31007339963/68526592000:ℚ) (1747156585658,1761066581224), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1879982115311,1894318580267)⟩,⟨powerIntervalFromScaled (191977026487009051/250000000000000000:ℚ) (6806738204025,6810470150057), powerIntervalFromScaled (797544232267496449/1000000000000000000:ℚ) (7192733127541,7196111101026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43108678441/102789888000:ℚ) (1478262281437,1491163802044), powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427)⟩,⟨powerIntervalFromScaled (199189287658009051/250000000000000000:ℚ) (7182395815307,7185783660059), powerIntervalFromScaled (824433662689596449/1000000000000000000:ℚ) (7548673740076,7551699120706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2514207520961,2530035241684), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687)⟩,⟨powerIntervalFromScaled (172280035251509051/250000000000000000:ℚ) (5813758906435,5818253571522), powerIntervalFromScaled (720839138737196449/1000000000000000000:ℚ) (6207609195909,6211828134743)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1879982115311,1894318580267), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2018133201350,2032867844010)⟩,⟨powerIntervalFromScaled (767566688017240109/1000000000000000000:ℚ) (6802330437329,6806066248775), powerIntervalFromScaled (797110739472577007/1000000000000000000:ℚ) (7187039176642,7190422589992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1711335212353,1725122450208)⟩,⟨powerIntervalFromScaled (798341227397440109/1000000000000000000:ℚ) (7203205388615,7206573340405), powerIntervalFromScaled (825861636457877007/1000000000000000000:ℚ) (7567726302369,7570732125730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103)⟩,⟨powerIntervalFromScaled (686933277607940109/1000000000000000000:ℚ) (5786904513042,5791416622928), powerIntervalFromScaled (718496000670977007/1000000000000000000:ℚ) (6178238932624,6182479689517)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2018133201350,2032867844010), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2161644290251,2176746917566)⟩,⟨powerIntervalFromScaled (191521916981079523/250000000000000000:ℚ) (6783246363821,6786998864197), powerIntervalFromScaled (99442805192465071/125000000000000000:ℚ) (7166451312520,7169854341396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1711335212353,1725122450208), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588)⟩,⟨powerIntervalFromScaled (199713699155529523/250000000000000000:ℚ) (7209956053871,7213317533949), powerIntervalFromScaled (103277780054927571/125000000000000000:ℚ) (7572539996589,7575540867928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103), powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833)⟩,⟨powerIntervalFromScaled (170913831199404523/250000000000000000:ℚ) (5746724765058,5751262644343), powerIntervalFromScaled (89382897648490071/125000000000000000:ℚ) (6135288902459,6139561207116)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2161644290251,2176746917566), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2310548964966,2325987520116)⟩,⟨powerIntervalFromScaled (763472363532978621/1000000000000000000:ℚ) (6749541770406,6753323558441), powerIntervalFromScaled (24776274746677339/31250000000000000:ℚ) (7131028802331,7134465383568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099)⟩,⟨powerIntervalFromScaled (798299534634678621/1000000000000000000:ℚ) (7202657440667,7206025917367), powerIntervalFromScaled (12898708101105857/15625000000000000:ℚ) (7563130905129,7566141451875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3151242412744,3167826891274)⟩,⟨powerIntervalFromScaled (679288426417178621/1000000000000000000:ℚ) (5693333735028,5697905237355), powerIntervalFromScaled (22204469977683589/31250000000000000:ℚ) (6078878229427,6083191318110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2310548964966,2325987520116), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2464879992158,2480620590338)⟩,⟨powerIntervalFromScaled (759722318736884417/1000000000000000000:ℚ) (6701305218333,6705128504438), powerIntervalFromScaled (789007496488662577/1000000000000000000:ℚ) (7080863321816,7084346991162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085)⟩,⟨powerIntervalFromScaled (796677335962184417/1000000000000000000:ℚ) (7181347811834,7184736656159), powerIntervalFromScaled (823748958259462577/1000000000000000000:ℚ) (7539543498347,7542578226831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3151242412744,3167826891274), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393)⟩,⟨powerIntervalFromScaled (673834921331384417/1000000000000000000:ℚ) (5626877338333,5631489694788), powerIntervalFromScaled (704938151710862577/1000000000000000000:ℚ) (6009157398173,6013519863212)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2464879992158,2480620590338), powerIntervalFromScaled (1492320573/2741063680:ℚ) (2624669365539,2640676328065)⟩,⟨powerIntervalFromScaled (75483931066141873/100000000000000000:ℚ) (6638658256610,6642534699680), powerIntervalFromScaled (196011130584852863/250000000000000000:ℚ) (7016079165345,7019622895593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706)⟩,⟨powerIntervalFromScaled (79399032089731873/100000000000000000:ℚ) (7146094054519,7149516396422), powerIntervalFromScaled (205229875081902863/250000000000000000:ℚ) (7501850641355,7504923794259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3499354418399,3516095907299)⟩,⟨powerIntervalFromScaled (66729735273801873/100000000000000000:ℚ) (5547533720816,5552193388822), powerIntervalFromScaled (174562830978152863/250000000000000000:ℚ) (5926308624994,5930728264885)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1492320573/2741063680:ℚ) (2624669365539,2640676328065), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2789948345731,2806184232590)⟩,⟨powerIntervalFromScaled (374412679307606591/500000000000000000:ℚ) (6561755751322,6565696295823), powerIntervalFromScaled (77795410816273903/100000000000000000:ℚ) (6936833565658,6940449605136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836)⟩,⟨powerIntervalFromScaled (395120422395306591/500000000000000000:ℚ) (7096991759958,7100460345268), powerIntervalFromScaled (81703154903743903/100000000000000000:ℚ) (7450153686293,7453279100810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3499354418399,3516095907299), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452)⟩,⟨powerIntervalFromScaled (329839239514506591/500000000000000000:ℚ) (5455513776872,5460226289566), powerIntervalFromScaled (69048560287673903/100000000000000000:ℚ) (5830546350346,5835030020419)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2789948345731,2806184232590), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3137096721284,3153671245688)⟩,⟨powerIntervalFromScaled (181008231059344511/250000000000000000:ℚ) (6247712214604,6251901043079), powerIntervalFromScaled (194870317289965939/250000000000000000:ℚ) (6956677748481,6960275801123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000)⟩,⟨powerIntervalFromScaled (192546030376544511/250000000000000000:ℚ) (6836144831327,6839850885201), powerIntervalFromScaled (205207619432765939/250000000000000000:ℚ) (7500665680745,7503740037245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4059051466375,4075720992763)⟩,⟨powerIntervalFromScaled (157956987382469511/250000000000000000:ℚ) (5123279771734,5128164401037), powerIntervalFromScaled (172596695972865939/250000000000000000:ℚ) (5829330927510,5833815395943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3137096721284,3153671245688), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3506561870938,3523304889875)⟩,⟨powerIntervalFromScaled (44078877270893051/62500000000000000:ℚ) (6013179425461,6017539073276), powerIntervalFromScaled (760566002406515623/1000000000000000000:ℚ) (6712148002200,6715962003164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000), powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898)⟩,⟨powerIntervalFromScaled (47276671514499301/62500000000000000:ℚ) (6659004129377,6662863400546), powerIntervalFromScaled (806668057816115623/1000000000000000000:ℚ) (7312902338140,7316164016019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4059051466375,4075720992763), powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064)⟩,⟨powerIntervalFromScaled (38137861788461801/62500000000000000:ℚ) (4869902949192,4874898312481), powerIntervalFromScaled (668370527897415623/1000000000000000000:ℚ) (5560534132834,5565186158958)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3506561870938,3523304889875), powerIntervalFromScaled (19109803291/25697472000:ℚ) (5212004634384,5227465016036)⟩,⟨powerIntervalFromScaled (275391768367073787/500000000000000000:ℚ) (4194762837624,4199958690459), powerIntervalFromScaled (95676105640732871/125000000000000000:ℚ) (6774493015211,6778253144790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374)⟩,⟨powerIntervalFromScaled (312414116700173787/500000000000000000:ℚ) (5040813920734,5045736593427), powerIntervalFromScaled (102068136347520371/125000000000000000:ℚ) (7443693284836,7446825194497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6257069626229,6270419173140)⟩,⟨powerIntervalFromScaled (223244060511873787/500000000000000000:ℚ) (3089624907573,3094800046029), powerIntervalFromScaled (83789802582370371/125000000000000000:ℚ) (5584155202299,5588793232822)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/25697472000:ℚ) (5212004634384,5227465016036), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (192823586526867907/500000000000000000:ℚ) (2495950015090,2500891018016), powerIntervalFromScaled (303244768280912769/500000000000000000:ℚ) (4826761894242,4831774267142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (340313574787962769/500000000000000000:ℚ) (5709684763245,5714246043933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6257069626229,6270419173140), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (250991518688662769/500000000000000000:ℚ) (3664522324213,3669767976945)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12603106920176,12616428261562)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226362053933276213/500000000000000000:ℚ) (3152680961526,3157870808774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265)⟩,⟨powerIntervalFromScaled (75800598147/2000000000000:ℚ) (85039561103,85619188725), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12603106920176,12616428261562), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (775045764659815623/1000000000000000000:ℚ) (6899091256162,6902741282184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (512913172278115623/1000000000000000000:ℚ) (3781323076391,3786566632786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (867009272317015623/1000000000000000000:ℚ) (8123142669611,8125549040936)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21483716340560,21558864894018)⟩,⟨powerIntervalFromScaled (502644491246094803/1000000000000000000:ℚ) (3671557987738,3676803662671), powerIntervalFromScaled (782768698221096209/1000000000000000000:ℚ) (6999455388229,7003014393273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (34137785149/25697472000:ℚ) (18626249538383,18679225556479)⟩,⟨powerIntervalFromScaled (242414998872494803/1000000000000000000:ℚ) (1269218583100,1272957193779), powerIntervalFromScaled (494804764467196209/1000000000000000000:ℚ) (3588442245423,3593686420854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179)⟩,⟨powerIntervalFromScaled (593901602034094803/1000000000000000000:ℚ) (4681529700508,4686595269830), powerIntervalFromScaled (867446077437196209/1000000000000000000:ℚ) (8129104568064,8131504204738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21483716340560,21558864894018), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23570134159233,23662593217415)⟩,⟨powerIntervalFromScaled (308904871432829513/500000000000000000:ℚ) (4958549350942,4963508059646), powerIntervalFromScaled (230136441650385317/250000000000000000:ℚ) (8863959289302,8865482530233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34137785149/25697472000:ℚ) (18626249538383,18679225556479), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796)⟩,⟨powerIntervalFromScaled (166031531323979513/500000000000000000:ℚ) (2007242410188,2011840539302), powerIntervalFromScaled (151355687409910317/250000000000000000:ℚ) (4814400077071,4819417222956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788)⟩,⟨powerIntervalFromScaled (350900500924229513/500000000000000000:ℚ) (5970243695430,5974633219185), powerIntervalFromScaled (249191131034710317/250000000000000000:ℚ) (9952906213023,9952973159277)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23570134159233,23662593217415), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25762029562501,25873590219429)⟩,⟨powerIntervalFromScaled (732940360751682697/1000000000000000000:ℚ) (6359985761325,6364088350012), powerIntervalFromScaled (529343100218547427/500000000000000000:ℚ) (10864884007457,10866170115691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543)⟩,⟨powerIntervalFromScaled (420376337541082697/1000000000000000000:ℚ) (2829981440346,2835076257275), powerIntervalFromScaled (357532730624247427/500000000000000000:ℚ) (6135317398456,6139589682324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423)⟩,⟨powerIntervalFromScaled (808510732561182697/1000000000000000000:ℚ) (7337247715487,7340485488812), powerIntervalFromScaled (562628976018247427/500000000000000000:ℚ) (11872672701058,11875581154824)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25762029562501,25873590219429), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26897787721355,27019588954528)⟩,⟨powerIntervalFromScaled (4506885117897019/5000000000000000:ℚ) (8596384586170,8598237373754), powerIntervalFromScaled (1079742274931969573/1000000000000000000:ℚ) (11180612814259,11182393369490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543), powerIntervalFromScaled (25230546241/17131648000:ℚ) (23345288659598,23435839946822)⟩,⟨powerIntervalFromScaled (2803426844746519/5000000000000000:ℚ) (4305059346426,4310232413395), powerIntervalFromScaled (721367374161369573/1000000000000000000:ℚ) (6214236436605,6218450424919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842)⟩,⟨powerIntervalFromScaled (4836783070567519/5000000000000000:ℚ) (9528074553831,9528730903508), powerIntervalFromScaled (1141040104163369573/1000000000000000000:ℚ) (12115651608830,12118969916471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26897787721355,27019588954528), powerIntervalFromScaled (6860360593/4282912000:ℚ) (28060219600594,28192730732767)⟩,⟨powerIntervalFromScaled (240376145324165771/250000000000000000:ℚ) (9444230753497,9445000278919), powerIntervalFromScaled (1146251031300965429/1000000000000000000:ℚ) (12196215107665,12199670853358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (23345288659598,23435839946822), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786)⟩,⟨powerIntervalFromScaled (151563668780240771/250000000000000000:ℚ) (4824039491017,4829052918933), powerIntervalFromScaled (772783377002865429/1000000000000000000:ℚ) (6869776353998,6873452575038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012)⟩,⟨powerIntervalFromScaled (255561401989865771/250000000000000000:ℚ) (10325201843103,10325673362503), powerIntervalFromScaled (1201972192725465429/1000000000000000000:ℚ) (13068028296508,13073018960439)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (28060219600594,28192730732767), powerIntervalFromScaled (167798991413/102789888000:ℚ) (29249423294484,29393120638165)⟩,⟨powerIntervalFromScaled (127697780114249653/125000000000000000:ℚ) (10315457323726,10315914499213), powerIntervalFromScaled (151595395394984049/125000000000000000:ℚ) (13239024801958,13244326456653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25395810600191,25504117946192)⟩,⟨powerIntervalFromScaled (81430357034524653/125000000000000000:ℚ) (5356589269214,5361356125139), powerIntervalFromScaled (102982861745321549/125000000000000000:ℚ) (7541062542129,7544095716455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861)⟩,⟨powerIntervalFromScaled (134598368906937153/125000000000000000:ℚ) (11136128440893,11137838551794), powerIntervalFromScaled (157825388691184049/125000000000000000:ℚ) (14037741572362,14044537027557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (29249423294484,29393120638165), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30465495388427,30620862158163)⟩,⟨powerIntervalFromScaled (1081598649496541411/1000000000000000000:ℚ) (11208583816064,11210408795062), powerIntervalFromScaled (1279265750072304101/1000000000000000000:ℚ) (14308012326911,14315328159119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25395810600191,25504117946192), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884)⟩,⟨powerIntervalFromScaled (696237380067241411/1000000000000000000:ℚ) (5901426916863,5905863406910), powerIntervalFromScaled (874591753844404101/1000000000000000000:ℚ) (8226829403460,8229117764943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153)⟩,⟨powerIntervalFromScaled (1130967608330141411/1000000000000000000:ℚ) (11960399795966,11963455414420), powerIntervalFromScaled (1322918168471304101/1000000000000000000:ℚ) (15023642650500,15032371247017)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30465495388427,30620862158163), powerIntervalFromScaled (345048994369/205579776000:ℚ) (31083636868354,31245021690137)⟩,⟨powerIntervalFromScaled (1172720538999974201/1000000000000000000:ℚ) (12608011352361,12612181381289), powerIntervalFromScaled (641321463073020529/500000000000000000:ℚ) (14362986651375,14370409228522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26995437914455,27118130063132)⟩,⟨powerIntervalFromScaled (771803816591674201/1000000000000000000:ℚ) (6857095839114,6860783335992), powerIntervalFromScaled (434976881722770529/500000000000000000:ℚ) (8163358177847,8165719000670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286)⟩,⟨powerIntervalFromScaled (1215952662568274201/1000000000000000000:ℚ) (13289699270749,13295093695250), powerIntervalFromScaled (661543085480470529/500000000000000000:ℚ) (15026417873035,15035152044676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (345048994369/205579776000:ℚ) (31083636868354,31245021690137), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31708531009853,31876057237189)⟩,⟨powerIntervalFromScaled (1203357126457895951/1000000000000000000:ℚ) (13089935433577,13094965762173), powerIntervalFromScaled (328795637523997793/250000000000000000:ℚ) (14896032141300,14904505175983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26995437914455,27118130063132), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300)⟩,⟨powerIntervalFromScaled (794537231067995951/1000000000000000000:ℚ) (7153265131298,7156680679372), powerIntervalFromScaled (223598120501772793/250000000000000000:ℚ) (8499529207129,8501498379589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286), powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229)⟩,⟨powerIntervalFromScaled (1243407419800195951/1000000000000000000:ℚ) (13728388802010,13734597771916), powerIntervalFromScaled (338084849149997793/250000000000000000:ℚ) (15512082624573,15521803611636)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31708531009853,31876057237189), powerIntervalFromScaled (351349668731/205579776000:ℚ) (32340189483966,32513981309616)⟩,⟨powerIntervalFromScaled (38561696138916393/31250000000000000:ℚ) (13577158315773,13583084189018), powerIntervalFromScaled (336927775669925219/250000000000000000:ℚ) (15434922221079,15444484956424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300), powerIntervalFromScaled (54910733537/34263296000:ℚ) (28091411062621,28224212672085)⟩,⟨powerIntervalFromScaled (25536480874847643/31250000000000000:ℚ) (7451958007269,7455081606337), powerIntervalFromScaled (229683559731650219/250000000000000000:ℚ) (8838562508420,8840117527455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383)⟩,⟨powerIntervalFromScaled (19855732268403509/15625000000000000:ℚ) (14169957770361,14177006872785), powerIntervalFromScaled (345376028739100219/250000000000000000:ℚ) (16001055427047,16011791917848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (32340189483966,32513981309616), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32978623876514,33158806327485)⟩,⟨powerIntervalFromScaled (1264570729758990937/1000000000000000000:ℚ) (14069572750405,14076429109330), powerIntervalFromScaled (1380227204270343821/1000000000000000000:ℚ) (15979547774579,15990239143980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (28091411062621,28224212672085), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542)⟩,⟨powerIntervalFromScaled (839692887624490937/1000000000000000000:ℚ) (7753044729389,7755856789092), powerIntervalFromScaled (942977504276043821/1000000000000000000:ℚ) (9180326030971,9181444827088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383), powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889)⟩,⟨powerIntervalFromScaled (1298029542422390937/1000000000000000000:ℚ) (14614284794469,14622199136510), powerIntervalFromScaled (1410578737210743821/1000000000000000000:ℚ) (16493210876965,16504991058955)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32978623876514,33158806327485), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33623845689473,33810544622092)⟩,⟨powerIntervalFromScaled (1295145254150202219/1000000000000000000:ℚ) (14567074198465,14574895679629), powerIntervalFromScaled (1412729504923661673/1000000000000000000:ℚ) (16529802284347,16541660910602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542), powerIntervalFromScaled (167698627981/102789888000:ℚ) (29211123803501,29354457361368)⟩,⟨powerIntervalFromScaled (862112358157102219/1000000000000000000:ℚ) (8056399252934,8058880592444), powerIntervalFromScaled (967120778851261673/1000000000000000000:ℚ) (9524691182412,9525352119491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685)⟩,⟨powerIntervalFromScaled (1325194024095702219/1000000000000000000:ℚ) (15061250974993,15070055184869), powerIntervalFromScaled (1439561706182961673/1000000000000000000:ℚ) (16988425988392,17001277548889)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33623845689473,33810544622092), powerIntervalFromScaled (180400340137/102789888000:ℚ) (34275866342320,34469208437367)⟩,⟨powerIntervalFromScaled (132569664332471549/100000000000000000:ℚ) (15069560676157,15078381611214), powerIntervalFromScaled (1445216683265149447/1000000000000000000:ℚ) (17085581688795,17098645883358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (29211123803501,29354457361368), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158)⟩,⟨powerIntervalFromScaled (88442445472751549/100000000000000000:ℚ) (8361898992098,8364030839585), powerIntervalFromScaled (991162593044249447/1000000000000000000:ℚ) (9871532621223,9871714496126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541)⟩,⟨powerIntervalFromScaled (135225891056271549/100000000000000000:ℚ) (15510739778054,15520458006313), powerIntervalFromScaled (1468451495182549447/1000000000000000000:ℚ) (17486580083040,17500530210052)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (34275866342320,34469208437367), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34934697173343,35134809931266)⟩,⟨powerIntervalFromScaled (1356223715994078687/1000000000000000000:ℚ) (15576932613266,15586787028631), powerIntervalFromScaled (1477687445438865943/1000000000000000000:ℚ) (17646784250839,17661092013155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30354656778126,30508950534629)⟩,⟨powerIntervalFromScaled (906627858440078687/1000000000000000000:ℚ) (8669424608416,8671188600332), powerIntervalFromScaled (1015101505775165943/1000000000000000000:ℚ) (10220410110196,10220728068183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541), powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070)⟩,⟨powerIntervalFromScaled (1379222829007178687/1000000000000000000:ℚ) (15962636927353,15973292848163), powerIntervalFromScaled (1497246606919265943/1000000000000000000:ℚ) (17987554688308,18002630071437)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34934697173343,35134809931266), powerIntervalFromScaled (731052372091/411159552000:ℚ) (35266669927000,35470216083881)⟩,⟨powerIntervalFromScaled (1404504510430670353/1000000000000000000:ℚ) (16390005909569,16401565468161), powerIntervalFromScaled (738213007392665417/500000000000000000:ℚ) (17624876923833,17639135657654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30354656778126,30508950534629), powerIntervalFromScaled (114271108129/68526592000:ℚ) (30644271273659,30801372662826)⟩,⟨powerIntervalFromScaled (946500470908970353/1000000000000000000:ℚ) (9230327400807,9231380841109), powerIntervalFromScaled (504770836339915417/500000000000000000:ℚ) (10139088416334,10139288263115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721)⟩,⟨powerIntervalFromScaled (1423863627951070353/1000000000000000000:ℚ) (16719633688512,16731901126791), powerIntervalFromScaled (747058970034665417/500000000000000000:ℚ) (17932908606405,17947860267380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (731052372091/411159552000:ℚ) (35266669927000,35470216083881), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35600349440917,35807361177107)⟩,⟨powerIntervalFromScaled (1419922590341058111/1000000000000000000:ℚ) (16652363472923,16664485686816), powerIntervalFromScaled (746235745051688249/500000000000000000:ℚ) (17904172171503,17919058866889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114271108129/68526592000:ℚ) (30644271273659,30801372662826), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809)⟩,⟨powerIntervalFromScaled (957682725006958111/1000000000000000000:ℚ) (9389599449726,9390442149342), powerIntervalFromScaled (510633534736788249/500000000000000000:ℚ) (10310828625662,10311278992322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715)⟩,⟨powerIntervalFromScaled (1437432835820458111/1000000000000000000:ℚ) (16951895679797,16964667495704), powerIntervalFromScaled (754138269232088249/500000000000000000:ℚ) (18180620091004,18196134482708)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35600349440917,35807361177107), powerIntervalFromScaled (737353046453/411159552000:ℚ) (35935737110111,36146246707100)⟩,⟨powerIntervalFromScaled (1435334157985293717/1000000000000000000:ℚ) (16915907522316,16928600887211), powerIntervalFromScaled (377127982932194103/250000000000000000:ℚ) (18184747375912,18200271184711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809), powerIntervalFromScaled (345779751757/205579776000:ℚ) (31227986400004,31390784773478)⟩,⟨powerIntervalFromScaled (968837287762093717/1000000000000000000:ℚ) (9549325396562,9549952893856), powerIntervalFromScaled (258241434591644103/250000000000000000:ℚ) (10483072914533,10483778642363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715), powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052)⟩,⟨powerIntervalFromScaled (1450976250738693717/1000000000000000000:ℚ) (17184712090696,17197994055428), powerIntervalFromScaled (380602609380994103/250000000000000000:ℚ) (18428955922367,18445039308521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (737353046453/411159552000:ℚ) (35935737110111,36146246707100), powerIntervalFromScaled (370251691817/205579776000:ℚ) (36272834324757,36486874164890)⟩,⟨powerIntervalFromScaled (72536953662835491/50000000000000000:ℚ) (17180626389770,17193899362823), powerIntervalFromScaled (1524547188797750117/1000000000000000000:ℚ) (18466590645321,18482760680495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (31227986400004,31390784773478), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208)⟩,⟨powerIntervalFromScaled (48998200112300491/50000000000000000:ℚ) (9709491371399,9709899256001), powerIntervalFromScaled (1044637510429550117/1000000000000000000:ℚ) (10655807123735,10656773000873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052), powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715)⟩,⟨powerIntervalFromScaled (73224685468250491/50000000000000000:ℚ) (17418069348707,17431867173912), powerIntervalFromScaled (1536519461580250117/1000000000000000000:ℚ) (18677902117903,18694560700847)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (36272834324757,36486874164890), powerIntervalFromScaled (49576914721/27410636800:ℚ) (36611642470228,36829245036419)⟩,⟨powerIntervalFromScaled (36653429935738139/25000000000000000:ℚ) (17446508529826,17460369529648), powerIntervalFromScaled (1540577111931134767/1000000000000000000:ℚ) (18749690208359,18766515543955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31817691197383,31986296099887)⟩,⟨powerIntervalFromScaled (24776567824200639/25000000000000000:ℚ) (9870083665472,9870267578193), powerIntervalFromScaled (1056282218277934767/1000000000000000000:ℚ) (10829017251197,10830248012688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701)⟩,⟨powerIntervalFromScaled (36949626246123139/25000000000000000:ℚ) (17651954000629,17666273338495), powerIntervalFromScaled (1550603436559334767/1000000000000000000:ℚ) (18927444813037,18944684733805)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (36611642470228,36829245036419), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36952162927130,37173360802580)⟩,⟨powerIntervalFromScaled (370382098284058271/250000000000000000:ℚ) (17713542516536,17727999923187), powerIntervalFromScaled (778300776604313441/500000000000000000:ℚ) (19034034411089,19051524082222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31817691197383,31986296099887), powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948)⟩,⟨powerIntervalFromScaled (250533316462933271/250000000000000000:ℚ) (10031044359692,10031088726941), powerIntervalFromScaled (533949848022713441/500000000000000000:ℚ) (11002689447948,11004189775814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701), powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047)⟩,⟨powerIntervalFromScaled (372862527946458271/250000000000000000:ℚ) (17886352710162,17901199153517), powerIntervalFromScaled (782331094977663441/500000000000000000:ℚ) (19177570258870,19195397597265)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36952162927130,37173360802580), powerIntervalFromScaled (749954395177/411159552000:ℚ) (37294397071342,37519222939255)⟩,⟨powerIntervalFromScaled (748456262171565417/500000000000000000:ℚ) (17981717040527,17996779195516), powerIntervalFromScaled (1572620366143375177/1000000000000000000:ℚ) (19319611714180,19337774717011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32413395395312,32587917071403)⟩,⟨powerIntervalFromScaled (506587754105365417/500000000000000000:ℚ) (10192216252541,10192493156823), powerIntervalFromScaled (1079489779358175177/1000000000000000000:ℚ) (11176810014250,11178584537561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863)⟩,⟨powerIntervalFromScaled (752444368115915417/500000000000000000:ℚ) (18121252255573,18136631337980), powerIntervalFromScaled (1578695550804175177/1000000000000000000:ℚ) (19428264819913,19446685594587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (37294397071342,37519222939255), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37638346274049,37866832917355)⟩,⟨powerIntervalFromScaled (756144728164475261/500000000000000000:ℚ) (18251020906210,18266696112497), powerIntervalFromScaled (1588633405658126619/1000000000000000000:ℚ) (19606410690196,19625255981917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32413395395312,32587917071403), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876)⟩,⟨powerIntervalFromScaled (512094644362975261/500000000000000000:ℚ) (10353770057671,10354283705126), powerIntervalFromScaled (1091052305310226619/1000000000000000000:ℚ) (11351365395894,11353418690841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353)⟩,⟨powerIntervalFromScaled (759150382820675261/500000000000000000:ℚ) (18356639527465,18372556723325), powerIntervalFromScaled (1592703349657926619/1000000000000000000:ℚ) (19679514971893,19698535140428)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37638346274049,37866832917355), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37984011901775,38216192202856)⟩,⟨powerIntervalFromScaled (47739345489430287/31250000000000000:ℚ) (18521443029056,18537739551054), powerIntervalFromScaled (320928105612171943/200000000000000000:ℚ) (19894420020965,19913956519783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876), powerIntervalFromScaled (354679033867/205579776000:ℚ) (33015108656498,33195658046640)⟩,⟨powerIntervalFromScaled (16174600897232331/15625000000000000:ℚ) (10515692721178,10516447267109), powerIntervalFromScaled (220517422487851943/200000000000000000:ℚ) (11526342180646,11528678770618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353), powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849)⟩,⟨powerIntervalFromScaled (11966297217683353/7812500000000000:ℚ) (18592501526600,18608962251248), powerIntervalFromScaled (321337083712031943/200000000000000000:ℚ) (19931307299643,19950932758630)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37984011901775,38216192202856), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (771510595088637231/500000000000000000:ℚ) (18792972432984,18809898496564), powerIntervalFromScaled (1620641591021883797/1000000000000000000:ℚ) (20183628495049,20203865080173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (33015108656498,33195658046640), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (523065432824787231/500000000000000000:ℚ) (10677971330741,10678970879708), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (772522208057437231/500000000000000000:ℚ) (18828825361785,18845834971597), powerIntervalFromScaled (1620641591021883797/1000000000000000000:ℚ) (20183628495049,20203865080173)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T14Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T14Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (4253796047/12848736000:ℚ) (878649702736,888416475525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (878649702736,888416475525), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1637484012722,1651007290218)⟩,⟨powerIntervalFromScaled (90501270034840771/250000000000000000:ℚ) (2276221453588,2281026979638), powerIntervalFromScaled (319421104110297427/500000000000000000:ℚ) (5206336487919,5211180890354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689), powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523)⟩,⟨powerIntervalFromScaled (94790572702215771/250000000000000000:ℚ) (2435049814662,2439956140005), powerIntervalFromScaled (323491679194447427/500000000000000000:ℚ) (5303260150118,5308055225543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770), powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596)⟩,⟨powerIntervalFromScaled (107265091475390771/250000000000000000:ℚ) (2915537158588,2920662047940), powerIntervalFromScaled (343474737518647427/500000000000000000:ℚ) (5787103272023,5791615253444)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1637484012722,1651007290218), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2114494604649,2129481267992)⟩,⟨powerIntervalFromScaled (255934991005229513/500000000000000000:ℚ) (3770125907171,3775369889874), powerIntervalFromScaled (161479510896960317/250000000000000000:ℚ) (5290545307003,5295346998114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1885539300355,1899892653609)⟩,⟨powerIntervalFromScaled (267414421724379513/500000000000000000:ℚ) (4018944411956,4024167997909), powerIntervalFromScaled (165752054789510317/250000000000000000:ℚ) (5495670659060,5500360380340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557)⟩,⟨powerIntervalFromScaled (293700487876979513/500000000000000000:ℚ) (4607076010568,4612166375118), powerIntervalFromScaled (178163800978685317/250000000000000000:ℚ) (6105217386704,6109511524937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2114494604649,2129481267992), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401)⟩,⟨powerIntervalFromScaled (540357316012894803/1000000000000000000:ℚ) (4079599988603,4084815221305), powerIntervalFromScaled (670812748354396209/1000000000000000000:ℚ) (5590154645456,5594789098596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1885539300355,1899892653609), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (570028823769394803/1000000000000000000:ℚ) (4409955180785,4415102840866), powerIntervalFromScaled (693708278783796209/1000000000000000000:ℚ) (5870227108923,5874684516637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (623735845609194803/1000000000000000000:ℚ) (5027982049703,5032910470067), powerIntervalFromScaled (746084821626996209/1000000000000000000:ℚ) (6526804842031,6530774096347)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2956415169597,2972836562886)⟩,⟨powerIntervalFromScaled (145817866810866113/250000000000000000:ℚ) (4559974251113,4565079418512), powerIntervalFromScaled (12977602143187247/20000000000000000:ℚ) (5325922066767,5330705243343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777)⟩,⟨powerIntervalFromScaled (154161811613591113/250000000000000000:ℚ) (4944964608771,4949929082125), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425)⟩,⟨powerIntervalFromScaled (167580199822391113/250000000000000000:ℚ) (5584184065882,5588822079217), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2956415169597,2972836562886), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3111764817770,3128320790578)⟩,⟨powerIntervalFromScaled (600296748295218721/1000000000000000000:ℚ) (4755139332995,4760178729950), powerIntervalFromScaled (317205484648851351/500000000000000000:ℚ) (5153816915024,5158686975556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777), powerIntervalFromScaled (9540977249/17131648000:ℚ) (2758964923959,2775161372607)⟩,⟨powerIntervalFromScaled (635612690092318721/1000000000000000000:ℚ) (5168043352616,5172906537863), powerIntervalFromScaled (333872530939201351/500000000000000000:ℚ) (5552956096328,5557612582229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2224882222138,2240133042627)⟩,⟨powerIntervalFromScaled (689115523090318721/1000000000000000000:ℚ) (5813702157988,5818196860126), powerIntervalFromScaled (360654977444651351/500000000000000000:ℚ) (6213515947140,6217730474144)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3111764817770,3128320790578), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3271463828557,3288121375674)⟩,⟨powerIntervalFromScaled (74958708358272609/125000000000000000:ℚ) (4747905572032,4752947613321), powerIntervalFromScaled (158389927331312687/250000000000000000:ℚ) (5143746810342,5148621703710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9540977249/17131648000:ℚ) (2758964923959,2775161372607), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982)⟩,⟨powerIntervalFromScaled (79623104429422609/125000000000000000:ℚ) (5184302365975,5189157625354), powerIntervalFromScaled (167209924676587687/250000000000000000:ℚ) (5566220650060,5570869319930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2224882222138,2240133042627), powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965)⟩,⟨powerIntervalFromScaled (86276619104635109/125000000000000000:ℚ) (5827193087471,5831678959286), powerIntervalFromScaled (180561992222112687/250000000000000000:ℚ) (6225289303049,6229495012537)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3271463828557,3288121375674), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3435532037030,3452257016386)⟩,⟨powerIntervalFromScaled (119598356151118619/200000000000000000:ℚ) (4728567134822,4733616168217), powerIntervalFromScaled (631657454622720011/1000000000000000000:ℚ) (5121266138086,5126151718967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3042019619884,3058519645110)⟩,⟨powerIntervalFromScaled (127473103576638619/200000000000000000:ℚ) (5188816036955,5193669083142), powerIntervalFromScaled (668943061913420011/1000000000000000000:ℚ) (5567473693832,5572121623028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2514207520961,2530035241684)⟩,⟨powerIntervalFromScaled (138042791645158619/200000000000000000:ℚ) (5827205451415,5831691315117), powerIntervalFromScaled (722090444816720011/1000000000000000000:ℚ) (6223311672875,6227518865702)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3435532037030,3452257016386), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3603988924452,3620746073267)⟩,⟨powerIntervalFromScaled (148816339162009051/250000000000000000:ℚ) (4697196620184,4702256756265), powerIntervalFromScaled (628706687130296449/1000000000000000000:ℚ) (5086455383040,5091357235726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3042019619884,3058519645110), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454)⟩,⟨powerIntervalFromScaled (159189319082334051/250000000000000000:ℚ) (5181604834063,5186461413454), powerIntervalFromScaled (668057928844896449/1000000000000000000:ℚ) (5556746332620,5561400589756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2514207520961,2530035241684), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687)⟩,⟨powerIntervalFromScaled (172280035251509051/250000000000000000:ℚ) (5813758906435,5818253571522), powerIntervalFromScaled (720839138737196449/1000000000000000000:ℚ) (6207609195909,6211828134743)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3603988924452,3620746073267), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3776853632170,3793606582536)⟩,⟨powerIntervalFromScaled (591492814164640109/1000000000000000000:ℚ) (4653897480911,4658972450831), powerIntervalFromScaled (624710058558477007/1000000000000000000:ℚ) (5039425270522,5044348567469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791)⟩,⟨powerIntervalFromScaled (635162797439140109/1000000000000000000:ℚ) (5162715909008,5167581675418), powerIntervalFromScaled (666187240950177007/1000000000000000000:ℚ) (5534095901470,5538763422873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103)⟩,⟨powerIntervalFromScaled (686933277607940109/1000000000000000000:ℚ) (5786904513042,5791416622928), powerIntervalFromScaled (718496000670977007/1000000000000000000:ℚ) (6178238932624,6182479689517)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3776853632170,3793606582536), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3954144974678,3970856268615)⟩,⟨powerIntervalFromScaled (146669183204854523/250000000000000000:ℚ) (4598804225302,4603897239313), powerIntervalFromScaled (77458799807215071/125000000000000000:ℚ) (4980316963780,4985266324995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617)⟩,⟨powerIntervalFromScaled (158146230704804523/250000000000000000:ℚ) (5132223016432,5137103405833), powerIntervalFromScaled (82916764011277571/125000000000000000:ℚ) (5499605906338,5504293371600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2822925804868,2839201948103), powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833)⟩,⟨powerIntervalFromScaled (170913831199404523/250000000000000000:ℚ) (5746724765058,5751262644343), powerIntervalFromScaled (89382897648490071/125000000000000000:ℚ) (6135288902459,6139561207116)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3954144974678,3970856268615), powerIntervalFromScaled (137623675727/205579776000:ℚ) (4135881451911,4152512555919)⟩,⟨powerIntervalFromScaled (580819859952678621/1000000000000000000:ℚ) (4532082752571,4537196359288), powerIntervalFromScaled (4793677526960741/7812500000000000:ℚ) (4909302384036,4914281737254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944)⟩,⟨powerIntervalFromScaled (629026657150178621/1000000000000000000:ℚ) (5090226530125,5095126636387), powerIntervalFromScaled (20609432437264839/31250000000000000:ℚ) (5453386054495,5458099763082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3151242412744,3167826891274)⟩,⟨powerIntervalFromScaled (679288426417178621/1000000000000000000:ℚ) (5693333735028,5697905237355), powerIntervalFromScaled (22204469977683589/31250000000000000:ℚ) (6078878229427,6083191318110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (137623675727/205579776000:ℚ) (4135881451911,4152512555919), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4322081260836,4338592579970)⟩,⟨powerIntervalFromScaled (573925119773684417/1000000000000000000:ℚ) (4453930829026,4459066775398), powerIntervalFromScaled (606474247794162577/1000000000000000000:ℚ) (4826584659396,4831597101047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539)⟩,⟨powerIntervalFromScaled (624491177416784417/1000000000000000000:ℚ) (5036853556458,5041778008053), powerIntervalFromScaled (654693907019762577/1000000000000000000:ℚ) (5395572375464,5400318124378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3151242412744,3167826891274), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393)⟩,⟨powerIntervalFromScaled (673834921331384417/1000000000000000000:ℚ) (5626877338333,5631489694788), powerIntervalFromScaled (704938151710862577/1000000000000000000:ℚ) (6009157398173,6013519863212)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4322081260836,4338592579970), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4707942211858,4724090998323)⟩,⟨powerIntervalFromScaled (54649784363561873/100000000000000000:ℚ) (4147303596118,4152507988306), powerIntervalFromScaled (60821291863303903/100000000000000000:ℚ) (4846753248650,4851757807367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539), powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285)⟩,⟨powerIntervalFromScaled (60196537123941873/100000000000000000:ℚ) (4774404706094,4779436984109), powerIntervalFromScaled (65880253562303903/100000000000000000:ℚ) (5444965190946,5449683620903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452)⟩,⟨powerIntervalFromScaled (64914164062271873/100000000000000000:ℚ) (5329049183835,5333830707693), powerIntervalFromScaled (70813984707403903/100000000000000000:ℚ) (6048953348057,6053287769809)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4707942211858,4724090998323), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5533993572176,5548896911747)⟩,⟨powerIntervalFromScaled (121127589407869511/250000000000000000:ℚ) (3480213083085,3485451184064), powerIntervalFromScaled (603481453349115623/1000000000000000000:ℚ) (4791930050085,4796955755945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (137629829691294511/250000000000000000:ℚ) (4191832026662,4197028429089), powerIntervalFromScaled (658996279419115623/1000000000000000000:ℚ) (5447297807620,5452014931593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452), powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064)⟩,⟨powerIntervalFromScaled (148003328024944511/250000000000000000:ℚ) (4659863987831,4664936947655), powerIntervalFromScaled (706186354693415623/1000000000000000000:ℚ) (6024662328687,6029013912245)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5533993572176,5548896911747), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (287145321391312769/500000000000000000:ℚ) (4458063327106,4463198140824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (320202100728662769/500000000000000000:ℚ) (5224889165996,5229724323896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (340971694219762769/500000000000000000:ℚ) (5725775494489,5730326651163)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14834371405554,14861108298916)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (896052074729/2500000000000:ℚ) (2243467772016,2248250580816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14834371405554,14861108298916), powerIntervalFromScaled (15788353/12092928:ℚ) (17931381068961,17979259206512)⟩,⟨powerIntervalFromScaled (224128256099978621/1000000000000000000:ℚ) (1132191063078,1135710913834), powerIntervalFromScaled (616821595186115623/1000000000000000000:ℚ) (4947001274633,4951964887117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15648125617991,15680152408761)⟩,⟨powerIntervalFromScaled (36820019424378621/1000000000000000000:ℚ) (81531954784,82092601637), powerIntervalFromScaled (386910915411015623/1000000000000000000:ℚ) (2507872737965,2512820280270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766)⟩,⟨powerIntervalFromScaled (110095980630478621/1000000000000000000:ℚ) (401998273076,403843445631), powerIntervalFromScaled (510190059311515623/1000000000000000000:ℚ) (3752116213476,3757360782398)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17931381068961,17979259206512), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385)⟩,⟨powerIntervalFromScaled (104578307607041113/250000000000000000:ℚ) (2809773300492,2814860480172), powerIntervalFromScaled (110545254264152571/125000000000000000:ℚ) (8361039361664,8363172215133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15648125617991,15680152408761), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (47496921332791113/250000000000000000:ℚ) (889971999164,893045084212), powerIntervalFromScaled (76057735823752571/125000000000000000:ℚ) (4849643435206,4854646854483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (78108621755766113/250000000000000000:ℚ) (1836772199407,1841212652003), powerIntervalFromScaled (98761169932102571/125000000000000000:ℚ) (7095010173727,7098480615119)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23181072759295,23270237001885)⟩,⟨powerIntervalFromScaled (687430812291494803/1000000000000000000:ℚ) (5793010747705,5797518906497), powerIntervalFromScaled (953905909007796209/1000000000000000000:ℚ) (9335709681227,9336624118671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880)⟩,⟨powerIntervalFromScaled (413650482429994803/1000000000000000000:ℚ) (2764269327900,2769338549505), powerIntervalFromScaled (653290506407296209/1000000000000000000:ℚ) (5378733434579,5383488350148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179)⟩,⟨powerIntervalFromScaled (593901602034094803/1000000000000000000:ℚ) (4681529700508,4686595269830), powerIntervalFromScaled (867446077437196209/1000000000000000000:ℚ) (8129104568064,8131504204738)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23181072759295,23270237001885), powerIntervalFromScaled (153678623413/102789888000:ℚ) (24127488687199,24224719183771)⟩,⟨powerIntervalFromScaled (830351650089813803/1000000000000000000:ℚ) (7627731734196,7630675517219), powerIntervalFromScaled (244189590809285317/250000000000000000:ℚ) (9663261479746,9663733141510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880), powerIntervalFromScaled (36074805763/25697472000:ℚ) (21019229096052,21090647820789)⟩,⟨powerIntervalFromScaled (532157734100513803/1000000000000000000:ℚ) (3989740604614,3994967748455), powerIntervalFromScaled (165837806734735317/250000000000000000:ℚ) (5499812597273,5504499943932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179), powerIntervalFromScaled (296642737/201548800:ℚ) (23313054078475,23403332676523)⟩,⟨powerIntervalFromScaled (744607267199113803/1000000000000000000:ℚ) (6507985432302,6511970035216), powerIntervalFromScaled (223654928128085317/250000000000000000:ℚ) (8502674818907,8504640236070)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (24127488687199,24224719183771), powerIntervalFromScaled (39115285243/25697472000:ℚ) (25094518045671,25200167080940)⟩,⟨powerIntervalFromScaled (441093488764779513/500000000000000000:ℚ) (8331102707325,8333270515597), powerIntervalFromScaled (41365328374999339/40000000000000000:ℚ) (10500310943657,10501042451506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (21019229096052,21090647820789), powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174)⟩,⟨powerIntervalFromScaled (285680509207429513/500000000000000000:ℚ) (4424975638974,4430119368018), powerIntervalFromScaled (28305738687935339/40000000000000000:ℚ) (6042778128282,6047116926067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (23313054078475,23403332676523), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788)⟩,⟨powerIntervalFromScaled (400371758328579513/500000000000000000:ℚ) (7234799577357,7238137163085), powerIntervalFromScaled (38263783222391339/40000000000000000:ℚ) (9374063212935,9374926639587)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (25094518045671,25200167080940), powerIntervalFromScaled (159243658531/102789888000:ℚ) (26082231236783,26196656074064)⟩,⟨powerIntervalFromScaled (466729460565361281/500000000000000000:ℚ) (9045655747494,9046948634981), powerIntervalFromScaled (545496392950297427/500000000000000000:ℚ) (11350464689885,11352516536472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058)⟩,⟨powerIntervalFromScaled (304858026288061281/500000000000000000:ℚ) (4864210842674,4869208481519), powerIntervalFromScaled (375564242549997427/500000000000000000:ℚ) (6591173440960,6595089615326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25362066670776,25470075470931)⟩,⟨powerIntervalFromScaled (428295452148211281/500000000000000000:ℚ) (7981350948776,7983915644444), powerIntervalFromScaled (509167362793647427/500000000000000000:ℚ) (10267794518960,10268181724649)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (26082231236783,26196656074064), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26583865993986,26702814245925)⟩,⟨powerIntervalFromScaled (1008522792987008739/1000000000000000000:ℚ) (10124207652734,10124385987435), powerIntervalFromScaled (109617288193128327/100000000000000000:ℚ) (11428938522596,11431116939624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058), powerIntervalFromScaled (25132623737/17131648000:ℚ) (23147320471115,23236200288435)⟩,⟨powerIntervalFromScaled (671577143282508739/1000000000000000000:ℚ) (5599435753498,5604064654385), powerIntervalFromScaled (74951148618228327/100000000000000000:ℚ) (6570515301035,6574448608564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25362066670776,25470075470931), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25888999556681,26001693769672)⟩,⟨powerIntervalFromScaled (936506336386308739/1000000000000000000:ℚ) (9088703099528,9089940646944), powerIntervalFromScaled (102606083430598327/100000000000000000:ℚ) (10381301328563,10381855681536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26583865993986,26702814245925), powerIntervalFromScaled (16202617609/10278988800:ℚ) (27090697655559,27214260478769)⟩,⟨powerIntervalFromScaled (1034313544226982697/1000000000000000000:ℚ) (10502974426180,10503709920961), powerIntervalFromScaled (1123599094356732937/1000000000000000000:ℚ) (11847222732035,11850088665835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (23147320471115,23236200288435), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887)⟩,⟨powerIntervalFromScaled (690658991939882697/1000000000000000000:ℚ) (5832679138842,5837161407104), powerIntervalFromScaled (770067217368532937/1000000000000000000:ℚ) (6834633435933,6838340824968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25888999556681,26001693769672), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423)⟩,⟨powerIntervalFromScaled (964826900496482697/1000000000000000000:ℚ) (9491802097038,9492507538136), powerIntervalFromScaled (1056103820022132937/1000000000000000000:ℚ) (10826357075588,10827583738862)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (27090697655559,27214260478769), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27602734743718,27731003901096)⟩,⟨powerIntervalFromScaled (211991159235581309/200000000000000000:ℚ) (10883840977382,10885156406903), powerIntervalFromScaled (1150883769588769573/1000000000000000000:ℚ) (12267979472994,12271558286524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887), powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663)⟩,⟨powerIntervalFromScaled (141904100610581309/200000000000000000:ℚ) (6066139809065,6070462004507), powerIntervalFromScaled (790407894345469573/1000000000000000000:ℚ) (7099177143549,7102643680973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26960554829247,27082928533507)⟩,⟨powerIntervalFromScaled (198613715481241309/200000000000000000:ℚ) (9899195421801,9899338333614), powerIntervalFromScaled (1086076232829869573/1000000000000000000:ℚ) (11276139779749,11278072462623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27602734743718,27731003901096), powerIntervalFromScaled (164808693649/102789888000:ℚ) (28119985721608,28253053578910)⟩,⟨powerIntervalFromScaled (5427237708505519/5000000000000000:ℚ) (11266646689165,11268564202278), powerIntervalFromScaled (1178024720531504853/1000000000000000000:ℚ) (12691042984154,12695359385693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742)⟩,⟨powerIntervalFromScaled (3640797739511019/5000000000000000:ℚ) (6299648192453,6303797481734), powerIntervalFromScaled (810531200214704853/1000000000000000000:ℚ) (7363971223381,7367182624710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26960554829247,27082928533507), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842)⟩,⟨powerIntervalFromScaled (5106147751270019/5000000000000000:ℚ) (10310277650898,10310727207270), powerIntervalFromScaled (1115976087324704853/1000000000000000000:ℚ) (11730491304525,11733163215673)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (28119985721608,28253053578910), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28642458994212,28780418516674)⟩,⟨powerIntervalFromScaled (138848352346571023/125000000000000000:ℚ) (11651234755782,11653775877685), powerIntervalFromScaled (1205019809691665429/1000000000000000000:ℚ) (13116251205161,13121329249904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639)⟩,⟨powerIntervalFromScaled (93321755468958523/125000000000000000:ℚ) (6533039750532,6537003902779), powerIntervalFromScaled (830434868588165429/1000000000000000000:ℚ) (7628845284236,7631787909579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842), powerIntervalFromScaled (10975781269/6852659200:ℚ) (28055765214528,28188234877296)⟩,⟨powerIntervalFromScaled (131163505676258523/125000000000000000:ℚ) (10725174517573,10726245996496), powerIntervalFromScaled (1145801445753865429/1000000000000000000:ℚ) (12189257719135,12192701565724)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28642458994212,28780418516674), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28905656601904,29046097005336)⟩,⟨powerIntervalFromScaled (143698459374086287/125000000000000000:ℚ) (12247888804920,12251433104577), powerIntervalFromScaled (1205165881768326843/1000000000000000000:ℚ) (13118563919562,13123646161363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639), powerIntervalFromScaled (10442840657/6852659200:ℚ) (25158303003509,25264513431093)⟩,⟨powerIntervalFromScaled (97297239793023787/125000000000000000:ℚ) (6942338843705,6945949901270), powerIntervalFromScaled (827007524344026843/1000000000000000000:ℚ) (7583026052610,7586016121489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (28055765214528,28188234877296), powerIntervalFromScaled (66151330351/41115955200:ℚ) (28333273542116,28468332952691)⟩,⟨powerIntervalFromScaled (136364787128036287/125000000000000000:ℚ) (11349337482711,11351387516861), powerIntervalFromScaled (1147389476503826843/1000000000000000000:ℚ) (12213838226405,12217324137994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28905656601904,29046097005336), powerIntervalFromScaled (20948901401/12848736000:ℚ) (29170162909236,29313107658247)⟩,⟨powerIntervalFromScaled (290572867337890771/250000000000000000:ℚ) (12445252418712,12449137800076), powerIntervalFromScaled (304600000150838597/250000000000000000:ℚ) (13328623344258,13334089214733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (25158303003509,25264513431093), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199)⟩,⟨powerIntervalFromScaled (196889027378015771/250000000000000000:ℚ) (7061898342293,7065399681625), powerIntervalFromScaled (209162433749638597/250000000000000000:ℚ) (7712150466372,7715005831453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (28333273542116,28468332952691), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012)⟩,⟨powerIntervalFromScaled (276263290843190771/250000000000000000:ℚ) (11563859219280,11566257047219), powerIntervalFromScaled (290520867369963597/250000000000000000:ℚ) (12442013042720,12445892789519)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (29170162909236,29313107658247), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29435978950865,29581451584070)⟩,⟨powerIntervalFromScaled (1174956300744481173/1000000000000000000:ℚ) (12642989189189,12647220783935), powerIntervalFromScaled (153949532218796549/125000000000000000:ℚ) (13539117045012,13544972084732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991)⟩,⟨powerIntervalFromScaled (796677243046781173/1000000000000000000:ℚ) (7181346591840,7184735437329), powerIntervalFromScaled (105779447030309049/125000000000000000:ℚ) (7841195364925,7843913034549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012), powerIntervalFromScaled (889928211/548212736:ℚ) (28892745963023,29033064413279)⟩,⟨powerIntervalFromScaled (1119166680221781173/1000000000000000000:ℚ) (11779305030720,11782057875528), powerIntervalFromScaled (147094692583909049/125000000000000000:ℚ) (12671191075726,12675472410429)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29435978950865,29581451584070), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29703105757974,29851129887789)⟩,⟨powerIntervalFromScaled (1187581937913943383/1000000000000000000:ℚ) (12841080730348,12845663592429), powerIntervalFromScaled (49790176192501781/40000000000000000:ℚ) (13750026102074,13756275771402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368)⟩,⟨powerIntervalFromScaled (805741072942843383/1000000000000000000:ℚ) (7300664628431,7303938278880), powerIntervalFromScaled (34230591354817781/40000000000000000:ℚ) (7970141165314,7972718225700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28892745963023,29033064413279), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693)⟩,⟨powerIntervalFromScaled (1133258639129743383/1000000000000000000:ℚ) (11995657463787,11998772487456), powerIntervalFromScaled (47656458640117781/40000000000000000:ℚ) (12901354524359,12906045137313)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29703105757974,29851129887789), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29971544358297,30122143670744)⟩,⟨powerIntervalFromScaled (1200168152038525761/1000000000000000000:ℚ) (13039508852035,13044447957849), powerIntervalFromScaled (1257874196007314823/1000000000000000000:ℚ) (13961331789039,13967981468273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368), powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119)⟩,⟨powerIntervalFromScaled (814747355682225761/1000000000000000000:ℚ) (7419833741875,7422989570163), powerIntervalFromScaled (865237096344814823/1000000000000000000:ℚ) (8098968533848,8101402148772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693), powerIntervalFromScaled (67337901299/41115955200:ℚ) (29458167800934,29603851949665)⟩,⟨powerIntervalFromScaled (1147328833983025761/1000000000000000000:ℚ) (12212899280381,12216383583836), powerIntervalFromScaled (1206045023899414823/1000000000000000000:ℚ) (13132485798231,13137593317432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29971544358297,30122143670744), powerIntervalFromScaled (170373728767/102789888000:ℚ) (30241295776151,30394494030652)⟩,⟨powerIntervalFromScaled (151589339585537153/125000000000000000:ℚ) (13238255555436,13243555804005), powerIntervalFromScaled (635477694056625439/500000000000000000:ℚ) (14173015568464,14180070557984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946)⟩,⟨powerIntervalFromScaled (102961981273137153/125000000000000000:ℚ) (7538835469580,7541870922311), powerIntervalFromScaled (437326127371325439/500000000000000000:ℚ) (8227658380235,8229945790702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (29458167800934,29603851949665), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861)⟩,⟨powerIntervalFromScaled (145172132618499653/125000000000000000:ℚ) (12431013451350,12434874074481), powerIntervalFromScaled (610328997617075439/500000000000000000:ℚ) (13364567511688,13370099502783)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (30241295776151,30394494030652), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30512361032453,30668182061635)⟩,⟨powerIntervalFromScaled (122522140775828843/100000000000000000:ℚ) (13437303028756,13442969241907), powerIntervalFromScaled (1283997740419504101/1000000000000000000:ℚ) (14385059087670,14392524608092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483)⟩,⟨powerIntervalFromScaled (83258631776208843/100000000000000000:ℚ) (7657651590716,7660564187862), powerIntervalFromScaled (884010002704304101/1000000000000000000:ℚ) (8356191851973,8358330375884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861), powerIntervalFromScaled (67931186773/41115955200:ℚ) (30029549067879,30180706290238)⟩,⟨powerIntervalFromScaled (117540311842518843/100000000000000000:ℚ) (12649983150582,12654227072272), powerIntervalFromScaled (1235250163279804101/1000000000000000000:ℚ) (13597582478118,13603546444411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30512361032453,30668182061635), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30784741144751,30943208854247)⟩,⟨powerIntervalFromScaled (154711000432769023/125000000000000000:ℚ) (13636633643051,13642670565600), powerIntervalFromScaled (51880040587051907/40000000000000000:ℚ) (14597444174696,14605325367027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325)⟩,⟨powerIntervalFromScaled (105177315258644023/125000000000000000:ℚ) (7776264120650,7779051455194), powerIntervalFromScaled (35732403455363907/40000000000000000:ℚ) (8484550329012,8486537360826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (30029549067879,30180706290238), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080)⟩,⟨powerIntervalFromScaled (148675850875594023/125000000000000000:ℚ) (12869791749349,12874425887514), powerIntervalFromScaled (49992852546383907/40000000000000000:ℚ) (13831513704503,13837917086965)⟩⟩])

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30784741144751,30943208854247), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30921424588967,31081224625994)⟩,⟨powerIntervalFromScaled (1257541644516067097/1000000000000000000:ℚ) (13955963328806,13962602788435), powerIntervalFromScaled (1296129888096631581/1000000000000000000:ℚ) (14583185513070,14591038659829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26903872938980,27025729643218)⟩,⟨powerIntervalFromScaled (857619589329667097/1000000000000000000:ℚ) (7995316271327,7997865531491), powerIntervalFromScaled (890580389819031581/1000000000000000000:ℚ) (8446811860274,8448843720751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080), powerIntervalFromScaled (136752301757/82231910400:ℚ) (30462001876068,30617334797183)⟩,⟨powerIntervalFromScaled (1210815289690867097/1000000000000000000:ℚ) (13208106941594,13213352131059), powerIntervalFromScaled (1249740905215531581/1000000000000000000:ℚ) (13830219376371,13836620311918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30921424588967,31081224625994), powerIntervalFromScaled (137968493549/82231910400:ℚ) (31058437127247,31219575495503)⟩,⟨powerIntervalFromScaled (1263782628668936613/1000000000000000000:ℚ) (14056820539550,14063652486840), powerIntervalFromScaled (1302563529215663927/1000000000000000000:ℚ) (14688594399126,14696655345886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26903872938980,27025729643218), powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043)⟩,⟨powerIntervalFromScaled (862027463670236613/1000000000000000000:ℚ) (8055243690536,8057726321096), powerIntervalFromScaled (895150808569663927/1000000000000000000:ℚ) (8510028344448,8511984976360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136752301757/82231910400:ℚ) (30462001876068,30617334797183), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30606899704689,30763638088036)⟩,⟨powerIntervalFromScaled (1217840357379036613/1000000000000000000:ℚ) (13319719273364,13325168785873), powerIntervalFromScaled (1256969788468963927/1000000000000000000:ℚ) (13946733225356,13953355121112)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (31058437127247,31219575495503), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31195778885849,31358261598101)⟩,⟨powerIntervalFromScaled (317503373092350681/250000000000000000:ℚ) (14157740297417,14164765887288), powerIntervalFromScaled (261797448196740509/200000000000000000:ℚ) (14794076974502,14802346949200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043), powerIntervalFromScaled (324329302639/205579776000:ℚ) (27141428491237,27265455624776)⟩,⟨powerIntervalFromScaled (216605166636325681/250000000000000000:ℚ) (8115111032180,8117526466317), powerIntervalFromScaled (179941328730240509/200000000000000000:ℚ) (8573189962150,8575070763313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30606899704689,30763638088036), powerIntervalFromScaled (137345587231/82231910400:ℚ) (30752171236185,30910321881500)⟩,⟨powerIntervalFromScaled (306214937528400681/250000000000000000:ℚ) (13431534124325,13437189671273), powerIntervalFromScaled (252838653864720509/200000000000000000:ℚ) (14063464637533,14070309301598)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31195778885849,31358261598101), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31333449990822,31497283068898)⟩,⟨powerIntervalFromScaled (1276234208633041411/1000000000000000000:ℚ) (14258720459288,14265940837061), powerIntervalFromScaled (1315400994601269711/1000000000000000000:ℚ) (14899631037978,14908111258709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (27141428491237,27265455624776), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210)⟩,⟨powerIntervalFromScaled (870799169171841411/1000000000000000000:ℚ) (8174916126554,8177263806498), powerIntervalFromScaled (904247864332469711/1000000000000000000:ℚ) (8636294475914,8638098853519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137345587231/82231910400:ℚ) (30752171236185,30910321881500), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153)⟩,⟨powerIntervalFromScaled (1231873443666641411/1000000000000000000:ℚ) (13543549482840,13549412767982), powerIntervalFromScaled (1271411321926769711/1000000000000000000:ℚ) (14180411560955,14187480793677)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31333449990822,31497283068898), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31471450568012,31636640042785)⟩,⟨powerIntervalFromScaled (1282444750609473261/1000000000000000000:ℚ) (14359758892560,14367175193968), powerIntervalFromScaled (660902380705420529/500000000000000000:ℚ) (15005254398779,15013946073801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210), powerIntervalFromScaled (325628606513/205579776000:ℚ) (27380119244530,27506336828952)⟩,⟨powerIntervalFromScaled (875162942904373261/1000000000000000000:ℚ) (8234656817493,8236936194497), powerIntervalFromScaled (454387220013770529/500000000000000000:ℚ) (8699339661717,8701067032308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153), powerIntervalFromScaled (9195924847/5482127360:ℚ) (31043836021748,31204831634289)⟩,⟨powerIntervalFromScaled (1238881413938273261/1000000000000000000:ℚ) (13655763348373,13661836067833), powerIntervalFromScaled (639311960280620529/500000000000000000:ℚ) (14297571954654,14304867548632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31471450568012,31636640042785), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31609780743058,31776332654438)⟩,⟨powerIntervalFromScaled (322161272895317983/250000000000000000:ℚ) (14460853475039,14468466826241), powerIntervalFromScaled (664099256448058943/500000000000000000:ℚ) (15110944876479,15119849204227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (27380119244530,27506336828952), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423)⟩,⟨powerIntervalFromScaled (219877989808267983/250000000000000000:ℚ) (8294330962222,8296541496538), powerIntervalFromScaled (456643170147308943/500000000000000000:ℚ) (8762323308842,8763973098295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5482127360:ℚ) (31043836021748,31204831634289), powerIntervalFromScaled (69117757721/41115955200:ℚ) (31190229582115,31352657921918)⟩,⟨powerIntervalFromScaled (311470909238717983/250000000000000000:ℚ) (13768173731340,13774457573612), powerIntervalFromScaled (642915519822058943/500000000000000000:ℚ) (14414943788505,14422467528587)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31609780743058,31776332654438), powerIntervalFromScaled (278719504657/164463820800:ℚ) (31748440641398,31916361038316)⟩,⟨powerIntervalFromScaled (51793408198488437/40000000000000000:ℚ) (14562002094825,14569813612416), powerIntervalFromScaled (266916444136072233/200000000000000000:ℚ) (15216700300885,15225818469983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423), powerIntervalFromScaled (108975970129/68526592000:ℚ) (27619946061535,27748374179862)⟩,⟨powerIntervalFromScaled (35353847591296437/40000000000000000:ℚ) (8353936431214,8356077592071), powerIntervalFromScaled (183556706966992233/200000000000000000:ℚ) (8825243219751,8826814863249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (31190229582115,31352657921918), powerIntervalFromScaled (138532158179/82231910400:ℚ) (31336997457963,31500865368768)⟩,⟨powerIntervalFromScaled (50115203554716437/40000000000000000:ℚ) (13880778652969,13887275298918), powerIntervalFromScaled (258606530745112233/200000000000000000:ℚ) (14532525043081,14540278706369)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (31748440641398,31916361038316), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31887430388265,32056725328663)⟩,⟨powerIntervalFromScaled (1301015064297074201/1000000000000000000:ℚ) (14663202650225,14671213441254), powerIntervalFromScaled (1340955856524787231/1000000000000000000:ℚ) (15322518511939,15331851701206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (27619946061535,27748374179862), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323)⟩,⟨powerIntervalFromScaled (888165606310774201/1000000000000000000:ℚ) (8413471108070,8415542373648), powerIntervalFromScaled (922265993490787231/1000000000000000000:ℚ) (8888097209937,8889590151946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138532158179/82231910400:ℚ) (31336997457963,31500865368768), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286)⟩,⟨powerIntervalFromScaled (1259870745953574201/1000000000000000000:ℚ) (13993576145169,14000287268041), powerIntervalFromScaled (1300228737487087231/1000000000000000000:ℚ) (14650313709517,14658299065369)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31887430388265,32056725328663), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (32026750108690,32197425659511)⟩,⟨powerIntervalFromScaled (130718464325911357/100000000000000000:ℚ) (14764453049628,14772664211604), powerIntervalFromScaled (336829848082047793/250000000000000000:ℚ) (15428397359620,15437946738089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323), powerIntervalFromScaled (328227214261/205579776000:ℚ) (27860909802145,27991568598677)⟩,⟨powerIntervalFromScaled (89247018070801357/100000000000000000:ℚ) (8472932889370,8474933746776), powerIntervalFromScaled (231683421561197793/250000000000000000:ℚ) (8950883107811,8952296802059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286), powerIntervalFromScaled (139125443653/82231910400:ℚ) (31631656765779,31798424393642)⟩,⟨powerIntervalFromScaled (126685558461031357/100000000000000000:ℚ) (14106564250383,14113491515800), powerIntervalFromScaled (326854816435322793/250000000000000000:ℚ) (14768307789390,14776526599419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (32026750108690,32197425659511), powerIntervalFromScaled (700972537981/411159552000:ℚ) (32166399927502,32338462164675)⟩,⟨powerIntervalFromScaled (262668783129979523/200000000000000000:ℚ) (14865751211424,14874163832333), powerIntervalFromScaled (270734560024905951/200000000000000000:ℚ) (15534334703838,15544101430760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (27860909802145,27991568598677), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615)⟩,⟨powerIntervalFromScaled (179351976999079523/200000000000000000:ℚ) (8532319684557,8534249629798), powerIntervalFromScaled (186237316643705951/200000000000000000:ℚ) (9013598754565,9014932664018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139125443653/82231910400:ℚ) (31631656765779,31798424393642), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31779548501926,31947776297722)⟩,⟨powerIntervalFromScaled (254766916271759523/200000000000000000:ℚ) (14219741021465,14226886087435), powerIntervalFromScaled (262920842685845951/200000000000000000:ℚ) (14886505294564,14894959312646)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (32166399927502,32338462164675), powerIntervalFromScaled (82631034913/48371712000:ℚ) (32306379969331,32479834977760)⟩,⟨powerIntervalFromScaled (1319492855397394619/1000000000000000000:ℚ) (14967095063885,14975710222202), powerIntervalFromScaled (170002006510311717/125000000000000000:ℚ) (15640328414339,15650313639198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615), powerIntervalFromScaled (65905303627/41115955200:ℚ) (28103011323492,28235921003643)⟩,⟨powerIntervalFromScaled (901034691323494619/1000000000000000000:ℚ) (8591629415799,8593487953761), powerIntervalFromScaled (116953081833849217/125000000000000000:ℚ) (9076242004047,9077495600883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31779548501926,31947776297722), powerIntervalFromScaled (46572909709/27410636800:ℚ) (31927815161914,32097510013140)⟩,⟨powerIntervalFromScaled (1280807712839794619/1000000000000000000:ℚ) (14333104521537,14340469038457), powerIntervalFromScaled (165222944452561717/125000000000000000:ℚ) (15004904247088,15013595219358)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (32306379969331,32479834977760), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32446690358604,32621544232156)⟩,⟨powerIntervalFromScaled (1325631436555595951/1000000000000000000:ℚ) (15068482545092,15077301309793), powerIntervalFromScaled (136634912050388017/100000000000000000:ℚ) (15746376370611,15756581233136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (28103011323492,28235921003643), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090)⟩,⟨powerIntervalFromScaled (905294571971695951/1000000000000000000:ℚ) (8650860017872,8652646662295), powerIntervalFromScaled (94004787099728017/100000000000000000:ℚ) (9138810722651,9139983488238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46572909709/27410636800:ℚ) (31927815161914,32097510013140), powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229)⟩,⟨powerIntervalFromScaled (1287774955813895951/1000000000000000000:ℚ) (14446652823877,14454238434536), powerIntervalFromScaled (132895726751118017/100000000000000000:ℚ) (15123502679054,15132432343914)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32446690358604,32621544232156), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32587331219550,32763590061046)⟩,⟨powerIntervalFromScaled (665879816651155881/500000000000000000:ℚ) (15169911602813,15178935033388), powerIntervalFromScaled (343167994455675219/250000000000000000:ℚ) (15852476461792,15862902091966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090), powerIntervalFromScaled (110275274003/68526592000:ℚ) (28346251479960,28481432310103)⟩,⟨powerIntervalFromScaled (454769749673105881/500000000000000000:ℚ) (8710009438031,8711723711480), powerIntervalFromScaled (236114050682100219/250000000000000000:ℚ) (9201302789182,9202394214055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229), powerIntervalFromScaled (140312014601/82231910400:ℚ) (32225473858893,32398123527050)⟩,⟨powerIntervalFromScaled (647368143579855881/500000000000000000:ℚ) (14560384011780,14568192351362), powerIntervalFromScaled (334031331105775219/250000000000000000:ℚ) (15242298632482,15251468720598)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32587331219550,32763590061046), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32728302676199,32905972597400)⟩,⟨powerIntervalFromScaled (1337877419939219909/1000000000000000000:ℚ) (15271380194430,15280609340899), powerIntervalFromScaled (275796919320736057/200000000000000000:ℚ) (15958626586571,15969274104645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110275274003/68526592000:ℚ) (28346251479960,28481432310103), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649)⟩,⟨powerIntervalFromScaled (913769445980219909/1000000000000000000:ℚ) (8769075635906,8770717069748), powerIntervalFromScaled (189769924105716057/200000000000000000:ℚ) (9263716094750,9264725678585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140312014601/82231910400:ℚ) (32225473858893,32398123527050), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32374866197973,32549003649386)⟩,⟨powerIntervalFromScaled (1301691683873519909/1000000000000000000:ℚ) (14674296178451,14682328874541), powerIntervalFromScaled (268657540360456057/200000000000000000:ℚ) (15361290159191,15370702393503)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32728302676199,32905972597400), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32869604852383,33048691973978)⟩,⟨powerIntervalFromScaled (83999048180601459/62500000000000000:ℚ) (15372886286834,15382322189755), powerIntervalFromScaled (277057389908172781/200000000000000000:ℚ) (16064824653099,16075695169602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649), powerIntervalFromScaled (332125125883/205579776000:ℚ) (28590631123211,28728103430517)⟩,⟨powerIntervalFromScaled (57374024033201459/62500000000000000:ℚ) (8828056583364,8829624717745), powerIntervalFromScaled (190645619038952781/200000000000000000:ℚ) (9326048542650,9326975794241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32374866197973,32549003649386), powerIntervalFromScaled (5636212003/3289276416:ℚ) (32524634065075,32700266230751)⟩,⟨powerIntervalFromScaled (81790070191688959/62500000000000000:ℚ) (14788387426861,14796646099449), powerIntervalFromScaled (270088875043632781/200000000000000000:ℚ) (15480475320694,15490131416411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32869604852383,33048691973978), powerIntervalFromScaled (354660045329/205579776000:ℚ) (33011237871738,33191748323331)⟩,⟨powerIntervalFromScaled (42190051896822643/31250000000000000:ℚ) (15474427856342,15484071546829), powerIntervalFromScaled (1391579009457041707/1000000000000000000:ℚ) (16171068578902,16182163194656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332125125883/205579776000:ℚ) (28590631123211,28728103430517), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317)⟩,⟨powerIntervalFromScaled (28818258993160143/31250000000000000:ℚ) (8886950264414,8888444648230), powerIntervalFromScaled (957591597655641707/1000000000000000000:ℚ) (9388298048256,9389142485488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3289276416:ℚ) (32524634065075,32700266230751), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383)⟩,⟨powerIntervalFromScaled (41112018186485143/31250000000000000:ℚ) (14902655869654,14911142131138), powerIntervalFromScaled (1357595320362241707/1000000000000000000:ℚ) (15599852188070,15609753852679)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (33011237871738,33191748323331), powerIntervalFromScaled (11371381591/6578552832:ℚ) (33153201857700,33335141777803)⟩,⟨powerIntervalFromScaled (1356168064030021367/1000000000000000000:ℚ) (15576002888607,15585855388341), powerIntervalFromScaled (1397860749302143821/1000000000000000000:ℚ) (16277356290795,16288676096922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317), powerIntervalFromScaled (333424429757/205579776000:ℚ) (28836151102203,28975935274483)⟩,⟨powerIntervalFromScaled (926369128634721367/1000000000000000000:ℚ) (8945754675084,8947174865957), powerIntervalFromScaled (961940098970143821/1000000000000000000:ℚ) (9450462538904,9451223688733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383), powerIntervalFromScaled (47166195183/27410636800:ℚ) (32825296984691,33003939415250)⟩,⟨powerIntervalFromScaled (1322522037916221367/1000000000000000000:ℚ) (15017099629020,15025815084212), powerIntervalFromScaled (1364740513046843821/1000000000000000000:ℚ) (15719418841856,15729567775121)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (33153201857700,33335141777803), powerIntervalFromScaled (712102608217/411159552000:ℚ) (33295496933512,33478872469531)⟩,⟨powerIntervalFromScaled (1362243955667891811/1000000000000000000:ℚ) (15677609378520,15687671699763), powerIntervalFromScaled (1404132142152676691/1000000000000000000:ℚ) (16383685724798,16395231802737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333424429757/205579776000:ℚ) (28836151102203,28975935274483), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269)⟩,⟨powerIntervalFromScaled (930538880118191811/1000000000000000000:ℚ) (9004467823311,9005813387563), powerIntervalFromScaled (966273570326476691/1000000000000000000:ℚ) (9512539953791,9513217352215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (32825296984691,33003939415250), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049)⟩,⟨powerIntervalFromScaled (1329453468366991811/1000000000000000000:ℚ) (15131716836576,15140663082705), powerIntervalFromScaled (1371879929204476691/1000000000000000000:ℚ) (15839173371938,15849571265905)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (33295496933512,33478872469531), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33438123222222,33622940530442)⟩,⟨powerIntervalFromScaled (684154655256696091/500000000000000000:ℚ) (15779245330142,15789518475749), powerIntervalFromScaled (88149572575580029/62500000000000000:ℚ) (16490054826033,16501828247550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269), powerIntervalFromScaled (111574577877/68526592000:ℚ) (29082812263204,29224928748755)⟩,⟨powerIntervalFromScaled (467346757689296091/500000000000000000:ℚ) (9063087728840,9064358241468), powerIntervalFromScaled (60661998940036279/62500000000000000:ℚ) (9574528243863,9575121435900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049), powerIntervalFromScaled (142091871023/82231910400:ℚ) (33127463817868,33309144367209)⟩,⟨powerIntervalFromScaled (668189425442846091/500000000000000000:ℚ) (15246505633263,15255684259982), powerIntervalFromScaled (86188346555373779/62500000000000000:ℚ) (15959113877433,15969762416434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33438123222222,33622940530442), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33581080846680,33767346092260)⟩,⟨powerIntervalFromScaled (1374364103584590937/1000000000000000000:ℚ) (15880908756605,15891393720041), powerIntervalFromScaled (141664377979742899/100000000000000000:ℚ) (16596461548671,16608463375870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111574577877/68526592000:ℚ) (29082812263204,29224928748755), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845)⟩,⟨powerIntervalFromScaled (938833007682790937/1000000000000000000:ℚ) (9121612423116,9122807467764), powerIntervalFromScaled (97489530855592899/100000000000000000:ℚ) (9636425371722,9636933911382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (33127463817868,33309144367209), powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889)⟩,⟨powerIntervalFromScaled (1343298163149190937/1000000000000000000:ℚ) (15361464169238,15370876758626), powerIntervalFromScaled (138614133626032899/100000000000000000:ℚ) (16079238466594,16090139327248)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33581080846680,33767346092260), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33724369929545,33912089286504)⟩,⟨powerIntervalFromScaled (1380408310015079333/1000000000000000000:ℚ) (15982597680031,15993295445381), powerIntervalFromScaled (1422883971364861673/1000000000000000000:ℚ) (16702903855824,16715135141161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845), powerIntervalFromScaled (67204607501/41115955200:ℚ) (29330615449819,29475084757268)⟩,⟨powerIntervalFromScaled (942957330415879333/1000000000000000000:ℚ) (9180039949173,9181159118109), powerIntervalFromScaled (979183518441261673/1000000000000000000:ℚ) (9698229311511,9698652761775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889), powerIntervalFromScaled (142685156497/82231910400:ℚ) (33431135760666,33615882368983)⟩,⟨powerIntervalFromScaled (1350211382943979333/1000000000000000000:ℚ) (15476590603759,15486238730325), powerIntervalFromScaled (1393263279612761673/1000000000000000000:ℚ) (16199545256694,16210700107912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33724369929545,33912089286504), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33867990593284,34057170244485)⟩,⟨powerIntervalFromScaled (173305238131678871/125000000000000000:ℚ) (16084310131457,16095221673443), powerIntervalFromScaled (357278427370236291/250000000000000000:ℚ) (16809379719475,16821841505770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67204607501/41115955200:ℚ) (29330615449819,29475084757268), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576)⟩,⟨powerIntervalFromScaled (118383307135103871/125000000000000000:ℚ) (9238368361548,9239411255635), powerIntervalFromScaled (245864146097511291/250000000000000000:ℚ) (9759938048820,9760275981611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (33431135760666,33615882368983), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117)⟩,⟨powerIntervalFromScaled (169639811020691371/125000000000000000:ℚ) (15591883105085,15601768335778), powerIntervalFromScaled (350094837836036291/250000000000000000:ℚ) (16320032373926,16331442876913)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33867990593284,34057170244485), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (34011942960167,34202589097314)⟩,⟨powerIntervalFromScaled (1392464864061974091/1000000000000000000:ℚ) (16186044150755,16197170434746), powerIntervalFromScaled (717666483918116451/500000000000000000:ℚ) (16915887120405,16928580440856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576), powerIntervalFromScaled (337322341379/205579776000:ℚ) (29579561503002,29726404201151)⟩,⟨powerIntervalFromScaled (951160361296874091/1000000000000000000:ℚ) (9296595726166,9297561954837), powerIntervalFromScaled (493857239109966451/500000000000000000:ℚ) (9821549580599,9821801576761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117), powerIntervalFromScaled (47759480657/27410636800:ℚ) (33736314005107,33924154698652)⟩,⟨powerIntervalFromScaled (1364019456817274091/1000000000000000000:ℚ) (15707339850377,15717463744584), powerIntervalFromScaled (703744763985016451/500000000000000000:ℚ) (16440697953308,16452365761568)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (34011942960167,34202589097314), powerIntervalFromScaled (360225080447/205579776000:ℚ) (34156227152276,34348345975896)⟩,⟨powerIntervalFromScaled (1398477162515502219/1000000000000000000:ℚ) (16287797786540,16299139768569), powerIntervalFromScaled (720770860120255943/500000000000000000:ℚ) (17022424048105,17035349926297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337322341379/205579776000:ℚ) (29579561503002,29726404201151), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198)⟩,⟨powerIntervalFromScaled (955239016799002219/1000000000000000000:ℚ) (9354720120254,9355609301486), powerIntervalFromScaled (495978585935355943/500000000000000000:ℚ) (9883061915049,9883227564314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (33736314005107,33924154698652), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685)⟩,⟨powerIntervalFromScaled (1370914267009502219/1000000000000000000:ℚ) (15822959025586,15833323135144), powerIntervalFromScaled (707296893059705943/500000000000000000:ℚ) (16561540138575,16573466897915)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (34156227152276,34348345975896), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34300843291501,34494441010934)⟩,⟨powerIntervalFromScaled (1404478776000595371/1000000000000000000:ℚ) (16389569096106,16401127722883), powerIntervalFromScaled (1447739940621849447/1000000000000000000:ℚ) (17128988500698,17142147950619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198), powerIntervalFromScaled (6639640103/4030976000:ℚ) (29829651261080,29978887978751)⟩,⟨powerIntervalFromScaled (959302397436695371/1000000000000000000:ℚ) (9412739632241,9413551392528), powerIntervalFromScaled (996184637403549447/1000000000000000000:ℚ) (9944473071527,9944551972499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685), powerIntervalFromScaled (28774345489/16446382080:ℚ) (34042999739204,34233962630050)⟩,⟨powerIntervalFromScaled (1377802896958295371/1000000000000000000:ℚ) (15938738825363,15949344694557), powerIntervalFromScaled (1421692102533449447/1000000000000000000:ℚ) (16682557082082,16694744430612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34300843291501,34494441010934), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34445791499540,34640874332932)⟩,⟨powerIntervalFromScaled (1410469680214881761/1000000000000000000:ℚ) (16491356145348,16503132354274), powerIntervalFromScaled (1453927603026554941/1000000000000000000:ℚ) (17235578484881,17248972510933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6639640103/4030976000:ℚ) (29829651261080,29978887978751), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673)⟩,⟨powerIntervalFromScaled (963350477172781761/1000000000000000000:ℚ) (9470652361661,9471386335987), powerIntervalFromScaled (1000396847000654941/1000000000000000000:ℚ) (10005772840590,10005781080475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (34042999739204,34233962630050), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318)⟩,⟨powerIntervalFromScaled (1384685324985181761/1000000000000000000:ℚ) (16054677452961,16065526618535), powerIntervalFromScaled (1428784454065154941/1000000000000000000:ℚ) (16803746944715,16816196512858)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34445791499540,34640874332932), powerIntervalFromScaled (289849574893/164463820800:ℚ) (34591071897903,34787646072190)⟩,⟨powerIntervalFromScaled (56657994038604829/40000000000000000:ℚ) (16593157008675,16605151727855), powerIntervalFromScaled (730052340808494107/500000000000000000:ℚ) (17342192015834,17355821612846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673), powerIntervalFromScaled (339920949127/205579776000:ℚ) (30080885559767,30232536985652)⟩,⟨powerIntervalFromScaled (38695329203312829/40000000000000000:ℚ) (9528456419068,9529112250880), powerIntervalFromScaled (502296886481594107/500000000000000000:ℚ) (10066888218820,10066983983296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318), powerIntervalFromScaled (144465012919/82231910400:ℚ) (34351194146992,34545307432798)⟩,⟨powerIntervalFromScaled (55662461180600829/40000000000000000:ℚ) (16170773120126,16181867111284), powerIntervalFromScaled (717935408838894107/500000000000000000:ℚ) (16925107895791,16937821306280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (34591071897903,34787646072190), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34736684607910,34934756358807)⟩,⟨powerIntervalFromScaled (142241926416771549/100000000000000000:ℚ) (16694969768956,16707183917214), powerIntervalFromScaled (1466271150670844681/1000000000000000000:ℚ) (17448827117148,17462693270390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (30080885559767,30232536985652), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208)⟩,⟨powerIntervalFromScaled (97140063035411549/100000000000000000:ℚ) (9586149925944,9586727267125), powerIntervalFromScaled (1008775387710944681/1000000000000000000:ℚ) (10127896168280,10128079832298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (34351194146992,34545307432798), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541)⟩,⟨powerIntervalFromScaled (139843148907661549/100000000000000000:ℚ) (16287024047026,16298364385440), powerIntervalFromScaled (1442951170444244681/1000000000000000000:ℚ) (17046638112967,17059616980855)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34736684607910,34934756358807), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34882629750692,35082205322685)⟩,⟨powerIntervalFromScaled (1428377895846596101/1000000000000000000:ℚ) (16796792517431,16809227004325), powerIntervalFromScaled (1472426984580765943/1000000000000000000:ℚ) (17555481820765,17569585505960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208), powerIntervalFromScaled (341220253001/205579776000:ℚ) (30333265232182,30487352114691)⟩,⟨powerIntervalFromScaled (975402652284496101/1000000000000000000:ℚ) (9643731014606,9644229525451), powerIntervalFromScaled (1012941663781365943/1000000000000000000:ℚ) (10188794760845,10189066690594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541), powerIntervalFromScaled (48352766131/27410636800:ℚ) (34660898408559,34858190372337)⟩,⟨powerIntervalFromScaled (1405295182300696101/1000000000000000000:ℚ) (16403428462142,16415016661956), powerIntervalFromScaled (1450025489545965943/1000000000000000000:ℚ) (17168335782152,17181581714811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34882629750692,35082205322685), powerIntervalFromScaled (728797713571/411159552000:ℚ) (35028907447193,35229993093526)⟩,⟨powerIntervalFromScaled (1434325722132417269/1000000000000000000:ℚ) (16898623353642,16911279079477), powerIntervalFromScaled (46205379932899979/31250000000000000:ℚ) (17662154166902,17676496350238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (30333265232182,30487352114691), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278)⟩,⟨powerIntervalFromScaled (979389270281417269/1000000000000000000:ℚ) (9701197828123,9701617177308), powerIntervalFromScaled (31784142932124979/31250000000000000:ℚ) (10249582079080,10249942632010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (34660898408559,34858190372337), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717)⟩,⟨powerIntervalFromScaled (1412152587919117269/1000000000000000000:ℚ) (16519984602177,16531822170011), powerIntervalFromScaled (22767089879248427/15625000000000000:ℚ) (17290199097413,17303713694542)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (35028907447193,35229993093526), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (35175517818170,35378119800832)⟩,⟨powerIntervalFromScaled (1440262719262532833/1000000000000000000:ℚ) (17000460385374,17013338241218), powerIntervalFromScaled (1484706645105495739/1000000000000000000:ℚ) (17768842203977,17783423842122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278), powerIntervalFromScaled (913385485/548212736:ℚ) (30586791108870,30743334255981)⟩,⟨powerIntervalFromScaled (983360458861532833/1000000000000000000:ℚ) (9758548520234,9758888384791), powerIntervalFromScaled (1021228090620395739/1000000000000000000:ℚ) (10310256216169,10310705741019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34972113700073,35172612709956)⟩,⟨powerIntervalFromScaled (1419003684764632833/1000000000000000000:ℚ) (16636690711979,16648779146938), powerIntervalFromScaled (1464155936017895739/1000000000000000000:ℚ) (17412226260895,17426011114521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (35175517818170,35378119800832), powerIntervalFromScaled (73158023113/41115955200:ℚ) (35322460984192,35526585573910)⟩,⟨powerIntervalFromScaled (1446188863579078687/1000000000000000000:ℚ) (17102301728574,17115402596269), powerIntervalFromScaled (1490830421068943657/1000000000000000000:ℚ) (17875543988544,17890366028660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (913385485/548212736:ℚ) (30586791108870,30743334255981), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638)⟩,⟨powerIntervalFromScaled (987316192649078687/1000000000000000000:ℚ) (9815781255258,9816041320548), powerIntervalFromScaled (1025348187041743657/1000000000000000000:ℚ) (10370815275809,10371354112633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34972113700073,35172612709956), powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070)⟩,⟨powerIntervalFromScaled (1425848451769378687/1000000000000000000:ℚ) (16753545044443,16765885838118), powerIntervalFromScaled (1471212018284943657/1000000000000000000:ℚ) (17534415482719,17548472177204)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (35322460984192,35526585573910), powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35469737065643,35675390541869)⟩,⟨powerIntervalFromScaled (181513016441052713/125000000000000000:ℚ) (17204145507283,17217470259464), powerIntervalFromScaled (748471730292065417/500000000000000000:ℚ) (17982257585231,17997320964984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638), powerIntervalFromScaled (343818860749/205579776000:ℚ) (30841464017820,31000484296925)⟩,⟨powerIntervalFromScaled (123907055796940213/125000000000000000:ℚ) (9872894208018,9873074167703), powerIntervalFromScaled (514726418044865417/500000000000000000:ℚ) (10431257372160,10431885852354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070), powerIntervalFromScaled (8602639373/4837171200:ℚ) (35284841193811,35488575702823)⟩,⟨powerIntervalFromScaled (179085858495490213/125000000000000000:ℚ) (16870545860423,16883140496901), powerIntervalFromScaled (739130988339765417/500000000000000000:ℚ) (17656764980920,17671095092963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35469737065643,35675390541869), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35617346182722,35824534833621)⟩,⟨powerIntervalFromScaled (1458008499660670353/1000000000000000000:ℚ) (17305989853582,17319539353686), powerIntervalFromScaled (300609147720338213/200000000000000000:ℚ) (18088981066669,18104286714244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343818860749/205579776000:ℚ) (30841464017820,31000484296925), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30969230867444,31129497556346)⟩,⟨powerIntervalFromScaled (995181194878370353/1000000000000000000:ℚ) (9929885563758,9929985119772), powerIntervalFromScaled (206708402174838213/200000000000000000:ℚ) (10491580629743,10492299076073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (35284841193811,35488575702823), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721)⟩,⟨powerIntervalFromScaled (1439518912477470353/1000000000000000000:ℚ) (16987691428665,17000541384533), powerIntervalFromScaled (297061157782338213/200000000000000000:ℚ) (17779272981349,17793878079991)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35617346182722,35824534833621), powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35765288455443,35974018577884)⟩,⟨powerIntervalFromScaled (731950972314104351/500000000000000000:ℚ) (17407832907508,17421608009794), powerIntervalFromScaled (754568615090538249/500000000000000000:ℚ) (18195712513428,18211261347542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30969230867444,31129497556346), powerIntervalFromScaled (345118164623/205579776000:ℚ) (31097284784478,31258803122241)⟩,⟨powerIntervalFromScaled (499545206550204351/500000000000000000:ℚ) (9986753518063,9986772380587), powerIntervalFromScaled (518807842308388249/500000000000000000:ℚ) (10551783183373,10552591909997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721), powerIntervalFromScaled (9789210321/5482127360:ℚ) (35599082058190,35806080604018)⟩,⟨powerIntervalFromScaled (723172282267704351/500000000000000000:ℚ) (17104980025700,17118086770048), powerIntervalFromScaled (746171716397238249/500000000000000000:ℚ) (17901937717593,17916819364223)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35765288455443,35974018577884), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35913564003636,36123841903178)⟩,⟨powerIntervalFromScaled (1469784443185358111/1000000000000000000:ℚ) (17509672817007,17523674366567), powerIntervalFromScaled (757608955244853279/500000000000000000:ℚ) (18302450013952,18318242943870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345118164623/205579776000:ℚ) (31097284784478,31258803122241), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780)⟩,⟨powerIntervalFromScaled (1002984076088858111/1000000000000000000:ℚ) (10043434164214,10043496276787), powerIntervalFromScaled (520836915324953279/500000000000000000:ℚ) (10611863178080,10612762490581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (35599082058190,35806080604018), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715)⟩,⟨powerIntervalFromScaled (1453163803460058111/1000000000000000000:ℚ) (17222409935784,17235774930215), powerIntervalFromScaled (749687443121703279/500000000000000000:ℚ) (18024757430903,18039917179260)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35913564003636,36123841903178), powerIntervalFromScaled (295414610011/164463820800:ℚ) (36062172946946,36274004937832)⟩,⟨powerIntervalFromScaled (295131194437402247/200000000000000000:ℚ) (17611507737853,17625736570630), powerIntervalFromScaled (380321938700494103/250000000000000000:ℚ) (18409191664499,18425229590044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780), powerIntervalFromScaled (115472489499/68526592000:ℚ) (31354254231768,31518291613972)⟩,⟨powerIntervalFromScaled (201372431798862247/200000000000000000:ℚ) (10099968694890,10100112055963), powerIntervalFromScaled (261429105603994103/250000000000000000:ℚ) (10671818769037,10672808964444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35914837457793,36125128662560)⟩,⟨powerIntervalFromScaled (291995321733702247/200000000000000000:ℚ) (17339979450802,17353604149434), powerIntervalFromScaled (376600031818694103/250000000000000000:ℚ) (18147730370101,18163169766280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (295414610011/164463820800:ℚ) (36062172946946,36274004937832), powerIntervalFromScaled (739927783807/411159552000:ℚ) (36211115404839,36424507809981)⟩,⟨powerIntervalFromScaled (1481516508588193717/1000000000000000000:ℚ) (17713335833601,17727792776398), powerIntervalFromScaled (1527346738498505893/1000000000000000000:ℚ) (18515935569078,18532219380648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115472489499/68526592000:ℚ) (31354254231768,31518291613972), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31483169967128,31648474759657)⟩,⟨powerIntervalFromScaled (1010724637070393717/1000000000000000000:ℚ) (10156374206931,10156599081752), powerIntervalFromScaled (1049743433466105893/1000000000000000000:ℚ) (10731648121478,10732729488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35914837457793,36125128662560), powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052)⟩,⟨powerIntervalFromScaled (1466782959672893717/1000000000000000000:ℚ) (17457686870201,17471572719674), powerIntervalFromScaled (1513419134005605893/1000000000000000000:ℚ) (18270854791518,18286575373975)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (36211115404839,36424507809981), powerIntervalFromScaled (1482638085173/822319104000:ℚ) (36360391496595,36575350647565)⟩,⟨powerIntervalFromScaled (1487366029443423729/1000000000000000000:ℚ) (17815155275517,17829841146020), powerIntervalFromScaled (1533394837065250117/1000000000000000000:ℚ) (18622679839392,18639210417968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31483169967128,31648474759657), powerIntervalFromScaled (347716772371/205579776000:ℚ) (31612373180109,31778950651512)⟩,⟨powerIntervalFromScaled (1014571485672323729/1000000000000000000:ℚ) (10212648944668,10212955590349), powerIntervalFromScaled (1053754837459950117/1000000000000000000:ℚ) (10791349410643,10792522228885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052), powerIntervalFromScaled (148024725763/82231910400:ℚ) (36232108553398,36445721123437)⟩,⟨powerIntervalFromScaled (1473582836078923729/1000000000000000000:ℚ) (17575530500904,17589678940390), powerIntervalFromScaled (1520431884652450117/1000000000000000000:ℚ) (18394128958909,18410132258463)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (1482638085173/822319104000:ℚ) (36360391496595,36575350647565), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36510001341315,36726533578333)⟩,⟨powerIntervalFromScaled (74660225595255491/50000000000000000:ℚ) (17916964242517,17931879849301), powerIntervalFromScaled (1539432026092320717/1000000000000000000:ℚ) (18729422594764,18746200811931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (347716772371/205579776000:ℚ) (31612373180109,31778950651512), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049)⟩,⟨powerIntervalFromScaled (50920134012825491/50000000000000000:ℚ) (10268791162376,10269179827923), powerIntervalFromScaled (1057750608163920717/1000000000000000000:ℚ) (10850920821686,10852185362890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (36232108553398,36445721123437), powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715)⟩,⟨powerIntervalFromScaled (74018810879270491/50000000000000000:ℚ) (17693508657244,17707921118444), powerIntervalFromScaled (1527438357530520717/1000000000000000000:ℚ) (18517551143379,18533838683220)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36510001341315,36726533578333), powerIntervalFromScaled (1488203120291/822319104000:ℚ) (36659945057918,36878056729843)⟩,⟨powerIntervalFromScaled (749515966611787151/500000000000000000:ℚ) (18018760921108,18033907063659), powerIntervalFromScaled (1545458281273534767/1000000000000000000:ℚ) (18836161962098,18853188680052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049), powerIntervalFromScaled (69803215249/41115955200:ℚ) (31871642447430,32040781111617)⟩,⟨powerIntervalFromScaled (511109098189687151/500000000000000000:ℚ) (10324799124197,10325270050536), powerIntervalFromScaled (1061730719450934767/1000000000000000000:ℚ) (10910360549622,10911717076885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715), powerIntervalFromScaled (49539337079/27410636800:ℚ) (36550896502007,36767859227635)⟩,⟨powerIntervalFromScaled (743581541991587151/500000000000000000:ℚ) (17811619660874,17826297568034), powerIntervalFromScaled (1534438531052734767/1000000000000000000:ℚ) (18641119623309,18657692919001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (1488203120291/822319104000:ℚ) (36659945057918,36878056729843), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36810222765143,37029920229461)⟩,⟨powerIntervalFromScaled (37621206768640639/25000000000000000:ℚ) (18120543505330,18135920974055), powerIntervalFromScaled (193934197300704771/125000000000000000:ℚ) (18942896075808,18960172147377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69803215249/41115955200:ℚ) (31871642447430,32040781111617), powerIntervalFromScaled (10284286123/6046464000:ℚ) (32001708705635,32172135898403)⟩,⟨powerIntervalFromScaled (25650450242420639/25000000000000000:ℚ) (10380671104077,10381224524084), powerIntervalFromScaled (133211893162479771/125000000000000000:ℚ) (10969666799258,10971115567262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (36550896502007,36767859227635), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701)⟩,⟨powerIntervalFromScaled (37348585378863139/25000000000000000:ℚ) (17929861840709,17944806610618), powerIntervalFromScaled (192679047966204771/125000000000000000:ℚ) (18764832684292,18781693243779)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36810222765143,37029920229461), powerIntervalFromScaled (187068834121/102789888000:ℚ) (37111780625514,37334668781533)⟩,⟨powerIntervalFromScaled (375346605656933271/250000000000000000:ℚ) (18059941555719,18075181192698), powerIntervalFromScaled (786366175551963441/500000000000000000:ℚ) (19321612812952,19339780555363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (32001708705635,32172135898403), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558)⟩,⟨powerIntervalFromScaled (255133754169233271/250000000000000000:ℚ) (10300079994127,10300514560977), powerIntervalFromScaled (541418993003213441/500000000000000000:ℚ) (11227269724158,11229124435864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701), powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047)⟩,⟨powerIntervalFromScaled (372862527946458271/250000000000000000:ℚ) (17886352710162,17901199153517), powerIntervalFromScaled (782331094977663441/500000000000000000:ℚ) (19177570258870,19195397597265)⟩⟩])

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (37111780625514,37334668781533), powerIntervalFromScaled (751057854043/411159552000:ℚ) (37414675868758,37640780249683)⟩,⟨powerIntervalFromScaled (756437147090765417/500000000000000000:ℚ) (18261288133496,18276986825405), powerIntervalFromScaled (1584776097186175177/1000000000000000000:ℚ) (19537204292657,19555884391135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32524853606678,32700487965763)⟩,⟨powerIntervalFromScaled (513983364797215417/500000000000000000:ℚ) (10409361366905,10409957314554), powerIntervalFromScaled (1090746868794175177/1000000000000000000:ℚ) (11346743468134,11348789331977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863)⟩,⟨powerIntervalFromScaled (752444368115915417/500000000000000000:ℚ) (18121252255573,18136631337980), powerIntervalFromScaled (1578695550804175177/1000000000000000000:ℚ) (19428264819913,19446685594587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (37414675868758,37640780249683), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37718909438357,37948255646031)⟩,⟨powerIntervalFromScaled (762158668035275261/500000000000000000:ℚ) (18462541084489,18478701790809), powerIntervalFromScaled (1596775678525726619/1000000000000000000:ℚ) (19752747127532,19771942868230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32524853606678,32700487965763), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690)⟩,⟨powerIntervalFromScaled (517667554931275261/500000000000000000:ℚ) (10518066576680,10518824680923), powerIntervalFromScaled (1098592641091626619/1000000000000000000:ℚ) (11465653564188,11467891463668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353)⟩,⟨powerIntervalFromScaled (759150382820675261/500000000000000000:ℚ) (18356639527465,18372556723325), powerIntervalFromScaled (1592703349657926619/1000000000000000000:ℚ) (19679514971893,19698535140428)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37718909438357,37948255646031), powerIntervalFromScaled (756622889161/411159552000:ℚ) (38024482274964,38257095979699)⟩,⟨powerIntervalFromScaled (47991105377892787/31250000000000000:ℚ) (18663686358966,18680311967659), powerIntervalFromScaled (321746181149031943/200000000000000000:ℚ) (19968226697246,19987941291641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690), powerIntervalFromScaled (177431471839/102789888000:ℚ) (33052611154816,33233537913459)⟩,⟨powerIntervalFromScaled (8145624748952103/7812500000000000:ℚ) (10626182337293,10627103311406), powerIntervalFromScaled (221275019824231943/200000000000000000:ℚ) (11583986045734,11586416797840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353), powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849)⟩,⟨powerIntervalFromScaled (11966297217683353/7812500000000000:ℚ) (18592501526600,18608962251248), powerIntervalFromScaled (321337083712031943/200000000000000000:ℚ) (19931307299643,19950932758630)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (38024482274964,38257095979699), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (773534113748087231/500000000000000000:ℚ) (18864710021204,18881803348962), powerIntervalFromScaled (1620641591021883797/1000000000000000000:ℚ) (20183628495049,20203865080173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (33052611154816,33233537913459), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (524940557740687231/500000000000000000:ℚ) (10733695512123,10734780007325), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (772522208057437231/500000000000000000:ℚ) (18828825361785,18845834971597), powerIntervalFromScaled (1620641591021883797/1000000000000000000:ℚ) (20183628495049,20203865080173)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T14Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T14Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T14Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T14Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T14Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T14Pack4Fast.wy smallRowParametersB9T14Pack4Fast.wz smallRowParametersB9T14Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T15Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(6274194273129/8000000000000:ℚ),(3969962273129/8000000000000:ℚ),(127877/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (12240313/401523000:ℚ) (4623603787,4787841779)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71058540064109049/125000000000000000:ℚ) (4392380924948,4397533091888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (747574441/6424368000:ℚ) (88066933827,89981791536)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (559686231/4282912000:ℚ) (113671616939,116008545853)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4623603787,4787841779), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (115159878404665771/250000000000000000:ℚ) (3233291323972,3238497361767), powerIntervalFromScaled (881799848440596209/1000000000000000000:ℚ) (8325777939177,8327951948762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (88066933827,89981791536), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (107120877007490771/250000000000000000:ℚ) (2909829181631,2914952177248), powerIntervalFromScaled (873455515436596209/1000000000000000000:ℚ) (8211265652237,8213571846638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (113671616939,116008545853), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1161639261182,1173061976697)⟩,⟨powerIntervalFromScaled (102449902872865771/250000000000000000:ℚ) (2726864580040,2731918241055), powerIntervalFromScaled (870895047125396209/1000000000000000000:ℚ) (8176227243832,8178573431396)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (2071358941/6424368000:ℚ) (828962523158,838398798584)⟩,⟨powerIntervalFromScaled (199178810918416113/250000000000000000:ℚ) (7181845551614,7185233921228), powerIntervalFromScaled (16981996403551247/20000000000000000:ℚ) (7879883949026,7882559745290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1163218805182,1174649797533)⟩,⟨powerIntervalFromScaled (190772535944691113/250000000000000000:ℚ) (6744620343737,6748406388233), powerIntervalFromScaled (16343275107889247/20000000000000000:ℚ) (7451909754398,7455033402025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1161639261182,1173061976697), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1380274797604,1392755254938)⟩,⟨powerIntervalFromScaled (185319899509566113/250000000000000000:ℚ) (6465663810286,6469682646176), powerIntervalFromScaled (15971689144829247/20000000000000000:ℚ) (7206402302050,7209767190153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (2071358941/6424368000:ℚ) (828962523158,838398798584), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1023586926943,1034246746948)⟩,⟨powerIntervalFromScaled (809704152658218721/1000000000000000000:ℚ) (7353028682147,7356250898802), powerIntervalFromScaled (215459984696612687/250000000000000000:ℚ) (8052691333163,8055176814502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1163218805182,1174649797533), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766)⟩,⟨powerIntervalFromScaled (775018848476418721/1000000000000000000:ℚ) (6898742259602,6902392598523), powerIntervalFromScaled (207103577646012687/250000000000000000:ℚ) (7601822524909,7604793178513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1380274797604,1392755254938), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1619621250755,1633078426169)⟩,⟨powerIntervalFromScaled (749820984736118721/1000000000000000000:ℚ) (6574467759088,6578397795727), powerIntervalFromScaled (201677177835462687/250000000000000000:ℚ) (7313439177927,7316700329929)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1023586926943,1034246746948), powerIntervalFromScaled (497627963/1284873600:ℚ) (1240788087868,1252613741441)⟩,⟨powerIntervalFromScaled (163591221650018619/200000000000000000:ℚ) (7462437122353,7465550165388), powerIntervalFromScaled (869901198138996449/1000000000000000000:ℚ) (8162639701527,8165001340581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766), powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427)⟩,⟨powerIntervalFromScaled (156526933810298619/200000000000000000:ℚ) (6997709728007,7001270333796), powerIntervalFromScaled (835392765452296449/1000000000000000000:ℚ) (7695278950424,7698152091915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1619621250755,1633078426169), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1879982115311,1894318580267)⟩,⟨powerIntervalFromScaled (150757124873498619/200000000000000000:ℚ) (6625164115867,6629051899032), powerIntervalFromScaled (810297765757796449/1000000000000000000:ℚ) (7360882170685,7364096627500)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1240788087868,1252613741441), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1357980649461,1370360949706)⟩,⟨powerIntervalFromScaled (833817377447640109/1000000000000000000:ℚ) (7674149866372,7677045195922), powerIntervalFromScaled (861030142216877007/1000000000000000000:ℚ) (8041672293529,8044170069039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1711335212353,1725122450208)⟩,⟨powerIntervalFromScaled (798341227397440109/1000000000000000000:ℚ) (7203205388615,7206573340405), powerIntervalFromScaled (825861636457877007/1000000000000000000:ℚ) (7567726302369,7570732125730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1879982115311,1894318580267), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2018133201350,2032867844010)⟩,⟨powerIntervalFromScaled (767566688017240109/1000000000000000000:ℚ) (6802330437329,6806066248775), powerIntervalFromScaled (797110739472577007/1000000000000000000:ℚ) (7187039176642,7190422589992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1357980649461,1370360949706), powerIntervalFromScaled (674132563/1606092000:ℚ) (1480964849897,1493877554264)⟩,⟨powerIntervalFromScaled (208593651063629523/250000000000000000:ℚ) (7681621303626,7684508796727), powerIntervalFromScaled (107694712091077571/125000000000000000:ℚ) (8048850280516,8051340049835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1711335212353,1725122450208), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588)⟩,⟨powerIntervalFromScaled (199713699155529523/250000000000000000:ℚ) (7209956053871,7213317533949), powerIntervalFromScaled (103277780054927571/125000000000000000:ℚ) (7572539996589,7575540867928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2018133201350,2032867844010), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2161644290251,2176746917566)⟩,⟨powerIntervalFromScaled (191521916981079523/250000000000000000:ℚ) (6783246363821,6786998864197), powerIntervalFromScaled (99442805192465071/125000000000000000:ℚ) (7166451312520,7169854341396)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1480964849897,1493877554264), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1609786525085,1623206923551)⟩,⟨powerIntervalFromScaled (833750423189478621/1000000000000000000:ℚ) (7673252280222,7676148550512), powerIntervalFromScaled (26903397997783589/31250000000000000:ℚ) (8040020705285,8042520321655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099)⟩,⟨powerIntervalFromScaled (798299534634678621/1000000000000000000:ℚ) (7202657440667,7206025917367), powerIntervalFromScaled (12898708101105857/15625000000000000:ℚ) (7563130905129,7566141451875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2161644290251,2176746917566), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2310548964966,2325987520116)⟩,⟨powerIntervalFromScaled (763472363532978621/1000000000000000000:ℚ) (6749541770406,6753323558441), powerIntervalFromScaled (24776274746677339/31250000000000000:ℚ) (7131028802331,7134465383568)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1609786525085,1623206923551), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1744490114616,1758391088594)⟩,⟨powerIntervalFromScaled (831945268911284417/1000000000000000000:ℚ) (7649064863498,7651986427762), powerIntervalFromScaled (859083740476762577/1000000000000000000:ℚ) (8015206630651,8017733846598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085)⟩,⟨powerIntervalFromScaled (796677335962184417/1000000000000000000:ℚ) (7181347811834,7184736656159), powerIntervalFromScaled (823748958259462577/1000000000000000000:ℚ) (7539543498347,7542578226831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2310548964966,2325987520116), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2464879992158,2480620590338)⟩,⟨powerIntervalFromScaled (759722318736884417/1000000000000000000:ℚ) (6701305218333,6705128504438), powerIntervalFromScaled (789007496488662577/1000000000000000000:ℚ) (7080863321816,7084346991162)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1744490114616,1758391088594), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1885118753991,1899470831819)⟩,⟨powerIntervalFromScaled (82895986028601873/100000000000000000:ℚ) (7609115694450,7612078796962), powerIntervalFromScaled (214020877523402863/250000000000000000:ℚ) (7974465436214,7977037729460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706)⟩,⟨powerIntervalFromScaled (79399032089731873/100000000000000000:ℚ) (7146094054519,7149516396422), powerIntervalFromScaled (205229875081902863/250000000000000000:ℚ) (7501850641355,7504923794259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2464879992158,2480620590338), powerIntervalFromScaled (1492320573/2741063680:ℚ) (2624669365539,2640676328065)⟩,⟨powerIntervalFromScaled (75483931066141873/100000000000000000:ℚ) (6638658256610,6642534699680), powerIntervalFromScaled (196011130584852863/250000000000000000:ℚ) (7016079165345,7019622895593)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1885118753991,1899470831819), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2031714357713,2046485767032)⟩,⟨powerIntervalFromScaled (412397602585506591/500000000000000000:ℚ) (7553496152154,7556516589089), powerIntervalFromScaled (85190916931753903/100000000000000000:ℚ) (7917888980753,7920523380221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836)⟩,⟨powerIntervalFromScaled (395120422395306591/500000000000000000:ℚ) (7096991759958,7100460345268), powerIntervalFromScaled (81703154903743903/100000000000000000:ℚ) (7450153686293,7453279100810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1492320573/2741063680:ℚ) (2624669365539,2640676328065), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2789948345731,2806184232590)⟩,⟨powerIntervalFromScaled (374412679307606591/500000000000000000:ℚ) (6561755751322,6565696295823), powerIntervalFromScaled (77795410816273903/100000000000000000:ℚ) (6936833565658,6940449605136)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2031714357713,2046485767032), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2342968455014,2358474252603)⟩,⟨powerIntervalFromScaled (200888155886469511/250000000000000000:ℚ) (7271799037823,7275100812709), powerIntervalFromScaled (213826166990415939/250000000000000000:ℚ) (7963899907820,7966483842773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000)⟩,⟨powerIntervalFromScaled (192546030376544511/250000000000000000:ℚ) (6836144831327,6839850885201), powerIntervalFromScaled (205207619432765939/250000000000000000:ℚ) (7500665680745,7503740037245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2789948345731,2806184232590), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3137096721284,3153671245688)⟩,⟨powerIntervalFromScaled (181008231059344511/250000000000000000:ℚ) (6247712214604,6251901043079), powerIntervalFromScaled (194870317289965939/250000000000000000:ℚ) (6956677748481,6960275801123)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2342968455014,2358474252603), powerIntervalFromScaled (882523/1606092:ℚ) (2678565990192,2694652669072)⟩,⟨powerIntervalFromScaled (49257953650911801/62500000000000000:ℚ) (7069359526532,7072853922796), powerIntervalFromScaled (839978829033515623/1000000000000000000:ℚ) (7756890728661,7759698699785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000), powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898)⟩,⟨powerIntervalFromScaled (47276671514499301/62500000000000000:ℚ) (6659004129377,6662863400546), powerIntervalFromScaled (806668057816115623/1000000000000000000:ℚ) (7312902338140,7316164016019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3137096721284,3153671245688), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3506561870938,3523304889875)⟩,⟨powerIntervalFromScaled (44078877270893051/62500000000000000:ℚ) (6013179425461,6017539073276), powerIntervalFromScaled (760566002406515623/1000000000000000000:ℚ) (6712148002200,6715962003164)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2678565990192,2694652669072), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (222454227119223787/500000000000000000:ℚ) (3073715400225,3078886539235), powerIntervalFromScaled (429916700490512769/500000000000000000:ℚ) (8025396694956,8027912590166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (222454227119223787/500000000000000000:ℚ) (3073715400225,3078886539235), powerIntervalFromScaled (414085029280362769/500000000000000000:ℚ) (7598557957547,7601531987944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3506561870938,3523304889875), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (171678222228223787/500000000000000000:ℚ) (2107447242307,2112128298834), powerIntervalFromScaled (388516906453212769/500000000000000000:ℚ) (6924883681074,6928510512998)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8284600901249/10000000000000:ℚ) (7602434443452,7605404463880)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22827371409905,22913566368924)⟩,⟨powerIntervalFromScaled (165318606993329513/500000000000000000:ℚ) (1994700232286,1999287486547), powerIntervalFromScaled (918238845711696209/1000000000000000000:ℚ) (8831621303202,8833184989466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796)⟩,⟨powerIntervalFromScaled (79700865214579513/500000000000000000:ℚ) (689183067370,691814824901), powerIntervalFromScaled (678018513598896209/1000000000000000000:ℚ) (5677836742135,5682417870493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23570134159233,23662593217415)⟩,⟨powerIntervalFromScaled (209815611401379513/500000000000000000:ℚ) (2822677802923,2827769883407), powerIntervalFromScaled (993141530560796209/1000000000000000000:ℚ) (9900254720859,9900396138459)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22827371409905,22913566368924), powerIntervalFromScaled (978180511/642436800:ℚ) (25111290047668,25217086626530)⟩,⟨powerIntervalFromScaled (658664085818882697/1000000000000000000:ℚ) (5443298489083,5448017851321), powerIntervalFromScaled (496517920573597427/500000000000000000:ℚ) (9898720094231,9898863676473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543)⟩,⟨powerIntervalFromScaled (420376337541082697/1000000000000000000:ℚ) (2829981440346,2835076257275), powerIntervalFromScaled (357532730624247427/500000000000000000:ℚ) (6135317398456,6139589682324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23570134159233,23662593217415), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25762029562501,25873590219429)⟩,⟨powerIntervalFromScaled (732940360751682697/1000000000000000000:ℚ) (6359985761325,6364088350012), powerIntervalFromScaled (529343100218547427/500000000000000000:ℚ) (10864884007457,10866170115691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (25111290047668,25217086626530), powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791)⟩,⟨powerIntervalFromScaled (195713703481990771/250000000000000000:ℚ) (7000577072543,7004135048691), powerIntervalFromScaled (1141929602658269573/1000000000000000000:ℚ) (12129391880171,12132733574135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786)⟩,⟨powerIntervalFromScaled (126809277695290771/250000000000000000:ℚ) (3720524596605,3725769895949), powerIntervalFromScaled (823588798457769573/1000000000000000000:ℚ) (7537408335597,7540445247864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25762029562501,25873590219429), powerIntervalFromScaled (6860360593/4282912000:ℚ) (28060219600594,28192730732767)⟩,⟨powerIntervalFromScaled (211982191352815771/250000000000000000:ℚ) (7864058791539,7866751748413), powerIntervalFromScaled (1197056452755869573/1000000000000000000:ℚ) (12990362878040,12995213345950)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791), powerIntervalFromScaled (5307683429/3212184000:ℚ) (30036482237184,30187706179808)⟩,⟨powerIntervalFromScaled (908057492113341411/1000000000000000000:ℚ) (8689344585374,8691084208021), powerIntervalFromScaled (161527714665521549/125000000000000000:ℚ) (14519269919949,14526997595397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884)⟩,⟨powerIntervalFromScaled (592538895469741411/1000000000000000000:ℚ) (4665891220495,4670962138716), powerIntervalFromScaled (116357914866471549/125000000000000000:ℚ) (9009041205192,9010380933586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (28060219600594,28192730732767), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30465495388427,30620862158163)⟩,⟨powerIntervalFromScaled (962678280107541411/1000000000000000000:ℚ) (9461028052668,9461774988962), powerIntervalFromScaled (166942164394959049/125000000000000000:ℚ) (15232542643692,15241692937273)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (30036482237184,30187706179808), powerIntervalFromScaled (2164751459/1284873600:ℚ) (31342910388148,31506836362380)⟩,⟨powerIntervalFromScaled (1098641663340895951/1000000000000000000:ℚ) (11466397759733,11468636866631), powerIntervalFromScaled (654412196685170529/500000000000000000:ℚ) (14791399971388,14799664627913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300)⟩,⟨powerIntervalFromScaled (740626256056895951/1000000000000000000:ℚ) (6457364714232,6461390216893), powerIntervalFromScaled (462478206381170529/500000000000000000:ℚ) (8925889928690,8927335244425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30465495388427,30620862158163), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31708531009853,31876057237189)⟩,⟨powerIntervalFromScaled (1141542978465195951/1000000000000000000:ℚ) (12123419016547,12126750541796), powerIntervalFromScaled (672873240425620529/500000000000000000:ℚ) (15402205486153,15411701287635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (31342910388148,31506836362380), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32679616582888,32856798854510)⟩,⟨powerIntervalFromScaled (1164842820177190937/1000000000000000000:ℚ) (12485008416805,12488963047738), powerIntervalFromScaled (345498214292275219/250000000000000000:ℚ) (16009289951244,16020043728390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542)⟩,⟨powerIntervalFromScaled (784597993897490937/1000000000000000000:ℚ) (7023294651740,7026831734564), powerIntervalFromScaled (243735976118075219/250000000000000000:ℚ) (9637125067525,9637632647019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31708531009853,31876057237189), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32978623876514,33158806327485)⟩,⟨powerIntervalFromScaled (1201404882347690937/1000000000000000000:ℚ) (13059057787667,13064032224901), powerIntervalFromScaled (353048401116650219/250000000000000000:ℚ) (16520682540873,16532521605474)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32679616582888,32856798854510), powerIntervalFromScaled (11240538169/6424368000:ℚ) (34046710732605,34237711481287)⟩,⟨powerIntervalFromScaled (123127373266621549/100000000000000000:ℚ) (13533960166184,13539805615456), powerIntervalFromScaled (1455446190843161673/1000000000000000000:ℚ) (17261769561588,17275221371717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158)⟩,⟨powerIntervalFromScaled (82814156603571549/100000000000000000:ℚ) (7598177167358,7601151591505), powerIntervalFromScaled (1024541796230261673/1000000000000000000:ℚ) (10358953853870,10359475157683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32978623876514,33158806327485), powerIntervalFromScaled (180400340137/102789888000:ℚ) (34275866342320,34469208437367)⟩,⟨powerIntervalFromScaled (126117446202881549/100000000000000000:ℚ) (14014643749276,14021395075174), powerIntervalFromScaled (1478595886451161673/1000000000000000000:ℚ) (17662566456250,17676909563174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (34046710732605,34237711481287), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35444301079298,35649690300335)⟩,⟨powerIntervalFromScaled (1297926670901558111/1000000000000000000:ℚ) (14612600152465,14620511177145), powerIntervalFromScaled (1529175482345765943/1000000000000000000:ℚ) (18548191258849,18564549545229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809)⟩,⟨powerIntervalFromScaled (871246374319058111/1000000000000000000:ℚ) (8181032156101,8183372871917), powerIntervalFromScaled (1073738149393165943/1000000000000000000:ℚ) (11090295128564,11091932924634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (34275866342320,34469208437367), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35600349440917,35807361177107)⟩,⟨powerIntervalFromScaled (1320842231873058111/1000000000000000000:ℚ) (14989363607488,14998023401579), powerIntervalFromScaled (1544942570022965943/1000000000000000000:ℚ) (18827020069948,18844025470646)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35444301079298,35649690300335), powerIntervalFromScaled (23106247649/12848736000:ℚ) (36154565709457,36367365331151)⟩,⟨powerIntervalFromScaled (70079773508770491/50000000000000000:ℚ) (16340651218384,16352105598537), powerIntervalFromScaled (382655948533469103/250000000000000000:ℚ) (18573749270270,18590166624239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208)⟩,⟨powerIntervalFromScaled (47535171805705491/50000000000000000:ℚ) (9290091221557,9291066040233), powerIntervalFromScaled (265666249784894103/250000000000000000:ℚ) (10924327955605,10925706165399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35600349440917,35807361177107), powerIntervalFromScaled (370251691817/205579776000:ℚ) (36272834324757,36486874164890)⟩,⟨powerIntervalFromScaled (70860015316865491/50000000000000000:ℚ) (16605945881662,16617968114752), powerIntervalFromScaled (385643669376944103/250000000000000000:ℚ) (18785062804131,18801970449475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (36154565709457,36367365331151), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36872494251373,37092849660377)⟩,⟨powerIntervalFromScaled (358955179264783271/250000000000000000:ℚ) (16924248915856,16936960454514), powerIntervalFromScaled (1566937574326934767/1000000000000000000:ℚ) (19218148997107,19236072075859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208), powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948)⟩,⟨powerIntervalFromScaled (243143273531908271/250000000000000000:ℚ) (9603008136417,9603562448995), powerIntervalFromScaled (1086286831384034767/1000000000000000000:ℚ) (11279320327805,11281258095684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (36272834324757,36486874164890), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36952162927130,37173360802580)⟩,⟨powerIntervalFromScaled (361911894647283271/250000000000000000:ℚ) (17127399018586,17140554977644), powerIntervalFromScaled (1574988688547234767/1000000000000000000:ℚ) (19361945898581,19380209232625)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36872494251373,37092849660377), powerIntervalFromScaled (23523028523/12848736000:ℚ) (37598099790134,37826157323709)⟩,⟨powerIntervalFromScaled (735049587166025261/500000000000000000:ℚ) (17515126784444,17529140485176), powerIntervalFromScaled (1603313804588775177/1000000000000000000:ℚ) (19870499005724,19889977867081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876)⟩,⟨powerIntervalFromScaled (497164512887675261/500000000000000000:ℚ) (9917502460104,9917619525928), powerIntervalFromScaled (1109800263605475177/1000000000000000000:ℚ) (11636185943632,11638702318856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36952162927130,37173360802580), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37638346274049,37866832917355)⟩,⟨powerIntervalFromScaled (739033020953875261/500000000000000000:ℚ) (17653361012989,17667683501661), powerIntervalFromScaled (1607381363953375177/1000000000000000000:ℚ) (19943866157446,19963521926622)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (37598099790134,37826157323709), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (752214989506587231/500000000000000000:ℚ) (18113217661667,18128578453232), powerIntervalFromScaled (327950306691751943/200000000000000000:ℚ) (20530731820774,20551816457361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (507985014582887231/500000000000000000:ℚ) (10233132013696,10233468532738), powerIntervalFromScaled (226640796627971943/200000000000000000:ℚ) (11994815961465,11997929565570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37638346274049,37866832917355), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (754227313702337231/500000000000000000:ℚ) (18183742599421,18199264115531), powerIntervalFromScaled (327950306691751943/200000000000000000:ℚ) (20530731820774,20551816457361)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T15Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T15Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (461763727/1070728000:ℚ) (1571916384685,1585192592516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (4253796047/12848736000:ℚ) (878649702736,888416475525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1571916384685,1585192592516), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2498595680996,2514396308798)⟩,⟨powerIntervalFromScaled (68916544570340771/250000000000000000:ℚ) (1530561660481,1534660596425), powerIntervalFromScaled (284757770012847427/500000000000000000:ℚ) (4404172194930,4409321349071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689), powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523)⟩,⟨powerIntervalFromScaled (94790572702215771/250000000000000000:ℚ) (2435049814662,2439956140005), powerIntervalFromScaled (323491679194447427/500000000000000000:ℚ) (5303260150118,5308055225543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (878649702736,888416475525), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1637484012722,1651007290218)⟩,⟨powerIntervalFromScaled (90501270034840771/250000000000000000:ℚ) (2276221453588,2281026979638), powerIntervalFromScaled (319421104110297427/500000000000000000:ℚ) (5206336487919,5211180890354)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2498595680996,2514396308798), powerIntervalFromScaled (499341369/856582400:ℚ) (3050580443247,3067087724045)⟩,⟨powerIntervalFromScaled (209054668202579513/500000000000000000:ℚ) (2807778624285,2812865038908), powerIntervalFromScaled (139951719190110317/250000000000000000:ℚ) (4295237594433,4300412855270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1885539300355,1899892653609)⟩,⟨powerIntervalFromScaled (267414421724379513/500000000000000000:ℚ) (4018944411956,4024167997909), powerIntervalFromScaled (165752054789510317/250000000000000000:ℚ) (5495670659060,5500360380340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1637484012722,1651007290218), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2114494604649,2129481267992)⟩,⟨powerIntervalFromScaled (255934991005229513/500000000000000000:ℚ) (3770125907171,3775369889874), powerIntervalFromScaled (161479510896960317/250000000000000000:ℚ) (5290545307003,5295346998114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3050580443247,3067087724045), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (439840906701494803/1000000000000000000:ℚ) (3022852138840,3028009701037), powerIntervalFromScaled (577204164494596209/1000000000000000000:ℚ) (4491045677537,4496171256148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1885539300355,1899892653609), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (570028823769394803/1000000000000000000:ℚ) (4409955180785,4415102840866), powerIntervalFromScaled (693708278783796209/1000000000000000000:ℚ) (5870227108923,5874684516637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2114494604649,2129481267992), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401)⟩,⟨powerIntervalFromScaled (540357316012894803/1000000000000000000:ℚ) (4079599988603,4084815221305), powerIntervalFromScaled (670812748354396209/1000000000000000000:ℚ) (5590154645456,5594789098596)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (5643065627/8565824000:ℚ) (3992464831360,4009162317158)⟩,⟨powerIntervalFromScaled (119909722954066113/250000000000000000:ℚ) (3429360960000,3434594559578), powerIntervalFromScaled (10968677986459247/20000000000000000:ℚ) (4168722275538,4173922909129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777)⟩,⟨powerIntervalFromScaled (154161811613591113/250000000000000000:ℚ) (4944964608771,4949929082125), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2956415169597,2972836562886)⟩,⟨powerIntervalFromScaled (145817866810866113/250000000000000000:ℚ) (4559974251113,4565079418512), powerIntervalFromScaled (12977602143187247/20000000000000000:ℚ) (5325922066767,5330705243343)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (3992464831360,4009162317158), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4162937858584,4179553881763)⟩,⟨powerIntervalFromScaled (495173439176718721/1000000000000000000:ℚ) (3592337500171,3597581806655), powerIntervalFromScaled (265403001560701351/500000000000000000:ℚ) (3974987308200,3980216133777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777), powerIntervalFromScaled (9540977249/17131648000:ℚ) (2758964923959,2775161372607)⟩,⟨powerIntervalFromScaled (635612690092318721/1000000000000000000:ℚ) (5168043352616,5172906537863), powerIntervalFromScaled (333872530939201351/500000000000000000:ℚ) (5552956096328,5557612582229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2956415169597,2972836562886), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3111764817770,3128320790578)⟩,⟨powerIntervalFromScaled (600296748295218721/1000000000000000000:ℚ) (4755139332995,4760178729950), powerIntervalFromScaled (317205484648851351/500000000000000000:ℚ) (5153816915024,5158686975556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4162937858584,4179553881763), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4337306021118,4353805912767)⟩,⟨powerIntervalFromScaled (61637651644610109/125000000000000000:ℚ) (3570460487254,3575703979491), powerIntervalFromScaled (132110601310962687/250000000000000000:ℚ) (3949231334034,3954462908388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9540977249/17131648000:ℚ) (2758964923959,2775161372607), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982)⟩,⟨powerIntervalFromScaled (79623104429422609/125000000000000000:ℚ) (5184302365975,5189157625354), powerIntervalFromScaled (167209924676587687/250000000000000000:ℚ) (5566220650060,5570869319930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3111764817770,3128320790578), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3271463828557,3288121375674)⟩,⟨powerIntervalFromScaled (74958708358272609/125000000000000000:ℚ) (4747905572032,4752947613321), powerIntervalFromScaled (158389927331312687/250000000000000000:ℚ) (5143746810342,5148621703710)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4337306021118,4353805912767), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4515583876469,4531932115441)⟩,⟨powerIntervalFromScaled (98004854170018619/200000000000000000:ℚ) (3538053831218,3543295765915), powerIntervalFromScaled (525073235366620011/1000000000000000000:ℚ) (3912608577894,3917843648302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3042019619884,3058519645110)⟩,⟨powerIntervalFromScaled (127473103576638619/200000000000000000:ℚ) (5188816036955,5193669083142), powerIntervalFromScaled (668943061913420011/1000000000000000000:ℚ) (5567473693832,5572121623028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3271463828557,3288121375674), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3435532037030,3452257016386)⟩,⟨powerIntervalFromScaled (119598356151118619/200000000000000000:ℚ) (4728567134822,4733616168217), powerIntervalFromScaled (631657454622720011/1000000000000000000:ℚ) (5121266138086,5126151718967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4515583876469,4531932115441), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4697785768493,4713945991412)⟩,⟨powerIntervalFromScaled (121486341208384051/250000000000000000:ℚ) (3495237472561,3500476700154), powerIntervalFromScaled (520701503186396449/1000000000000000000:ℚ) (3865247775683,3870486642323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3042019619884,3058519645110), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454)⟩,⟨powerIntervalFromScaled (159189319082334051/250000000000000000:ℚ) (5181604834063,5186461413454), powerIntervalFromScaled (668057928844896449/1000000000000000000:ℚ) (5556746332620,5561400589756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3435532037030,3452257016386), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3603988924452,3620746073267)⟩,⟨powerIntervalFromScaled (148816339162009051/250000000000000000:ℚ) (4697196620184,4702256756265), powerIntervalFromScaled (628706687130296449/1000000000000000000:ℚ) (5086455383040,5091357235726)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4697785768493,4713945991412), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4883925834319,4899860845309)⟩,⟨powerIntervalFromScaled (480867387887340109/1000000000000000000:ℚ) (3442162815457,3447397648834), powerIntervalFromScaled (515330374154377007/1000000000000000000:ℚ) (3807308275974,3812550661242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791)⟩,⟨powerIntervalFromScaled (635162797439140109/1000000000000000000:ℚ) (5162715909008,5167581675418), powerIntervalFromScaled (666187240950177007/1000000000000000000:ℚ) (5534095901470,5538763422873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3603988924452,3620746073267), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3776853632170,3793606582536)⟩,⟨powerIntervalFromScaled (591492814164640109/1000000000000000000:ℚ) (4653897480911,4658972450831), powerIntervalFromScaled (624710058558477007/1000000000000000000:ℚ) (5039425270522,5044348567469)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4883925834319,4899860845309), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5074018010938,5089689791069)⟩,⟨powerIntervalFromScaled (118698345143504523/250000000000000000:ℚ) (3379013184589,3384241268787), powerIntervalFromScaled (63620397280352571/125000000000000000:ℚ) (3738980468392,3744225387238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617)⟩,⟨powerIntervalFromScaled (158146230704804523/250000000000000000:ℚ) (5132223016432,5137103405833), powerIntervalFromScaled (82916764011277571/125000000000000000:ℚ) (5499605906338,5504293371600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3776853632170,3793606582536), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3954144974678,3970856268615)⟩,⟨powerIntervalFromScaled (146669183204854523/250000000000000000:ℚ) (4598804225302,4603897239313), powerIntervalFromScaled (77458799807215071/125000000000000000:ℚ) (4980316963780,4985266324995)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5074018010938,5089689791069), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5268076041467,5283445757937)⟩,⟨powerIntervalFromScaled (467726539750878621/1000000000000000000:ℚ) (3306004458889,3311222641796), powerIntervalFromScaled (489847089672827/976562500000000:ℚ) (3660486370452,3665732001763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944)⟩,⟨powerIntervalFromScaled (629026657150178621/1000000000000000000:ℚ) (5090226530125,5095126636387), powerIntervalFromScaled (20609432437264839/31250000000000000:ℚ) (5453386054495,5458099763082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3954144974678,3970856268615), powerIntervalFromScaled (137623675727/205579776000:ℚ) (4135881451911,4152512555919)⟩,⟨powerIntervalFromScaled (580819859952678621/1000000000000000000:ℚ) (4532082752571,4537196359288), powerIntervalFromScaled (4793677526960741/7812500000000000:ℚ) (4909302384036,4914281737254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5268076041467,5283445757937), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5466113481111,5481141496186)⟩,⟨powerIntervalFromScaled (459670228152084417/1000000000000000000:ℚ) (3223385898246,3228590102354), powerIntervalFromScaled (493254788838562577/1000000000000000000:ℚ) (3572080386707,3577323945769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539)⟩,⟨powerIntervalFromScaled (624491177416784417/1000000000000000000:ℚ) (5036853556458,5041778008053), powerIntervalFromScaled (654693907019762577/1000000000000000000:ℚ) (5395572375464,5400318124378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137623675727/205579776000:ℚ) (4135881451911,4152512555919), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4322081260836,4338592579970)⟩,⟨powerIntervalFromScaled (573925119773684417/1000000000000000000:ℚ) (4453930829026,4459066775398), powerIntervalFromScaled (606474247794162577/1000000000000000000:ℚ) (4826584659396,4831597101047)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5466113481111,5481141496186), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5874179902866,5888402425436)⟩,⟨powerIntervalFromScaled (43006670092431873/100000000000000000:ℚ) (2925503178177,2930631335787), powerIntervalFromScaled (49380969660553903/100000000000000000:ℚ) (3577935412271,3583179204144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539), powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285)⟩,⟨powerIntervalFromScaled (60196537123941873/100000000000000000:ℚ) (4774404706094,4779436984109), powerIntervalFromScaled (65880253562303903/100000000000000000:ℚ) (5444965190946,5449683620903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4322081260836,4338592579970), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4707942211858,4724090998323)⟩,⟨powerIntervalFromScaled (54649784363561873/100000000000000000:ℚ) (4147303596118,4152507988306), powerIntervalFromScaled (60821291863303903/100000000000000000:ℚ) (4846753248650,4851757807367)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5874179902866,5888402425436), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6298322169217,6311571202124)⟩,⟨powerIntervalFromScaled (102060732148444511/250000000000000000:ℚ) (2711789428833,2716836612268), powerIntervalFromScaled (117764528361590939/250000000000000000:ℚ) (3340361218665,3345584344122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146)⟩,⟨powerIntervalFromScaled (146816566147894511/250000000000000000:ℚ) (4605537083194,4610627942267), powerIntervalFromScaled (160799177154290939/250000000000000000:ℚ) (5258108856539,5262927227360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4707942211858,4724090998323), powerIntervalFromScaled (75768131761/102789888000:ℚ) (5111867745210,5127483214510)⟩,⟨powerIntervalFromScaled (131662931838794511/250000000000000000:ℚ) (3929753411997,3934986906263), powerIntervalFromScaled (146920470636790939/250000000000000000:ℚ) (4610285581180,4615374912003)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6298322169217,6311571202124), powerIntervalFromScaled (536919011/642436800:ℚ) (6738642504432,6750743909365)⟩,⟨powerIntervalFromScaled (23907383399080551/62500000000000000:ℚ) (2466506016619,2471430521409), powerIntervalFromScaled (444443457613215623/1000000000000000000:ℚ) (3069037125722,3074207066370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (35544487205049301/62500000000000000:ℚ) (4395121468578,4400272939296), powerIntervalFromScaled (623777706951315623/1000000000000000000:ℚ) (5028473590292,5033401791343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75768131761/102789888000:ℚ) (5111867745210,5127483214510), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5533993572176,5548896911747)⟩,⟨powerIntervalFromScaled (31418927134193051/62500000000000000:ℚ) (3672178764657,3677424440627), powerIntervalFromScaled (563088900013915623/1000000000000000000:ℚ) (4331967304404,4337134197682)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6738642504432,6750743909365), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226912874778512769/500000000000000000:ℚ) (3163861801667,3169054068362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (320202100728662769/500000000000000000:ℚ) (5224889165996,5229724323896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5533993572176,5548896911747), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (287145321391312769/500000000000000000:ℚ) (4458063327106,4463198140824)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (239102922067/500000000000:ℚ) (3414446432216,3419678508476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14834371405554,14861108298916)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (896052074729/2500000000000:ℚ) (2243467772016,2248250580816)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340), powerIntervalFromScaled (574496653/428291200:ℚ) (19025272689409,19081230321355)⟩,⟨powerIntervalFromScaled (343133026757878621/1000000000000000000:ℚ) (2105450090307,2110129561492), powerIntervalFromScaled (727018706670415623/1000000000000000000:ℚ) (6285276559920,6289436851641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15648125617991,15680152408761)⟩,⟨powerIntervalFromScaled (36820019424378621/1000000000000000000:ℚ) (81531954784,82092601637), powerIntervalFromScaled (386910915411015623/1000000000000000000:ℚ) (2507872737965,2512820280270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14834371405554,14861108298916), powerIntervalFromScaled (15788353/12092928:ℚ) (17931381068961,17979259206512)⟩,⟨powerIntervalFromScaled (224128256099978621/1000000000000000000:ℚ) (1132191063078,1135710913834), powerIntervalFromScaled (616821595186115623/1000000000000000000:ℚ) (4947001274633,4951964887117)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (19025272689409,19081230321355), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20631112630003,20699450971722)⟩,⟨powerIntervalFromScaled (118072950267018619/200000000000000000:ℚ) (4640974640267,4646053926471), powerIntervalFromScaled (101490107355865071/125000000000000000:ℚ) (7382369068449,7385562233667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15648125617991,15680152408761), powerIntervalFromScaled (5471091013/4282912000:ℚ) (17095160649285,17137068561768)⟩,⟨powerIntervalFromScaled (50530008838658619/200000000000000000:ℚ) (1348022611249,1351877306886), powerIntervalFromScaled (56960327231440071/125000000000000000:ℚ) (3182735684237,3187931907434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17931381068961,17979259206512), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19600098153250,19660418526624)⟩,⟨powerIntervalFromScaled (96195117858058619/200000000000000000:ℚ) (3443291071982,3448526010839), powerIntervalFromScaled (88502201792140071/125000000000000000:ℚ) (6047432526742,6051768027049)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20631112630003,20699450971722), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (172071596633091113/250000000000000000:ℚ) (5803515914932,5808017254819), powerIntervalFromScaled (232083442975437687/250000000000000000:ℚ) (8973403287274,8974788403818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (17095160649285,17137068561768), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (83672797115141113/250000000000000000:ℚ) (2030424623925,2035042559780), powerIntervalFromScaled (138960579004387687/250000000000000000:ℚ) (4251000466341,4256185210706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19600098153250,19660418526624), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385)⟩,⟨powerIntervalFromScaled (146296234714266113/250000000000000000:ℚ) (4581780713612,4586879113535), powerIntervalFromScaled (207935615885187687/250000000000000000:ℚ) (7646348953122,7649273350755)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (443741869/302323200:ℚ) (23173042707966,23262139262038)⟩,⟨powerIntervalFromScaled (410437643177397831/500000000000000000:ℚ) (7501262111350,7504335862073), powerIntervalFromScaled (953096135023096209/1000000000000000000:ℚ) (9324168028739,9325097772912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19396741635166,19455509612210)⟩,⟨powerIntervalFromScaled (225642399330147831/500000000000000000:ℚ) (3138091759260,3143278364507), powerIntervalFromScaled (572433170040296209/1000000000000000000:ℚ) (4437075740433,4442216249899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22255198819581,22336644054590)⟩,⟨powerIntervalFromScaled (362532564260897831/500000000000000000:ℚ) (6260690467253,6264869472714), powerIntervalFromScaled (860546614278296209/1000000000000000000:ℚ) (8035095102342,8037600205921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (23173042707966,23262139262038), powerIntervalFromScaled (6394618467/4282912000:ℚ) (24056105249580,24152721302110)⟩,⟨powerIntervalFromScaled (869755648049594803/1000000000000000000:ℚ) (8160650388384,8163014286947), powerIntervalFromScaled (1007137322301642527/1000000000000000000:ℚ) (10103983780402,10104132928977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19396741635166,19455509612210), powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880)⟩,⟨powerIntervalFromScaled (492125540769594803/1000000000000000000:ℚ) (3560174583949,3565417627408), powerIntervalFromScaled (618273489678642527/1000000000000000000:ℚ) (4963971878963,4968928271821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22255198819581,22336644054590), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23181072759295,23270237001885)⟩,⟨powerIntervalFromScaled (777971259211094803/1000000000000000000:ℚ) (6937056330537,6940672168549), powerIntervalFromScaled (918888892279142527/1000000000000000000:ℚ) (8840729784977,8842282096223)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (24056105249580,24152721302110), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24504373158658,24604863804180)⟩,⟨powerIntervalFromScaled (469140837387563413/500000000000000000:ℚ) (9113810790239,9115015926088), powerIntervalFromScaled (253693206319510317/250000000000000000:ℚ) (10215596974329,10215907915925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20606964557860,20675112346342)⟩,⟨powerIntervalFromScaled (276292254878663413/500000000000000000:ℚ) (4214757042692,4219949068438), powerIntervalFromScaled (155449419873560317/250000000000000000:ℚ) (5005240388220,5010178880405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23181072759295,23270237001885), powerIntervalFromScaled (304574729267/205579776000:ℚ) (23651708484791,23744862132257)⟩,⟨powerIntervalFromScaled (425389212873313413/500000000000000000:ℚ) (7902585326283,7905236426479), powerIntervalFromScaled (232193164521435317/250000000000000000:ℚ) (8979583428288,8980960688270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24504373158658,24604863804180), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24957141781122,25061584261681)⟩,⟨powerIntervalFromScaled (962681690026113803/1000000000000000000:ℚ) (9461076867083,9461823737668), powerIntervalFromScaled (520342794397350169/500000000000000000:ℚ) (10597222649301,10598099842579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20606964557860,20675112346342), powerIntervalFromScaled (36074805763/25697472000:ℚ) (21019229096052,21090647820789)⟩,⟨powerIntervalFromScaled (572940829946313803/1000000000000000000:ℚ) (4442808706819,4447947674445), powerIntervalFromScaled (321795972352750169/500000000000000000:ℚ) (5262815917663,5267631885620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304574729267/205579776000:ℚ) (23651708484791,23744862132257), powerIntervalFromScaled (153678623413/102789888000:ℚ) (24127488687199,24224719183771)⟩,⟨powerIntervalFromScaled (877415222639413803/1000000000000000000:ℚ) (8265544154490,8267787975078), powerIntervalFromScaled (478499540501850169/500000000000000000:ℚ) (9379837620783,9380693348020)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24957141781122,25061584261681), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25414418271664,25522890335439)⟩,⟨powerIntervalFromScaled (986881943726195751/1000000000000000000:ℚ) (9809493287393,9809762143229), powerIntervalFromScaled (42656221392995339/40000000000000000:ℚ) (10980304556558,10981769918316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (21019229096052,21090647820789), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21435934839954,21510697558247)⟩,⟨powerIntervalFromScaled (593090675219195751/1000000000000000000:ℚ) (4672221492621,4677290254651), powerIntervalFromScaled (26607450284227339/40000000000000000:ℚ) (5521987830552,5526662388421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (24127488687199,24224719183771), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24608422263500,24709817681290)⟩,⟨powerIntervalFromScaled (903916634333895751/1000000000000000000:ℚ) (8631686821939,8633496801971), powerIntervalFromScaled (39403930776399339/40000000000000000:ℚ) (9783678759122,9783983643386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25414418271664,25522890335439), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25876209736890,25988789635428)⟩,⟨powerIntervalFromScaled (505439967988029513/500000000000000000:ℚ) (10158644159068,10158872323670), powerIntervalFromScaled (1091929940525386741/1000000000000000000:ℚ) (11364649224035,11366723891599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21435934839954,21510697558247), powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174)⟩,⟨powerIntervalFromScaled (306515796402529513/500000000000000000:ℚ) (4902787443070,4907769474828), powerIntervalFromScaled (686577942899986741/1000000000000000000:ℚ) (5782544732177,5787059657484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24608422263500,24709817681290), powerIntervalFromScaled (39115285243/25697472000:ℚ) (25094518045671,25200167080940)⟩,⟨powerIntervalFromScaled (465140167579829513/500000000000000000:ℚ) (9000823821224,9002174033034), powerIntervalFromScaled (1013067685076586741/1000000000000000000:ℚ) (10190638595168,10190913205478)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25876209736890,25988789635428), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26342523236035,26459289721517)⟩,⟨powerIntervalFromScaled (1034673228182337611/1000000000000000000:ℚ) (10508287462440,10509030913117), powerIntervalFromScaled (558628075322947427/500000000000000000:ℚ) (11750067723078,11752772057328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22282700172596,22364372166404)⟩,⟨powerIntervalFromScaled (632761190505837611/1000000000000000000:ℚ) (5134306228981,5139185627564), powerIntervalFromScaled (353882197567297427/500000000000000000:ℚ) (6044282351541,6048620084195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (25094518045671,25200167080940), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25585784801733,25695776771217)⟩,⟨powerIntervalFromScaled (956504059060437611/1000000000000000000:ℚ) (9372771134478,9373636283254), powerIntervalFromScaled (520452427807947427/500000000000000000:ℚ) (10600470481113,10601352578791)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26342523236035,26459289721517), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26577377941559,26696267408292)⟩,⟨powerIntervalFromScaled (267466152518748589/250000000000000000:ℚ) (11032148634912,11033695078392), powerIntervalFromScaled (559284252346871373/500000000000000000:ℚ) (11770148560825,11772886202045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22282700172596,22364372166404), powerIntervalFromScaled (49615595537/34263296000:ℚ) (22497179022507,22580624820236)⟩,⟨powerIntervalFromScaled (165970575932773589/250000000000000000:ℚ) (5506227463583,5510911123758), powerIntervalFromScaled (353502122944071373/500000000000000000:ℚ) (6034828801151,6039173218950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25585784801733,25695776771217), powerIntervalFromScaled (126838423313/82231910400:ℚ) (25833360017747,25945557141018)⟩,⟨powerIntervalFromScaled (248547691661198589/250000000000000000:ℚ) (9915493835392,9915613739354), powerIntervalFromScaled (521748738983171373/500000000000000000:ℚ) (10638896582840,10639836813813)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26577377941559,26696267408292), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26813365781665,26934398104215)⟩,⟨powerIntervalFromScaled (540872455359761281/500000000000000000:ℚ) (11210788541193,11212617025999), powerIntervalFromScaled (1130939734739049667/1000000000000000000:ℚ) (11959971036897,11963025933853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49615595537/34263296000:ℚ) (22497179022507,22580624820236), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058)⟩,⟨powerIntervalFromScaled (336862509407161281/500000000000000000:ℚ) (5625540582869,5630153749672), powerIntervalFromScaled (717301230923349667/1000000000000000000:ℚ) (6163279808401,6167531601509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126838423313/82231910400:ℚ) (25833360017747,25945557141018), powerIntervalFromScaled (159243658531/102789888000:ℚ) (26082231236783,26196656074064)⟩,⟨powerIntervalFromScaled (503671559169161281/500000000000000000:ℚ) (10106987009215,10107140488251), powerIntervalFromScaled (1057165531723949667/1000000000000000000:ℚ) (10842191738877,10843442810498)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26813365781665,26934398104215), powerIntervalFromScaled (9524489317/6046464000:ℚ) (27050487625746,27173682740504)⟩,⟨powerIntervalFromScaled (1093572946587953307/1000000000000000000:ℚ) (11389530702089,11391645461652), powerIntervalFromScaled (114325973138918327/100000000000000000:ℚ) (12149947737694,12153324459827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22929488248839,23016537893419)⟩,⟨powerIntervalFromScaled (683513842395253307/1000000000000000000:ℚ) (5744992510673,5749531491970), powerIntervalFromScaled (72754524668068327/100000000000000000:ℚ) (6291908316066,6296063536544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (26082231236783,26196656074064), powerIntervalFromScaled (639757151683/411159552000:ℚ) (26332399537310,26449074725370)⟩,⟨powerIntervalFromScaled (1020459492099753307/1000000000000000000:ℚ) (10298971276424,10299404214441), powerIntervalFromScaled (107079892987578327/100000000000000000:ℚ) (11046165158394,11047733582927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (27050487625746,27173682740504), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27288744340359,27414122245380)⟩,⟨powerIntervalFromScaled (1105348431883308739/1000000000000000000:ℚ) (11568353812846,11570758988860), powerIntervalFromScaled (1155528187867713289/1000000000000000000:ℚ) (12340056695652,12343759717525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22929488248839,23016537893419), powerIntervalFromScaled (25132623737/17131648000:ℚ) (23147320471115,23236200288435)⟩,⟨powerIntervalFromScaled (693248494192608739/1000000000000000000:ℚ) (5864560630027,5869021811487), powerIntervalFromScaled (737735992173213289/1000000000000000000:ℚ) (6420691169851,6424745950757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (639757151683/411159552000:ℚ) (26332399537310,26449074725370), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26583865993986,26702814245925)⟩,⟨powerIntervalFromScaled (1033539623039708739/1000000000000000000:ℚ) (10491545372847,10492263766449), powerIntervalFromScaled (1084397387922213289/1000000000000000000:ℚ) (11250795183806,11252687392030)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27288744340359,27414122245380), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27528136789252,27655717544092)⟩,⟨powerIntervalFromScaled (1117071084060206387/1000000000000000000:ℚ) (11747236809736,11749936452449), powerIntervalFromScaled (1167744800889032937/1000000000000000000:ℚ) (12530276181606,12534309883159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (23147320471115,23236200288435), powerIntervalFromScaled (151445394359/102789888000:ℚ) (23366272324644,23457001233815)⟩,⟨powerIntervalFromScaled (702928697135806387/1000000000000000000:ℚ) (5984222681094,5988602525979), powerIntervalFromScaled (747873169861332937/1000000000000000000:ℚ) (6549605563144,6553556118332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26583865993986,26702814245925), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26836631677693,26957875782717)⟩,⟨powerIntervalFromScaled (1046583249422906387/1000000000000000000:ℚ) (10684688398480,10685698164996), powerIntervalFromScaled (1097960624751532937/1000000000000000000:ℚ) (11456060420695,11458282761977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27528136789252,27655717544092), powerIntervalFromScaled (819326371/513949440:ℚ) (27768665833379,27898469558932)⟩,⟨powerIntervalFromScaled (1128740623753582697/1000000000000000000:ℚ) (11926158864727,11929156933242), powerIntervalFromScaled (1179909270580131223/1000000000000000000:ℚ) (12720584699596,12724953366409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (23366272324644,23457001233815), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887)⟩,⟨powerIntervalFromScaled (712554177292782697/1000000000000000000:ℚ) (6103956749806,6108251798731), powerIntervalFromScaled (757956485575631223/1000000000000000000:ℚ) (6678629026258,6682471650172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26836631677693,26957875782717), powerIntervalFromScaled (16202617609/10278988800:ℚ) (27090697655559,27214260478769)⟩,⟨powerIntervalFromScaled (1059590112597682697/1000000000000000000:ℚ) (10878379713830,10879686691416), powerIntervalFromScaled (1111488362563831223/1000000000000000000:ℚ) (11661939730475,11664498472843)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27768665833379,27898469558932), powerIntervalFromScaled (164514926137/102789888000:ℚ) (28010332330924,28142379209263)⟩,⟨powerIntervalFromScaled (228071354941762051/200000000000000000:ℚ) (12105099380356,12108399742932), powerIntervalFromScaled (1192021300405469573/1000000000000000000:ℚ) (12910960981883,12915668805446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23807538581818,23902022689622)⟩,⟨powerIntervalFromScaled (144424932760362051/200000000000000000:ℚ) (6223741257120,6227948127809), powerIntervalFromScaled (767985648441369573/1000000000000000000:ℚ) (6807739416235,6811470483682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (27090697655559,27214260478769), powerIntervalFromScaled (650887221919/411159552000:ℚ) (27346064990995,27471969473169)⟩,⟨powerIntervalFromScaled (214511991385362051/200000000000000000:ℚ) (11072598932622,11074208880386), powerIntervalFromScaled (1124980326796069573/1000000000000000000:ℚ) (11868412223362,11871313553592)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (28010332330924,28142379209263), powerIntervalFromScaled (27527429679/17131648000:ℚ) (28253137137320,28387447411535)⟩,⟨powerIntervalFromScaled (230383852742881309/200000000000000000:ℚ) (12284037984814,12287644419175), powerIntervalFromScaled (1204080597094492597/1000000000000000000:ℚ) (13101383984169,13106435062162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23807538581818,23902022689622), powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663)⟩,⟨powerIntervalFromScaled (146327977760761309/200000000000000000:ℚ) (6343554948844,6347670335872), powerIntervalFromScaled (777960370807292597/1000000000000000000:ℚ) (6936914907205,6940530873119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (27346064990995,27471969473169), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27602734743718,27731003901096)⟩,⟨powerIntervalFromScaled (217098505944301309/200000000000000000:ℚ) (11267325914861,11269244512984), powerIntervalFromScaled (1138436246050592597/1000000000000000000:ℚ) (12075457251678,12078707275383)⟩⟩])

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (28253137137320,28387447411535), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28497081105267,28633675079306)⟩,⟨powerIntervalFromScaled (1163427820536498087/1000000000000000000:ℚ) (12462954527217,12466870720873), powerIntervalFromScaled (1216086870571104853/1000000000000000000:ℚ) (13291832881006,13297231217576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663), powerIntervalFromScaled (154044002107/102789888000:ℚ) (24253294301478,24351610055350)⟩,⟨powerIntervalFromScaled (741099587377398087/1000000000000000000:ℚ) (6463376886001,6467397560521), powerIntervalFromScaled (787880368175504853/1000000000000000000:ℚ) (7066133981235,7069631380434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27602734743718,27731003901096), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27860707969782,27991364893857)⟩,⟨powerIntervalFromScaled (1098387581176298087/1000000000000000000:ℚ) (11462540760185,11464773610049), powerIntervalFromScaled (1151855852026204853/1000000000000000000:ℚ) (12283054403456,12286659145182)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (183/256:ℚ) (4778201647734,4794268607169)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28497081105267,28633675079306), powerIntervalFromScaled (110759370653/68526592000:ℚ) (28619480540550,28757223997457)⟩,⟨powerIntervalFromScaled (1181373233964859039/1000000000000000000:ℚ) (12743548216052,12747957577730), powerIntervalFromScaled (1215655921305028529/1000000000000000000:ℚ) (13284982121311,13290367898445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (24253294301478,24351610055350), powerIntervalFromScaled (308737656151/205579776000:ℚ) (24365435558392,24464721228581)⟩,⟨powerIntervalFromScaled (756994553585959039/1000000000000000000:ℚ) (6666286385224,6670139488654), powerIntervalFromScaled (786405644417428529/1000000000000000000:ℚ) (7046876781340,7050392065062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27860707969782,27991364893857), powerIntervalFromScaled (1315687031633/822319104000:ℚ) (27990183714340,28122043204530)⟩,⟨powerIntervalFromScaled (1117735920416359039/1000000000000000000:ℚ) (11757407623583,11760124126434), powerIntervalFromScaled (1152137842012328529/1000000000000000000:ℚ) (12287428550597,12291040820610)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4778201647734,4794268607169), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (28619480540550,28757223997457), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28742165084754,28881063123268)⟩,⟨powerIntervalFromScaled (5935610606921519/5000000000000000:ℚ) (12833849509118,12838419471148), powerIntervalFromScaled (610791645356742277/500000000000000000:ℚ) (13379305677909,13384864820374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (308737656151/205579776000:ℚ) (24365435558392,24464721228581), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742)⟩,⟨powerIntervalFromScaled (3808588115842519/5000000000000000:ℚ) (6726957172865,6730758451821), powerIntervalFromScaled (395644407980442277/500000000000000000:ℚ) (7110705066123,7114160785087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1315687031633/822319104000:ℚ) (27990183714340,28122043204530), powerIntervalFromScaled (164808693649/102789888000:ℚ) (28119985721608,28253053578910)⟩,⟨powerIntervalFromScaled (5620962193816519/5000000000000000:ℚ) (11856323780722,11859204910929), powerIntervalFromScaled (579391168138842277/500000000000000000:ℚ) (12390636715688,12394427260000)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (185/256:ℚ) (4893841267106,4909763366775)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28742165084754,28881063123268), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28865134843710,29005192570130)⟩,⟨powerIntervalFromScaled (47714296134702001/40000000000000000:ℚ) (12924135381417,12928866824410), powerIntervalFromScaled (1227497215037265429/1000000000000000000:ℚ) (13473622837413,13479356283995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742), powerIntervalFromScaled (12401478401/8223191040:ℚ) (24590561652811,24691801617081)⟩,⟨powerIntervalFromScaled (30657067681282001/40000000000000000:ℚ) (6787619370523,6791368053469), powerIntervalFromScaled (796158119732365429/1000000000000000000:ℚ) (7174531433418,7177926773811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (28119985721608,28253053578910), powerIntervalFromScaled (1321252066751/822319104000:ℚ) (28250114122575,28384396157332)⟩,⟨powerIntervalFromScaled (45225578682118001/40000000000000000:ℚ) (11955352543238,11958399669782), powerIntervalFromScaled (1165417573757465429/1000000000000000000:ℚ) (12493969885457,12497940151068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4893841267106,4909763366775), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28865134843710,29005192570130), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28988389923076,29129612451259)⟩,⟨powerIntervalFromScaled (149822380887882353/125000000000000000:ℚ) (13014403387113,13019297180471), powerIntervalFromScaled (616698829637811743/500000000000000000:ℚ) (13567931082198,13573839760156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12401478401/8223191040:ℚ) (24590561652811,24691801617081), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24703546714747,24805771072646)⟩,⟨powerIntervalFromScaled (96390216001644853/125000000000000000:ℚ) (6848270467690,6851965792614), powerIntervalFromScaled (400506760707161743/500000000000000000:ℚ) (7238353307846,7241687465680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1321252066751/822319104000:ℚ) (28250114122575,28384396157332), powerIntervalFromScaled (132403458431/82231910400:ℚ) (28380569048007,28516071079897)⟩,⟨powerIntervalFromScaled (142134621873694853/125000000000000000:ℚ) (12054491504368,12057705986392), powerIntervalFromScaled (586021761069711743/500000000000000000:ℚ) (12597425597071,12601577020933)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (187/256:ℚ) (5010990861153,5026753561313)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28988389923076,29129612451259), powerIntervalFromScaled (19698630571/12092928000:ℚ) (29111930428348,29254322879691)⟩,⟨powerIntervalFromScaled (1204287019951894303/1000000000000000000:ℚ) (13104651093144,13109708095081), powerIntervalFromScaled (1239284588610990953/1000000000000000000:ℚ) (13662227907355,13668312732437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24703546714747,24805771072646), powerIntervalFromScaled (103778754633/68526592000:ℚ) (24816813269139,24920026862283)⟩,⟨powerIntervalFromScaled (775802699118994303/1000000000000000000:ℚ) (6908907971467,6912549185862), powerIntervalFromScaled (805854986870190953/1000000000000000000:ℚ) (7302168131458,7305440312552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (28380569048007,28516071079897), powerIntervalFromScaled (1326817101869/822319104000:ℚ) (28511350628446,28648078486468)⟩,⟨powerIntervalFromScaled (1143504932444994303/1000000000000000000:ℚ) (12153738270891,12157121457706), powerIntervalFromScaled (1178660149288690953/1000000000000000000:ℚ) (12701001401113,12705335410135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5010990861153,5026753561313), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (29111930428348,29254322879691), powerIntervalFromScaled (83881592911/51394944000:ℚ) (29235756464853,29379323968288)⟩,⟨powerIntervalFromScaled (151247661180821023/125000000000000000:ℚ) (13194876079108,13200097136671), powerIntervalFromScaled (1245157968407437343/1000000000000000000:ℚ) (13756510820571,13762772697037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103778754633/68526592000:ℚ) (24816813269139,24920026862283), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639)⟩,⟨powerIntervalFromScaled (97558696690708523/125000000000000000:ℚ) (6969529406336,6973115767180), powerIntervalFromScaled (810682482142537343/1000000000000000000:ℚ) (7365973363507,7369182783466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1326817101869/822319104000:ℚ) (28511350628446,28648078486468), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28642458994212,28780418516674)⟩,⟨powerIntervalFromScaled (143740413682046023/125000000000000000:ℚ) (12253090462950,12256643694048), powerIntervalFromScaled (1185267423246037343/1000000000000000000:ℚ) (12804694861415,12809212872474)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (189/256:ℚ) (5129653680708,5145242249172)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (29235756464853,29379323968288), powerIntervalFromScaled (112058674527/68526592000:ℚ) (29359868137755,29504615829739)⟩,⟨powerIntervalFromScaled (303915455822105683/250000000000000000:ℚ) (13285075937128,13290461886219), powerIntervalFromScaled (1251017764208626843/1000000000000000000:ℚ) (13850777342009,13857217162650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639), powerIntervalFromScaled (312635567773/205579776000:ℚ) (25044191302062,25149397922159)⟩,⟨powerIntervalFromScaled (196280579893955683/250000000000000000:ℚ) (7030132313915,7033663087655), powerIntervalFromScaled (815495973450626843/1000000000000000000:ℚ) (7429766480214,7432912364416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28642458994212,28780418516674), powerIntervalFromScaled (1332382136987/822319104000:ℚ) (28773894275405,28913091309910)⟩,⟨powerIntervalFromScaled (289083019056080683/250000000000000000:ℚ) (12352545713883,12356270318945), powerIntervalFromScaled (1191865312225726843/1000000000000000000:ℚ) (12908503554894,12913206974840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5129653680708,5145242249172), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (29359868137755,29504615829739), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29484265552051,29630198576556)⟩,⟨powerIntervalFromScaled (152666073668373787/125000000000000000:ℚ) (13375248271750,13380799937148), powerIntervalFromScaled (314215985433959887/250000000000000000:ℚ) (13945025004192,13951643650348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312635567773/205579776000:ℚ) (25044191302062,25149397922159), powerIntervalFromScaled (10442840657/6852659200:ℚ) (25158303003509,25264513431093)⟩,⟨powerIntervalFromScaled (98720113222211287/125000000000000000:ℚ) (7090714252753,7094188715277), powerIntervalFromScaled (205073856797384887/250000000000000000:ℚ) (7493544974562,7496626558136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332382136987/822319104000:ℚ) (28773894275405,28913091309910), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28905656601904,29046097005336)⟩,⟨powerIntervalFromScaled (145341400388998787/125000000000000000:ℚ) (12452101670079,12455998968984), powerIntervalFromScaled (299613446153459887/250000000000000000:ℚ) (13012425071393,13017315297061)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (191/256:ℚ) (5249832948906,5265232462359)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29484265552051,29630198576556), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29608948812576,29756072321078)⟩,⟨powerIntervalFromScaled (1226981555657337929/1000000000000000000:ℚ) (13465390699818,13471108895194), powerIntervalFromScaled (315674116721613597/250000000000000000:ℚ) (14039251351889,14046049693470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (25158303003509,25264513431093), powerIntervalFromScaled (313934871647/205579776000:ℚ) (25272696643245,25379915751489)⟩,⟨powerIntervalFromScaled (794385300803137929/1000000000000000000:ℚ) (7151272798100,7154690234724), powerIntervalFromScaled (206270202481888597/250000000000000000:ℚ) (7557306356077,7560322883882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28905656601904,29046097005336), powerIntervalFromScaled (267589434421/164463820800:ℚ) (29037746103367,29179435741883)⟩,⟨powerIntervalFromScaled (1169120660642637929/1000000000000000000:ℚ) (12551755990801,12555827293638), powerIntervalFromScaled (301258202241738597/250000000000000000:ℚ) (13116457013536,13121535431751)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5249832948906,5265232462359), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29608948812576,29756072321078), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29733918023998,29882237175471)⟩,⟨powerIntervalFromScaled (308155172604690771/250000000000000000:ℚ) (13555500850355,13561386378304), powerIntervalFromScaled (634257652865959643/500000000000000000:ℚ) (14133453942002,14140432837507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313934871647/205579776000:ℚ) (25272696643245,25379915751489), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199)⟩,⟨powerIntervalFromScaled (199748868371415771/250000000000000000:ℚ) (7211805541691,7215165247136), powerIntervalFromScaled (414926044202359643/500000000000000000:ℚ) (7621048150617,7623998877227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267589434421/164463820800:ℚ) (29037746103367,29179435741883), powerIntervalFromScaled (20948901401/12848736000:ℚ) (29170162909236,29313107658247)⟩,⟨powerIntervalFromScaled (293875104874465771/250000000000000000:ℚ) (12651506348034,12655752955112), powerIntervalFromScaled (605801177004759643/500000000000000000:ℚ) (13220596996557,13225864984144)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (193/256:ℚ) (5371531861711,5386727207004)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29733918023998,29882237175471), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29859173290827,30008693251727)⟩,⟨powerIntervalFromScaled (309561490498291481/250000000000000000:ℚ) (13645576364461,13651630016516), powerIntervalFromScaled (159290053064509049/125000000000000000:ℚ) (14227630343455,14234790639992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199), powerIntervalFromScaled (105078058507/68526592000:ℚ) (25502330181356,25611581301880)⟩,⟨powerIntervalFromScaled (200897848204816481/250000000000000000:ℚ) (7272310091548,7275611369919), powerIntervalFromScaled (104326153691421549/125000000000000000:ℚ) (7684767900175,7687652089859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (29170162909236,29313107658247), powerIntervalFromScaled (1343512207223/822319104000:ℚ) (29302907148734,29447112892897)⟩,⟨powerIntervalFromScaled (295467612629241481/250000000000000000:ℚ) (12751350426347,12755773628203), powerIntervalFromScaled (152270298579134049/125000000000000000:ℚ) (13324842648172,13330301571965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5371531861711,5386727207004), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29859173290827,30008693251727), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29984714717405,30135440661669)⟩,⟨powerIntervalFromScaled (1243857338903581173/1000000000000000000:ℚ) (13735614895200,13741837451856), powerIntervalFromScaled (1280111789653612241/1000000000000000000:ℚ) (14321778137089,14329120670398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105078058507/68526592000:ℚ) (25502330181356,25611581301880), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991)⟩,⟨powerIntervalFromScaled (808173027956481173/1000000000000000000:ℚ) (7332784071769,7336026236534), powerIntervalFromScaled (839352200385812241/1000000000000000000:ℚ) (7748463162675,7751280089374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1343512207223/822319104000:ℚ) (29302907148734,29447112892897), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29435978950865,29581451584070)⟩,⟨powerIntervalFromScaled (1188230724694281173/1000000000000000000:ℚ) (12851285922727,12855887000141), powerIntervalFromScaled (1224712881893712241/1000000000000000000:ℚ) (13429191608416,13434842825265)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (195/256:ℚ) (5494753588423,5509729463845)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29984714717405,30135440661669), powerIntervalFromScaled (113357978401/68526592000:ℚ) (30110542407916,30262479516946)⟩,⟨powerIntervalFromScaled (249890957966432639/200000000000000000:ℚ) (13825614107491,13832006338225), powerIntervalFromScaled (51435574709129781/40000000000000000:ℚ) (14415894915557,14423420510026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991), powerIntervalFromScaled (3723923287/2418585600:ℚ) (25733092802089,25844395521797)⟩,⟨powerIntervalFromScaled (162548069641412639/200000000000000000:ℚ) (7393225122332,7396407496301), powerIntervalFromScaled (33763238728533781/40000000000000000:ℚ) (7812131511783,7814880459094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29435978950865,29581451584070), powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29569378444421,29716123869774)⟩,⟨powerIntervalFromScaled (238916242635632639/200000000000000000:ℚ) (12951310546443,12956090770445), powerIntervalFromScaled (49250152120441781/40000000000000000:ℚ) (13533641529507,13539486386290)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5494753588423,5509729463845), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (30110542407916,30262479516946), powerIntervalFromScaled (17036179357/10278988800:ℚ) (30236656466380,30389809929037)⟩,⟨powerIntervalFromScaled (1255038283619043383/1000000000000000000:ℚ) (13915571678000,13922134341298), powerIntervalFromScaled (1291653125490826713/1000000000000000000:ℚ) (14509978283211,14517687751899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3723923287/2418585600:ℚ) (25733092802089,25844395521797), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368)⟩,⟨powerIntervalFromScaled (817293323036343383/1000000000000000000:ℚ) (7453630898905,7456752814208), powerIntervalFromScaled (848795500423926713/1000000000000000000:ℚ) (7875770536714,7878450797868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29569378444421,29716123869774), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29703105757974,29851129887789)⟩,⟨powerIntervalFromScaled (1200921887269543383/1000000000000000000:ℚ) (13051422018905,13056382650787), powerIntervalFromScaled (1237785121366026713/1000000000000000000:ℚ) (13638190075707,13644229909334)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (197/256:ℚ) (5619501272177,5634242188702)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (30236656466380,30389809929037), powerIntervalFromScaled (341373239077/205579776000:ℚ) (30363056996659,30517432009250)⟩,⟨powerIntervalFromScaled (630303894630132081/500000000000000000:ℚ) (14005485295037,14012219138412), powerIntervalFromScaled (1297403029857914823/1000000000000000000:ℚ) (14604025856008,14611920000664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368), powerIntervalFromScaled (317832783269/205579776000:ℚ) (25964985388188,26078359356581)⟩,⟨powerIntervalFromScaled (410915961031682081/500000000000000000:ℚ) (7513999072645,7517059870712), powerIntervalFromScaled (853495764591014823/1000000000000000000:ℚ) (7939377842049,7941988719889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29703105757974,29851129887789), powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29837161019884,29986469775671)⟩,⟨powerIntervalFromScaled (603626359209832081/500000000000000000:ℚ) (13151618073512,13156760364837), powerIntervalFromScaled (1244306806500014823/1000000000000000000:ℚ) (13742834923183,13749071060612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5619501272177,5634242188702), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (30363056996659,30517432009250), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30489744102452,30645345868726)⟩,⟨powerIntervalFromScaled (1266163275907025761/1000000000000000000:ℚ) (14095352658462,14102258418477), powerIntervalFromScaled (1303139047910471887/1000000000000000000:ℚ) (14698035261411,14706114872497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317832783269/205579776000:ℚ) (25964985388188,26078359356581), powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119)⟩,⟨powerIntervalFromScaled (826356115059925761/1000000000000000000:ℚ) (7574327330029,7577326361565), powerIntervalFromScaled (858181728449771887/1000000000000000000:ℚ) (8002951047554,8005491854518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29837161019884,29986469775671), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29971544358297,30122143670744)⟩,⟨powerIntervalFromScaled (1213573678229525761/1000000000000000000:ℚ) (13251896455529,13257221648145), powerIntervalFromScaled (1250818828112271887/1000000000000000000:ℚ) (13847573759868,13854007518109)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (199/256:ℚ) (5745778030421,5760268312941)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30489744102452,30645345868726), powerIntervalFromScaled (342672542951/205579776000:ℚ) (30616717887300,30773551618433)⟩,⟨powerIntervalFromScaled (1271704712863156371/1000000000000000000:ℚ) (14185171479568,14192249881859), powerIntervalFromScaled (654430573445675439/500000000000000000:ℚ) (14792004138277,14800269994988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119), powerIntervalFromScaled (106377362381/68526592000:ℚ) (26198008819464,26313473748474)⟩,⟨powerIntervalFromScaled (830865871948456371/1000000000000000000:ℚ) (7634613372660,7637549997626), powerIntervalFromScaled (431426679947725439/500000000000000000:ℚ) (8066487788003,8068957846100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29971544358297,30122143670744), powerIntervalFromScaled (1360207312577/822319104000:ℚ) (30106255901146,30258151710112)⟩,⟨powerIntervalFromScaled (1219884738447656371/1000000000000000000:ℚ) (13352254921942,13357764247993), powerIntervalFromScaled (628660578029625439/500000000000000000:ℚ) (13952404285339,13959036971464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5745778030421,5760268312941), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (30616717887300,30773551618433), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30743978454583,30902049369173)⟩,⟨powerIntervalFromScaled (159654008698074653/125000000000000000:ℚ) (14274939481000,14282191240298), powerIntervalFromScaled (1314569294204754251/1000000000000000000:ℚ) (14885930136780,14894383007064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106377362381/68526592000:ℚ) (26198008819464,26313473748474), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946)⟩,⟨powerIntervalFromScaled (104420145350124653/125000000000000000:ℚ) (7694854917094,7697728504684), powerIntervalFromScaled (867510626982054251/1000000000000000000:ℚ) (8129985713008,8132384353799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360207312577/822319104000:ℚ) (30106255901146,30258151710112), powerIntervalFromScaled (170373728767/102789888000:ℚ) (30241295776151,30394494030652)⟩,⟨powerIntervalFromScaled (153273233871149653/125000000000000000:ℚ) (13452691241335,13458385923271), powerIntervalFromScaled (1263813760352654251/1000000000000000000:ℚ) (14057324210679,14064157121836)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (201/256:ℚ) (5873586955385,5887810743920)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30743978454583,30902049369173), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30871525907525,31030839231580)⟩,⟨powerIntervalFromScaled (16034316445964819/12500000000000000:ℚ) (14364654396644,14372080216799), powerIntervalFromScaled (1320263457414004101/1000000000000000000:ℚ) (14979810918298,14988451558879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946), powerIntervalFromScaled (320431391017/205579776000:ℚ) (26432163972822,26549739636643)⟩,⟨powerIntervalFromScaled (10498024472972319/12500000000000000:ℚ) (7755049694676,7757859623293), powerIntervalFromScaled (872153497920304101/1000000000000000000:ℚ) (8193442486844,8195769051420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (30241295776151,30394494030652), powerIntervalFromScaled (273154469539/164463820800:ℚ) (30376664110820,30531170769016)⟩,⟨powerIntervalFromScaled (15405963097924819/12500000000000000:ℚ) (13553203193753,13559084444341), powerIntervalFromScaled (1270296611157604101/1000000000000000000:ℚ) (14162331258349,14169365681767)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5873586955385,5887810743920), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30871525907525,31030839231580), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30999360349189,31159921316120)⟩,⟨powerIntervalFromScaled (128824442089568843/100000000000000000:ℚ) (14454313971542,14461914545543), powerIntervalFromScaled (265188720848037787/200000000000000000:ℚ) (15073644155330,15082473311727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (26432163972822,26549739636643), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483)⟩,⟨powerIntervalFromScaled (84430822742538843/100000000000000000:ℚ) (7815195451359,7817941108593), powerIntervalFromScaled (175356388215297787/200000000000000000:ℚ) (8256855788289,8259109627251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273154469539/164463820800:ℚ) (30376664110820,30531170769016), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30512361032453,30668182061635)⟩,⟨powerIntervalFromScaled (123875824122518843/100000000000000000:ℚ) (13653788570575,13659857592912), powerIntervalFromScaled (255353935758337787/200000000000000000:ℚ) (14267423162072,14274660375073)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30999360349189,31159921316120), powerIntervalFromScaled (345271150699/205579776000:ℚ) (31127481882484,31289295733092)⟩,⟨powerIntervalFromScaled (80858084696400059/62500000000000000:ℚ) (14543915961796,14551691971798), powerIntervalFromScaled (53264388102431907/40000000000000000:ℚ) (15167427531399,15176445937949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483), powerIntervalFromScaled (321730694891/205579776000:ℚ) (26667451722277,26787157957197)⟩,⟨powerIntervalFromScaled (53047496379737559/62500000000000000:ℚ) (7875289947547,7877970730155), powerIntervalFromScaled (35255836998851907/40000000000000000:ℚ) (8320223310469,8322403783903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30512361032453,30668182061635), powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30648386668136,30805528044716)⟩,⟨powerIntervalFromScaled (77814338966800059/62500000000000000:ℚ) (13754445174407,13760703161930), powerIntervalFromScaled (51329317348927907/40000000000000000:ℚ) (14372597666702,14380038936711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (31127481882484,31289295733092), powerIntervalFromScaled (1695690209/1007744000:ℚ) (31255890610158,31418962592630)⟩,⟨powerIntervalFromScaled (162400011058156523/125000000000000000:ℚ) (14633458134473,14641410251814), powerIntervalFromScaled (267452344081600517/200000000000000000:ℚ) (15261158740964,15270367120842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (26667451722277,26787157957197), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325)⟩,⟨powerIntervalFromScaled (106649634055569023/125000000000000000:ℚ) (7935330957930,7937946271808), powerIntervalFromScaled (177199083655500517/200000000000000000:ℚ) (8383542760687,8385649238144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30648386668136,30805528044716), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30784741144751,30943208854247)⟩,⟨powerIntervalFromScaled (156411320878806523/125000000000000000:ℚ) (13855170818929,13861618955427), powerIntervalFromScaled (257937269313940517/200000000000000000:ℚ) (14477852528112,14485499112665)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (31255890610158,31418962592630), powerIntervalFromScaled (346570454573/205579776000:ℚ) (31384586634805,31548922004702)⟩,⟨powerIntervalFromScaled (1304656591056767097/1000000000000000000:ℚ) (14722938267513,14731067152744), powerIntervalFromScaled (1342899625967431581/1000000000000000000:ℚ) (15354835489332,15364234554576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26903872938980,27025729643218)⟩,⟨powerIntervalFromScaled (857619589329667097/1000000000000000000:ℚ) (7995316271327,7997865531491), powerIntervalFromScaled (890580389819031581/1000000000000000000:ℚ) (8446811860274,8448843720751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30784741144751,30943208854247), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30921424588967,31081224625994)⟩,⟨powerIntervalFromScaled (1257541644516067097/1000000000000000000:ℚ) (13955963328806,13962602788435), powerIntervalFromScaled (1296129888096631581/1000000000000000000:ℚ) (14583185513070,14591038659829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (31384586634805,31548922004702), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31513570058862,31679174079109)⟩,⟨powerIntervalFromScaled (1310098833252736613/1000000000000000000:ℚ) (14812354149649,14820660452553), powerIntervalFromScaled (1348523387576263927/1000000000000000000:ℚ) (15448455492564,15458045944094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26903872938980,27025729643218), powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043)⟩,⟨powerIntervalFromScaled (862027463670236613/1000000000000000000:ℚ) (8055243690536,8057726321096), powerIntervalFromScaled (895150808569663927/1000000000000000000:ℚ) (8510028344448,8511984976360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30921424588967,31081224625994), powerIntervalFromScaled (137968493549/82231910400:ℚ) (31058437127247,31219575495503)⟩,⟨powerIntervalFromScaled (1263782628668936613/1000000000000000000:ℚ) (14056820539550,14063652486840), powerIntervalFromScaled (1302563529215663927/1000000000000000000:ℚ) (14688594399126,14696655345886)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31513570058862,31679174079109), powerIntervalFromScaled (115956586149/68526592000:ℚ) (31642840984612,31809718925490)⟩,⟨powerIntervalFromScaled (328881696382725681/250000000000000000:ℚ) (14901703580316,14910187939931), powerIntervalFromScaled (270826594744520509/200000000000000000:ℚ) (15542016477403,15551799005042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043), powerIntervalFromScaled (324329302639/205579776000:ℚ) (27141428491237,27265455624776)⟩,⟨powerIntervalFromScaled (216605166636325681/250000000000000000:ℚ) (8115111032180,8117526466317), powerIntervalFromScaled (179941328730240509/200000000000000000:ℚ) (8573189962150,8575070763313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (31058437127247,31219575495503), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31195778885849,31358261598101)⟩,⟨powerIntervalFromScaled (317503373092350681/250000000000000000:ℚ) (14157740297417,14164765887288), powerIntervalFromScaled (261797448196740509/200000000000000000:ℚ) (14794076974502,14802346949200)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (31642840984612,31809718925490), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31772399514182,31940556653318)⟩,⟨powerIntervalFromScaled (1320940418509341411/1000000000000000000:ℚ) (14990984369560,14999647414206), powerIntervalFromScaled (1359728353043269711/1000000000000000000:ℚ) (15635516181175,15645491463673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (27141428491237,27265455624776), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210)⟩,⟨powerIntervalFromScaled (870799169171841411/1000000000000000000:ℚ) (8174916126554,8177263806498), powerIntervalFromScaled (904247864332469711/1000000000000000000:ℚ) (8636294475914,8638098853519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31195778885849,31358261598101), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31333449990822,31497283068898)⟩,⟨powerIntervalFromScaled (1276234208633041411/1000000000000000000:ℚ) (14258720459288,14265940837061), powerIntervalFromScaled (1315400994601269711/1000000000000000000:ℚ) (14899631037978,14908111258709)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31772399514182,31940556653318), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31902245749544,32071687371904)⟩,⟨powerIntervalFromScaled (1326339702945473261/1000000000000000000:ℚ) (15080194337962,15089036685259), powerIntervalFromScaled (682654747161370529/500000000000000000:ℚ) (15728952351714,15739121056770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210), powerIntervalFromScaled (325628606513/205579776000:ℚ) (27380119244530,27506336828952)⟩,⟨powerIntervalFromScaled (875162942904373261/1000000000000000000:ℚ) (8234656817493,8236936194497), powerIntervalFromScaled (454387220013770529/500000000000000000:ℚ) (8699339661717,8701067032308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31333449990822,31497283068898), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31471450568012,31636640042785)⟩,⟨powerIntervalFromScaled (1282444750609473261/1000000000000000000:ℚ) (14359758892560,14367175193968), powerIntervalFromScaled (660902380705420529/500000000000000000:ℚ) (15005254398779,15013946073801)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31902245749544,32071687371904), powerIntervalFromScaled (58303119043/34263296000:ℚ) (32032379792518,32203111190396)⟩,⟨powerIntervalFromScaled (332931152433617983/250000000000000000:ℚ) (15169331316549,15178353573445), powerIntervalFromScaled (685438183245958943/500000000000000000:ℚ) (15822322747279,15832685531564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (27380119244530,27506336828952), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423)⟩,⟨powerIntervalFromScaled (219877989808267983/250000000000000000:ℚ) (8294330962222,8296541496538), powerIntervalFromScaled (456643170147308943/500000000000000000:ℚ) (8762323308842,8763973098295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31471450568012,31636640042785), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31609780743058,31776332654438)⟩,⟨powerIntervalFromScaled (322161272895317983/250000000000000000:ℚ) (14460853475039,14468466826241), powerIntervalFromScaled (664099256448058943/500000000000000000:ℚ) (15110944876479,15119849204227)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (32032379792518,32203111190396), powerIntervalFromScaled (70093673239/41115955200:ℚ) (32162801744769,32334828217780)⟩,⟨powerIntervalFromScaled (53483804396328437/40000000000000000:ℚ) (15258393146715,15267595909509), powerIntervalFromScaled (275285787725352233/200000000000000000:ℚ) (15915625136479,15926182645656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423), powerIntervalFromScaled (108975970129/68526592000:ℚ) (27619946061535,27748374179862)⟩,⟨powerIntervalFromScaled (35353847591296437/40000000000000000:ℚ) (8353936431214,8356077592071), powerIntervalFromScaled (183556706966992233/200000000000000000:ℚ) (8825243219751,8826814863249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31609780743058,31776332654438), powerIntervalFromScaled (278719504657/164463820800:ℚ) (31748440641398,31916361038316)⟩,⟨powerIntervalFromScaled (51793408198488437/40000000000000000:ℚ) (14562002094825,14569813612416), powerIntervalFromScaled (266916444136072233/200000000000000000:ℚ) (15216700300885,15225818469983)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (32162801744769,32334828217780), powerIntervalFromScaled (87779504533/51394944000:ℚ) (32293511707809,32466838562877)⟩,⟨powerIntervalFromScaled (1342451174634174201/1000000000000000000:ℚ) (15347377680145,15356761534509), powerIntervalFromScaled (1381967179946187231/1000000000000000000:ℚ) (16008857298177,16019610166924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (27619946061535,27748374179862), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323)⟩,⟨powerIntervalFromScaled (888165606310774201/1000000000000000000:ℚ) (8413471108070,8415542373648), powerIntervalFromScaled (922265993490787231/1000000000000000000:ℚ) (8888097209937,8889590151946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (31748440641398,31916361038316), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31887430388265,32056725328663)⟩,⟨powerIntervalFromScaled (1301015064297074201/1000000000000000000:ℚ) (14663202650225,14671213441254), powerIntervalFromScaled (1340955856524787231/1000000000000000000:ℚ) (15322518511939,15331851701206)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (32293511707809,32466838562877), powerIntervalFromScaled (117255890023/68526592000:ℚ) (32424509783000,32599142334352)⟩,⟨powerIntervalFromScaled (134779277521351357/100000000000000000:ℚ) (15436282778725,15445848299730), powerIntervalFromScaled (346872764953072793/250000000000000000:ℚ) (16102017021440,16112965873474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323), powerIntervalFromScaled (328227214261/205579776000:ℚ) (27860909802145,27991568598677)⟩,⟨powerIntervalFromScaled (89247018070801357/100000000000000000:ℚ) (8472932889370,8474933746776), powerIntervalFromScaled (231683421561197793/250000000000000000:ℚ) (8950883107811,8952296802059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31887430388265,32056725328663), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (32026750108690,32197425659511)⟩,⟨powerIntervalFromScaled (130718464325911357/100000000000000000:ℚ) (14764453049628,14772664211604), powerIntervalFromScaled (336829848082047793/250000000000000000:ℚ) (15428397359620,15437946738089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (117255890023/68526592000:ℚ) (32424509783000,32599142334352), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32555796071550,32731739640705)⟩,⟨powerIntervalFromScaled (270623976616179523/200000000000000000:ℚ) (15525106314483,15534854066621), powerIntervalFromScaled (278600109545505951/200000000000000000:ℚ) (16195102105436,16206247553535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (27860909802145,27991568598677), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615)⟩,⟨powerIntervalFromScaled (179351976999079523/200000000000000000:ℚ) (8532319684557,8534249629798), powerIntervalFromScaled (186237316643705951/200000000000000000:ℚ) (9013598754565,9014932664018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (32026750108690,32197425659511), powerIntervalFromScaled (700972537981/411159552000:ℚ) (32166399927502,32338462164675)⟩,⟨powerIntervalFromScaled (262668783129979523/200000000000000000:ℚ) (14865751211424,14874163832333), powerIntervalFromScaled (270734560024905951/200000000000000000:ℚ) (15534334703838,15544101430760)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32555796071550,32731739640705), powerIntervalFromScaled (353066973943/205579776000:ℚ) (32687370674517,32864630590277)⟩,⟨powerIntervalFromScaled (1358432469802194619/1000000000000000000:ℚ) (15613846169492,15623776706702), powerIntervalFromScaled (174811951666774217/125000000000000000:ℚ) (16288110359375,16299453005401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615), powerIntervalFromScaled (65905303627/41115955200:ℚ) (28103011323492,28235921003643)⟩,⟨powerIntervalFromScaled (901034691323494619/1000000000000000000:ℚ) (8591629415799,8593487953761), powerIntervalFromScaled (116953081833849217/125000000000000000:ℚ) (9076242004047,9077495600883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (32166399927502,32338462164675), powerIntervalFromScaled (82631034913/48371712000:ℚ) (32306379969331,32479834977760)⟩,⟨powerIntervalFromScaled (1319492855397394619/1000000000000000000:ℚ) (14967095063885,14975710222202), powerIntervalFromScaled (170002006510311717/125000000000000000:ℚ) (15640328414339,15650313639198)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (353066973943/205579776000:ℚ) (32687370674517,32864630590277), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32819233692806,32997815291251)⟩,⟨powerIntervalFromScaled (1363730507074195951/1000000000000000000:ℚ) (15702500235813,15712614101503), powerIntervalFromScaled (140397622641338017/100000000000000000:ℚ) (16381039602435,16392580037357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (28103011323492,28235921003643), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090)⟩,⟨powerIntervalFromScaled (905294571971695951/1000000000000000000:ℚ) (8650860017872,8652646662295), powerIntervalFromScaled (94004787099728017/100000000000000000:ℚ) (9138810722651,9139983488238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (32306379969331,32479834977760), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32446690358604,32621544232156)⟩,⟨powerIntervalFromScaled (1325631436555595951/1000000000000000000:ℚ) (15068482545092,15077301309793), powerIntervalFromScaled (136634912050388017/100000000000000000:ℚ) (15746376370611,15756581233136)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32819233692806,32997815291251), powerIntervalFromScaled (177507964877/102789888000:ℚ) (33083825378229,33265066379333)⟩,⟨powerIntervalFromScaled (1361067667264819909/1000000000000000000:ℚ) (15657922320949,15667943913885), powerIntervalFromScaled (355704902412850219/250000000000000000:ℚ) (16701804918499,16714033829886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649)⟩,⟨powerIntervalFromScaled (901593199888519909/1000000000000000000:ℚ) (8599387810664,8601236964550), powerIntervalFromScaled (239193813845750219/250000000000000000:ℚ) (9376642281540,9377502269968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32446690358604,32621544232156), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32728302676199,32905972597400)⟩,⟨powerIntervalFromScaled (1323813333844619909/1000000000000000000:ℚ) (15038431677821,15047189992354), powerIntervalFromScaled (346727557864525219/250000000000000000:ℚ) (16092213460101,16103141651686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (33083825378229,33265066379333), powerIntervalFromScaled (89078808407/51394944000:ℚ) (33349571932076,33533493767232)⟩,⟨powerIntervalFromScaled (42859491040091393/31250000000000000:ℚ) (15832855747445,15843240475109), powerIntervalFromScaled (286753425773252781/200000000000000000:ℚ) (16889051675449,16901686568291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317)⟩,⟨powerIntervalFromScaled (28435970522547643/31250000000000000:ℚ) (8715750852224,8717458070392), powerIntervalFromScaled (193121034534952781/200000000000000000:ℚ) (9502956781964,9503647147193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32728302676199,32905972597400), powerIntervalFromScaled (354660045329/205579776000:ℚ) (33011237871738,33191748323331)⟩,⟨powerIntervalFromScaled (41748482596247643/31250000000000000:ℚ) (15239413467124,15248577700418), powerIntervalFromScaled (279918516895232781/200000000000000000:ℚ) (16306697367949,16318079513706)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (33349571932076,33533493767232), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33616474156223,33803098314707)⟩,⟨powerIntervalFromScaled (1381880963105491811/1000000000000000000:ℚ) (16007404598472,16018154417251), powerIntervalFromScaled (1444656402992543821/1000000000000000000:ℚ) (17075948032181,17088991107252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269)⟩,⟨powerIntervalFromScaled (918248621676391811/1000000000000000000:ℚ) (8831758262659,8833321777981), powerIntervalFromScaled (974375246648743821/1000000000000000000:ℚ) (9628938391394,9629457200623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (33011237871738,33191748323331), powerIntervalFromScaled (712102608217/411159552000:ℚ) (33295496933512,33478872469531)⟩,⟨powerIntervalFromScaled (1348047557071691811/1000000000000000000:ℚ) (15440527352217,15450101564832), powerIntervalFromScaled (1412233818474943821/1000000000000000000:ℚ) (16521366832487,16533207364629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33616474156223,33803098314707), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33884532850180,34073880879013)⟩,⟨powerIntervalFromScaled (1392199196984690937/1000000000000000000:ℚ) (16181552534156,16192669317826), powerIntervalFromScaled (90967949754148779/62500000000000000:ℚ) (17262476950779,17275930322375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845)⟩,⟨powerIntervalFromScaled (926485679578790937/1000000000000000000:ℚ) (8947394161221,8948812275671), powerIntervalFromScaled (61442827884348779/62500000000000000:ℚ) (9754570565927,9754915959203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (33295496933512,33478872469531), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33581080846680,33767346092260)⟩,⟨powerIntervalFromScaled (1360101474713590937/1000000000000000000:ℚ) (15641757335523,15651745513026), powerIntervalFromScaled (89052107336942529/62500000000000000:ℚ) (16736205297228,16748508570129)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33884532850180,34073880879013), powerIntervalFromScaled (1440852581/822319104:ℚ) (34153748811108,34345842314917)⟩,⟨powerIntervalFromScaled (175307274639616371/125000000000000000:ℚ) (16355283366110,16366768906233), powerIntervalFromScaled (1466259274206161673/1000000000000000000:ℚ) (17448621544358,17462487240665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576)⟩,⟨powerIntervalFromScaled (116832752145966371/125000000000000000:ℚ) (9062642855821,9063913940061), powerIntervalFromScaled (991734942072061673/1000000000000000000:ℚ) (9879836948306,9880007138126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33581080846680,33767346092260), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33867990593284,34057170244485)⟩,⟨powerIntervalFromScaled (171514124595866371/125000000000000000:ℚ) (15843087565601,15853493618788), powerIntervalFromScaled (1437392067162961673/1000000000000000000:ℚ) (16951196350668,16963966641057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (34153748811108,34345842314917), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34424122833835,34618983474712)⟩,⟨powerIntervalFromScaled (1412657747609602219/1000000000000000000:ℚ) (16528581055367,16540437061695), powerIntervalFromScaled (738486202788016451/500000000000000000:ℚ) (17634365075017,17648645038498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198)⟩,⟨powerIntervalFromScaled (942777423062102219/1000000000000000000:ℚ) (9177488839701,9178611332656), powerIntervalFromScaled (500162053662316451/500000000000000000:ℚ) (10004714635594,10004721364690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33867990593284,34057170244485), powerIntervalFromScaled (360225080447/205579776000:ℚ) (34156227152276,34348345975896)⟩,⟨powerIntervalFromScaled (1384081925827202219/1000000000000000000:ℚ) (16044502334468,16055330099578), powerIntervalFromScaled (724954327847216451/500000000000000000:ℚ) (17166323723667,17179565230823)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34424122833835,34618983474712), powerIntervalFromScaled (181405876499/102789888000:ℚ) (34695655710868,34893305208239)⟩,⟨powerIntervalFromScaled (1422797634448281761/1000000000000000000:ℚ) (16701429710373,16713657811250), powerIntervalFromScaled (1487626360352349447/1000000000000000000:ℚ) (17819690951905,17834387039681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673)⟩,⟨powerIntervalFromScaled (950831687728481761/1000000000000000000:ℚ) (9291916788231,9292889196674), powerIntervalFromScaled (1008852516795749447/1000000000000000000:ℚ) (10129022529747,10129207821561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (34156227152276,34348345975896), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34445791499540,34640874332932)⟩,⟨powerIntervalFromScaled (1396008066292381761/1000000000000000000:ℚ) (16245986075021,16257239313962), powerIntervalFromScaled (1462383272821649447/1000000000000000000:ℚ) (17381571286946,17395288132900)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (34695655710868,34893305208239), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34968348232412,35168808362895)⟩,⟨powerIntervalFromScaled (143287764546421549/100000000000000000:ℚ) (16873813585034,16886415327801), powerIntervalFromScaled (749110455343744107/500000000000000000:ℚ) (18004582729277,18019696713511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208)⟩,⟨powerIntervalFromScaled (95882460344911549/100000000000000000:ℚ) (9405911555834,9406732453955), powerIntervalFromScaled (508659973659394107/500000000000000000:ℚ) (10252915075638,10253280502744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34445791499540,34640874332932), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34736684607910,34934756358807)⟩,⟨powerIntervalFromScaled (140789122433141549/100000000000000000:ℚ) (16447523358541,16459205759113), powerIntervalFromScaled (737407855139344107/500000000000000000:ℚ) (17596923048645,17611119278379)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34968348232412,35168808362895), powerIntervalFromScaled (60901726791/34263296000:ℚ) (35242201186382,35445493783656)⟩,⟨powerIntervalFromScaled (1442897570304417269/1000000000000000000:ℚ) (17045717076851,17058693928257), powerIntervalFromScaled (1508755830677865943/1000000000000000000:ℚ) (18189024104668,18204557672958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278)⟩,⟨powerIntervalFromScaled (966755964292117269/1000000000000000000:ℚ) (9519458173039,9520126202014), powerIntervalFromScaled (1025726177640065943/1000000000000000000:ℚ) (10376376702397,10376923766545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34736684607910,34934756358807), powerIntervalFromScaled (728797713571/411159552000:ℚ) (35028907447193,35229993093526)⟩,⟨powerIntervalFromScaled (1419731207854217269/1000000000000000000:ℚ) (16649098892290,16661214068410), powerIntervalFromScaled (1487205761664865943/1000000000000000000:ℚ) (17812363151961,17827042733619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (35242201186382,35445493783656), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35517215358419,35723362313087)⟩,⟨powerIntervalFromScaled (1452857200400278687/1000000000000000000:ℚ) (17217124725077,17230478071686), powerIntervalFromScaled (1519230896330995739/1000000000000000000:ℚ) (18372998917102,18388953672868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638)⟩,⟨powerIntervalFromScaled (974625566080378687/1000000000000000000:ℚ) (9632541843621,9633055711184), powerIntervalFromScaled (1034070988386095739/1000000000000000000:ℚ) (10499392010456,10500122142991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (35028907447193,35229993093526), powerIntervalFromScaled (73158023113/41115955200:ℚ) (35322460984192,35526585573910)⟩,⟨powerIntervalFromScaled (1431527826481378687/1000000000000000000:ℚ) (16850697517165,16863249009097), powerIntervalFromScaled (1499553222413295739/1000000000000000000:ℚ) (18027875872885,18043042697972)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35517215358419,35723362313087), powerIntervalFromScaled (7693922341/4282912000:ℚ) (36070730487980,36282652056270)⟩,⟨powerIntervalFromScaled (1444977133482958111/1000000000000000000:ℚ) (17081462577565,17094517741010), powerIntervalFromScaled (778834806012115417/500000000000000000:ℚ) (19053033972182,19070568251025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780)⟩,⟨powerIntervalFromScaled (964654010907358111/1000000000000000000:ℚ) (9489324692590,9490033479439), powerIntervalFromScaled (534122258437615417/500000000000000000:ℚ) (11007857430637,11009365840354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (35322460984192,35526585573910), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35913564003636,36123841903178)⟩,⟨powerIntervalFromScaled (1425501696060258111/1000000000000000000:ℚ) (16747619063353,16759947031150), powerIntervalFromScaled (770894298357515417/500000000000000000:ℚ) (18771140515599,18788015753297)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (36070730487980,36282652056270), powerIntervalFromScaled (92976720029/51394944000:ℚ) (36628899861293,36846684285379)⟩,⟨powerIntervalFromScaled (73211920552180491/50000000000000000:ℚ) (17413652926813,17427440947360), powerIntervalFromScaled (394638922389169103/250000000000000000:ℚ) (19425761296945,19444176122387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049)⟩,⟨powerIntervalFromScaled (48986397470825491/50000000000000000:ℚ) (9706084794082,9706497388987), powerIntervalFromScaled (271214800230919103/250000000000000000:ℚ) (11257765143046,11259668473983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35913564003636,36123841903178), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36510001341315,36726533578333)⟩,⟨powerIntervalFromScaled (72426088130460491/50000000000000000:ℚ) (17142444923787,17155633935513), powerIntervalFromScaled (391635154713019103/250000000000000000:ℚ) (19211067844592,19228974207434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (36628899861293,36846684285379), powerIntervalFromScaled (46813185983/25697472000:ℚ) (37191729683091,37415465655774)⟩,⟨powerIntervalFromScaled (370813533060683271/250000000000000000:ℚ) (17743562663697,17758087480428), powerIntervalFromScaled (1599199173866634767/1000000000000000000:ℚ) (19796368851046,19815669358327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558)⟩,⟨powerIntervalFromScaled (248637635850183271/250000000000000000:ℚ) (9920720927717,9920833444716), powerIntervalFromScaled (1101225121345034767/1000000000000000000:ℚ) (11505637993145,11507940862975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36510001341315,36726533578333), powerIntervalFromScaled (187068834121/102789888000:ℚ) (37111780625514,37334668781533)⟩,⟨powerIntervalFromScaled (367841070061233271/250000000000000000:ℚ) (17537055124278,17551117704782), powerIntervalFromScaled (1591119486442534767/1000000000000000000:ℚ) (19651055536306,19670007579191)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (37191729683091,37415465655774), powerIntervalFromScaled (31425341301/17131648000:ℚ) (37759226123091,37989002785718)⟩,⟨powerIntervalFromScaled (751011358751925261/500000000000000000:ℚ) (18071075560555,18086340498692), powerIntervalFromScaled (1619598350789675177/1000000000000000000:ℚ) (20164732910186,20184923572892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690)⟩,⟨powerIntervalFromScaled (504560123579525261/500000000000000000:ℚ) (10132932657725,10133123601769), powerIntervalFromScaled (1117340599386875177/1000000000000000000:ℚ) (11751359583380,11754066058891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (37111780625514,37334668781533), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37718909438357,37948255646031)⟩,⟨powerIntervalFromScaled (747013905873075261/500000000000000000:ℚ) (17931335172554,17946283274700), powerIntervalFromScaled (1615523636820975177/1000000000000000000:ℚ) (20090983073424,20110994742595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (37759226123091,37989002785718), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (760271306154437231/500000000000000000:ℚ) (18396077469865,18412085247642), powerIntervalFromScaled (327950306691751943/200000000000000000:ℚ) (20530731820774,20551816457361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (511717769804387231/500000000000000000:ℚ) (10342688527227,10343185819938), powerIntervalFromScaled (226640796627971943/200000000000000000:ℚ) (11994815961465,11997929565570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37718909438357,37948255646031), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (758255471917737231/500000000000000000:ℚ) (18325172474880,18341017483440), powerIntervalFromScaled (327950306691751943/200000000000000000:ℚ) (20530731820774,20551816457361)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T15Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T15Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T15Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T15Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T15Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T15Pack4Fast.wy smallRowParametersB9T15Pack4Fast.wz smallRowParametersB9T15Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5851526273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4556198273129/8000000000000:ℚ)):ℝ)*|v|^p+(((54197/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6274194273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3969962273129/8000000000000:ℚ)):ℝ)*|v|^p+(((127877/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T14Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T15Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
