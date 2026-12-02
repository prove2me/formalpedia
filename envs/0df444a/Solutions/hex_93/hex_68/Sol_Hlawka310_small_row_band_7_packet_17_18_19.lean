-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_17_18_19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:40:44.308449+00:00
-- url     : https://prove2.me/submissions/ea9167de-5d8d-4758-9563-64c548d12180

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

def smallRowParametersB7T17Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(2414697937/3212184000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(7341184273129/8000000000000:ℚ),(3614176273129/8000000000000:ℚ),(2949/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39089708004033299/40000000000000000:ℚ) (9669305060444,9669775603675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (559686231/2141456000:ℚ) (536504438018,543752121207)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (257351689/1070728000:ℚ) (446939091095,453356516735)⟩,⟨powerIntervalFromScaled (415884798772570029/500000000000000000:ℚ) (7640786850843,7643762594889), powerIntervalFromScaled (28724214864796111/31250000000000000:ℚ) (8841601374518,8843176706811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129), powerIntervalFromScaled (7463809213/25697472000:ℚ) (675293981669,683694644415)⟩,⟨powerIntervalFromScaled (404367892388570029/500000000000000000:ℚ) (7333668080230,7336959760977), powerIntervalFromScaled (14062875101240243/15625000000000000:ℚ) (8573793725662,8575703020867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (536504438018,543752121207), powerIntervalFromScaled (663312269/2055797760:ℚ) (849274450794,858935757377)⟩,⟨powerIntervalFromScaled (395605836740470029/500000000000000000:ℚ) (7102691573381,7106208652240), powerIntervalFromScaled (13875558172002743/15625000000000000:ℚ) (8407476472958,8409587107714)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (446939091095,453356516735), powerIntervalFromScaled (5106487/16730125:ℚ) (752451024177,761433547531)⟩,⟨powerIntervalFromScaled (863998784944836277/1000000000000000000:ℚ) (8077119539724,8079615898376), powerIntervalFromScaled (475039949062414671/500000000000000000:ℚ) (9279217212641,9280221751097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (675293981669,683694644415), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787)⟩,⟨powerIntervalFromScaled (838825616119236277/1000000000000000000:ℚ) (7735659507019,7738534012644), powerIntervalFromScaled (463622204533714671/500000000000000000:ℚ) (8955221948138,8956652029722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (849274450794,858935757377), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1240856131800,1252791137073)⟩,⟨powerIntervalFromScaled (814863025990636277/1000000000000000000:ℚ) (7414976506167,7418186322256), powerIntervalFromScaled (454923181077464671/500000000000000000:ℚ) (8710825950044,8712565849639)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (752451024177,761433547531), powerIntervalFromScaled (144618763/428291200:ℚ) (937774396089,948011304699)⟩,⟨powerIntervalFromScaled (28083205670853759/31250000000000000:ℚ) (8554854563829,8556787023285), powerIntervalFromScaled (235623496765517929/250000000000000000:ℚ) (9171183921396,9172332198896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210)⟩,⟨powerIntervalFromScaled (6820592204814221/7812500000000000:ℚ) (8200831437006,8203185595374), powerIntervalFromScaled (229371477143342929/250000000000000000:ℚ) (8817878378748,8819483772747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1240856131800,1252791137073), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1467001233564,1479974363269)⟩,⟨powerIntervalFromScaled (26420821112822509/31250000000000000:ℚ) (7825284009231,7828061331423), powerIntervalFromScaled (223413369074942929/250000000000000000:ℚ) (8485285372171,8487302399672)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (937774396089,948011304699), powerIntervalFromScaled (396278647/1070728000:ℚ) (1145357055698,1156798403077)⟩,⟨powerIntervalFromScaled (450439428770920643/500000000000000000:ℚ) (8585692546904,8587587257873), powerIntervalFromScaled (944589668230379289/1000000000000000000:ℚ) (9200989249981,9202098054068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356)⟩,⟨powerIntervalFromScaled (437614056756970643/500000000000000000:ℚ) (8230932281471,8233251430940), powerIntervalFromScaled (919108188988679289/1000000000000000000:ℚ) (8840664321462,8842240842931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1467001233564,1479974363269), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1713766671093,1727689427389)⟩,⟨powerIntervalFromScaled (421894877555320643/500000000000000000:ℚ) (7802626421503,7805428453036), powerIntervalFromScaled (891666984482879289/1000000000000000000:ℚ) (8457745556644,8459795834051)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1145357055698,1156798403077), powerIntervalFromScaled (862020773/2141456000:ℚ) (1375570000843,1388144287349)⟩,⟨powerIntervalFromScaled (898507653329578597/1000000000000000000:ℚ) (8552700152876,8554635243528), powerIntervalFromScaled (942161961658464339/1000000000000000000:ℚ) (9166464569076,9167619083939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825)⟩,⟨powerIntervalFromScaled (873274915981978597/1000000000000000000:ℚ) (8204112823181,8206463172865), powerIntervalFromScaled (916635709596964339/1000000000000000000:ℚ) (8805944213324,8807564695403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1713766671093,1727689427389), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1981419046070,1996186951796)⟩,⟨powerIntervalFromScaled (837703386884878597/1000000000000000000:ℚ) (7720545736005,7723436482669), powerIntervalFromScaled (885321000118964339/1000000000000000000:ℚ) (8369957229388,8372112629978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1375570000843,1388144287349), powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221)⟩,⟨powerIntervalFromScaled (891554006933524383/1000000000000000000:ℚ) (8456180136463,8458232299976), powerIntervalFromScaled (467608496681785033/500000000000000000:ℚ) (9067925863355,9069209807740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568)⟩,⟨powerIntervalFromScaled (867192411498824383/1000000000000000000:ℚ) (8120770773082,8123217267498), powerIntervalFromScaled (455043828988485033/500000000000000000:ℚ) (8714200898468,8715936586528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1981419046070,1996186951796), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2270210292394,2285703606664)⟩,⟨powerIntervalFromScaled (827221024789224383/1000000000000000000:ℚ) (7579824514040,7582864413553), powerIntervalFromScaled (437316044420435033/500000000000000000:ℚ) (8222745308123,8225073995258)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221), powerIntervalFromScaled (107041121/214145600:ℚ) (2205334416373,2220680301460)⟩,⟨powerIntervalFromScaled (212484841104473149/250000000000000000:ℚ) (7885837540011,7888548360635), powerIntervalFromScaled (935482779778392897/1000000000000000000:ℚ) (9071690788234,9072969815759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396)⟩,⟨powerIntervalFromScaled (207179862606073149/250000000000000000:ℚ) (7599890175265,7602909036075), powerIntervalFromScaled (911203894062192897/1000000000000000000:ℚ) (8729818797831,8731534972018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2270210292394,2285703606664), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2912153596473,2928680597533)⟩,⟨powerIntervalFromScaled (194784833702648149/250000000000000000:ℚ) (6944935004211,6948599809197), powerIntervalFromScaled (871337590358292897/1000000000000000000:ℚ) (8177538595746,8179919735371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2205334416373,2220680301460), powerIntervalFromScaled (151167271/267682000:ℚ) (2877452463128,2893941658624)⟩,⟨powerIntervalFromScaled (808469320696258733/1000000000000000000:ℚ) (7330138526323,7333433731361), powerIntervalFromScaled (895037927480815971/1000000000000000000:ℚ) (8504495463647,8506489221536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383)⟩,⟨powerIntervalFromScaled (792316194120358733/1000000000000000000:ℚ) (7117180735442,7120683990670), powerIntervalFromScaled (873863020561515971/1000000000000000000:ℚ) (8212185212613,8214526184656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2912153596473,2928680597533), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3641375992950,3658289479498)⟩,⟨powerIntervalFromScaled (732034538608858733/1000000000000000000:ℚ) (6340211206023,6344393210258), powerIntervalFromScaled (824356009470815971/1000000000000000000:ℚ) (7541505252412,7544585115894)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2877452463128,2893941658624), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (419972376843712769/500000000000000000:ℚ) (7750740923016,7753599179822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (411903806470012769/500000000000000000:ℚ) (7534177498529,7537264972268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3641375992950,3658289479498), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280)⟩,⟨powerIntervalFromScaled (576978279994270289/1000000000000000000:ℚ) (4478109428146,4483318431845), powerIntervalFromScaled (381776200352612769/500000000000000000:ℚ) (6742912626581,6746759026794)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T17Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (463306016739329971/500000000000000000:ℚ) (8946301462543,8947743023640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (463306016739329971/500000000000000000:ℚ) (8946301462543,8947743023640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5368043474917,5383384509280), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (420735201644829971/500000000000000000:ℚ) (7771315385120,7774151406472)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB7T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37990573943457299/40000000000000000:ℚ) (9274715424524,9275725989081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26568741971925299/40000000000000000:ℚ) (5500810295477,5505569939742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16007472264372,16042215185460), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23664585903836,23758710596347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39973088966525299/40000000000000000:ℚ) (9990173415864,9990187628470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580), powerIntervalFromScaled (429021187/267682000:ℚ) (27832054776474,27963650543563)⟩,⟨powerIntervalFromScaled (345616905757433433/1000000000000000000:ℚ) (2118194983657,2122957489118), powerIntervalFromScaled (1066360602839158421/1000000000000000000:ℚ) (10982573880505,10984065647439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144)⟩,⟨powerIntervalFromScaled (62396420269733433/1000000000000000000:ℚ) (173753562663,174775529379), powerIntervalFromScaled (699268338797258421/1000000000000000000:ℚ) (5929951971107,5934437805741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23664585903836,23758710596347), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28102446386368,28236578647073)⟩,⟨powerIntervalFromScaled (394759344311833433/1000000000000000000:ℚ) (2572234104958,2577293056874), powerIntervalFromScaled (1093653413190158421/1000000000000000000:ℚ) (11395002984803,11397159626742)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27832054776474,27963650543563), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30334759929477,30490285188200)⟩,⟨powerIntervalFromScaled (135039304975410717/200000000000000000:ℚ) (5634126622317,5638806219867), powerIntervalFromScaled (16850867780041117/15625000000000000:ℚ) (11164753686754,11166536421979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996)⟩,⟨powerIntervalFromScaled (62278621262910717/200000000000000000:ℚ) (1818908423940,1823399900605), powerIntervalFromScaled (10418036750034867/15625000000000000:ℚ) (5531515518702,5536257136825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28102446386368,28236578647073), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30476188537406,30633095513653)⟩,⟨powerIntervalFromScaled (140447137173290717/200000000000000000:ℚ) (5966747859480,5971208078526), powerIntervalFromScaled (34148017827122859/31250000000000000:ℚ) (11381070881911,11383204705880)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30334759929477,30490285188200), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (389047996473737231/500000000000000000:ℚ) (6931353584711,6935030867039), powerIntervalFromScaled (1206185812408164937/1000000000000000000:ℚ) (13144987770789,13150197869428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (185120661392437231/500000000000000000:ℚ) (2342232479505,2347157200582), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30476188537406,30633095513653), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (396119426870187231/500000000000000000:ℚ) (7116165876871,7119670101733), powerIntervalFromScaled (1206185812408164937/1000000000000000000:ℚ) (13144987770789,13150197869428)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB7T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T17Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T17Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (221487453/428291200:ℚ) (2375033565406,2390747178680)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (428014890571058421/1000000000000000000:ℚ) (2894837967536,2900035524550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1485178162647,1498227401991)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2375033565406,2390747178680), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3331079680866,3347919433427)⟩,⟨powerIntervalFromScaled (11803022477791203/62500000000000000:ℚ) (876041817484,879133965553), powerIntervalFromScaled (485416782991155381/1000000000000000000:ℚ) (3479102504065,3484421986075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2106458581403,2121562803081)⟩,⟨powerIntervalFromScaled (19467751417453703/62500000000000000:ℚ) (1819684264794,1824176531568), powerIntervalFromScaled (585292368397155381/1000000000000000000:ℚ) (4572686368936,4577866934249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1485178162647,1498227401991), powerIntervalFromScaled (772306339/1511616000:ℚ) (2313123922698,2328710058132)⟩,⟨powerIntervalFromScaled (18173081073384953/62500000000000000:ℚ) (1645644017980,1649946637152), powerIntervalFromScaled (574402323267055381/1000000000000000000:ℚ) (4448933412720,4454150608979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3331079680866,3347919433427), powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300)⟩,⟨powerIntervalFromScaled (272947236602518643/1000000000000000000:ℚ) (1500400277222,1504524302008), powerIntervalFromScaled (21829127857673299/40000000000000000:ℚ) (4128263007339,4133551593451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2106458581403,2121562803081), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453)⟩,⟨powerIntervalFromScaled (418647902487218643/1000000000000000000:ℚ) (2802758955840,2807922528629), powerIntervalFromScaled (26727612255525299/40000000000000000:ℚ) (5548926923923,5553658210711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2313123922698,2328710058132), powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518)⟩,⟨powerIntervalFromScaled (385102898080718643/1000000000000000000:ℚ) (2480837669522,2485847003417), powerIntervalFromScaled (25900950890345299/40000000000000000:ℚ) (5300011170087,5304882522623)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5098376091720,5114155448001)⟩,⟨powerIntervalFromScaled (182844852209270029/500000000000000000:ℚ) (2300287904751,2305184710694), powerIntervalFromScaled (15477336882814861/31250000000000000:ℚ) (3582798217055,3588123750854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651)⟩,⟨powerIntervalFromScaled (261565795676770029/500000000000000000:ℚ) (3880954694695,3886273850105), powerIntervalFromScaled (20030716081983611/31250000000000000:ℚ) (5221984791852,5226896605935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3934251586038,3951123086666)⟩,⟨powerIntervalFromScaled (240996470276020029/500000000000000000:ℚ) (3443312772280,3448629133944), powerIntervalFromScaled (18983134383689861/31250000000000000:ℚ) (4827881082857,4832970954701)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5098376091720,5114155448001), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5432666654959,5447893314477)⟩,⟨powerIntervalFromScaled (395352808250236277/1000000000000000000:ℚ) (2577885065918,2582946929585), powerIntervalFromScaled (459596718772625311/1000000000000000000:ℚ) (3212108793854,3217391771038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152)⟩,⟨powerIntervalFromScaled (558714115882736277/1000000000000000000:ℚ) (4272550215314,4277810978258), powerIntervalFromScaled (617150693007725311/1000000000000000000:ℚ) (4940800447248,4945843898272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3934251586038,3951123086666), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4249919725993,4266634125103)⟩,⟨powerIntervalFromScaled (513478727187636277/1000000000000000000:ℚ) (3776788509623,3782113796465), powerIntervalFromScaled (576009169340825311/1000000000000000000:ℚ) (4467125947908,4472338068116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5432666654959,5447893314477), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5778477691014,5793033498419)⟩,⟨powerIntervalFromScaled (97174748104206503/250000000000000000:ℚ) (2514752061596,2519780366681), powerIntervalFromScaled (225753570869214671/500000000000000000:ℚ) (3129852693757,3135118070873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656)⟩,⟨powerIntervalFromScaled (139502781848281503/250000000000000000:ℚ) (4264699317592,4269961777984), powerIntervalFromScaled (307518093835264671/500000000000000000:ℚ) (4916090534984,4921144466231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4249919725993,4266634125103), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4578815211907,4595251604260)⟩,⟨powerIntervalFromScaled (127119295458181503/250000000000000000:ℚ) (3723168557012,3728495386394), powerIntervalFromScaled (284890917317514671/500000000000000000:ℚ) (4396751464348,4401982621741)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5778477691014,5793033498419), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6135868056816,6149631009100)⟩,⟨powerIntervalFromScaled (5914072047300317/15625000000000000:ℚ) (2418951847064,2423924826273), powerIntervalFromScaled (109972830094592929/250000000000000000:ℚ) (3012925763406,3018160715974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994)⟩,⟨powerIntervalFromScaled (4326517103420471/7812500000000000:ℚ) (4217700773461,4222972956843), powerIntervalFromScaled (152357252296092929/250000000000000000:ℚ) (4850755166089,4855835940155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4578815211907,4595251604260), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4921019718185,4937051943068)⟩,⟨powerIntervalFromScaled (7808726837975317/15625000000000000:ℚ) (3630279160426,3635606007900), powerIntervalFromScaled (139964392072267929/250000000000000000:ℚ) (4285329890806,4290587846027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6135868056816,6149631009100), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6504895277005,6517739595586)⟩,⟨powerIntervalFromScaled (182392369145470643/500000000000000000:ℚ) (2291976900629,2296868044568), powerIntervalFromScaled (424780302157679289/1000000000000000000:ℚ) (2862935372279,2868121641760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819)⟩,⟨powerIntervalFromScaled (273044813783820643/500000000000000000:ℚ) (4132257690185,4137545603042), powerIntervalFromScaled (600359369835779289/1000000000000000000:ℚ) (4745660670559,4750781944358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4921019718185,4937051943068), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5276612697362,5292109456554)⟩,⟨powerIntervalFromScaled (243673876097070643/500000000000000000:ℚ) (3499338515317,3504659525463), powerIntervalFromScaled (546265136020779289/1000000000000000000:ℚ) (4134197920089,4139485503927)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6504895277005,6517739595586), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6885615609080,6897411808692)⟩,⟨powerIntervalFromScaled (347580901195278597/1000000000000000000:ℚ) (2135801711586,2140578162827), powerIntervalFromScaled (406208139527764339/1000000000000000000:ℚ) (2681936229242,2687048541676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261)⟩,⟨powerIntervalFromScaled (534926260538378597/1000000000000000000:ℚ) (4009440224170,4014746255063), powerIntervalFromScaled (587860531752264339/1000000000000000000:ℚ) (4602026310219,4607197475430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5276612697362,5292109456554), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5645671509982,5660496479477)⟩,⟨powerIntervalFromScaled (471272434116778597/1000000000000000000:ℚ) (3332008926653,3337312118062), powerIntervalFromScaled (529036397492064339/1000000000000000000:ℚ) (3945113839107,3950427197653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6885615609080,6897411808692), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347)⟩,⟨powerIntervalFromScaled (326921479620924383/1000000000000000000:ℚ) (1952921019134,1957542032901), powerIntervalFromScaled (192106216269935033/500000000000000000:ℚ) (2472462248182,2477466793989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287)⟩,⟨powerIntervalFromScaled (520335795326924383/1000000000000000000:ℚ) (3850692738720,3856014097217), powerIntervalFromScaled (285984672941485033/500000000000000000:ℚ) (4421432131089,4426656796257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5645671509982,5660496479477), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083)⟩,⟨powerIntervalFromScaled (451563037547324383/1000000000000000000:ℚ) (3130418738075,3135684246904), powerIntervalFromScaled (254103421224835033/500000000000000000:ℚ) (3720277232317,3725604113269)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347), powerIntervalFromScaled (814772927/856582400:ℚ) (8966501513315,8970989568686)⟩,⟨powerIntervalFromScaled (43727109423823149/250000000000000000:ℚ) (783205317265,786097196003), powerIntervalFromScaled (387762958744015971/1000000000000000000:ℚ) (2505910446353,2510933869755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455)⟩,⟨powerIntervalFromScaled (98217776104598149/250000000000000000:ℚ) (2554280343840,2559329925324), powerIntervalFromScaled (581654878652615971/1000000000000000000:ℚ) (4531231379163,4536424761431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083), powerIntervalFromScaled (7595999837/8565824000:ℚ) (7695528375366,7704780769195)⟩,⟨powerIntervalFromScaled (75382329411098149/250000000000000000:ℚ) (1735358642488,1739762183824), powerIntervalFromScaled (512744214810015971/1000000000000000000:ℚ) (3768898897483,3774224480788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8966501513315,8970989568686), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (30615256079270289/1000000000000000000:ℚ) (61406369946,61860581154), powerIntervalFromScaled (115519924334362769/500000000000000000:ℚ) (1176129231773,1179777595251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (224881800559562769/500000000000000000:ℚ) (3112212473284,3117473671289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/8565824000:ℚ) (7695528375366,7704780769195), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (156627442814970289/1000000000000000000:ℚ) (666559957142,669177278855), powerIntervalFromScaled (179068581231812769/500000000000000000:ℚ) (2231218971892,2236067387622)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15167171260344,15196313775481)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3919413775481/10000000000000:ℚ) (2545454902972,2550499811379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14024861822245,14046739977334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1384919988667/5000000000000:ℚ) (1532926569189,1537092292479)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15167171260344,15196313775481), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17624525621307,17670613104091)⟩,⟨powerIntervalFromScaled (3981263093306567/15625000000000000:ℚ) (1356940145983,1360867748136), powerIntervalFromScaled (292227651928485033/500000000000000000:ℚ) (4563136138456,4568319704863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609), powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131156898517485033/500000000000000000:ℚ) (1415783255929,1419793958601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14024861822245,14046739977334), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16587484753566,16626213391765)⟩,⟨powerIntervalFromScaled (4392809192553759/31250000000000000:ℚ) (569135881237,571501315342), powerIntervalFromScaled (240007666312185033/500000000000000000:ℚ) (3422693922025,3428008241965)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17624525621307,17670613104091), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18928063318728,18983800755998)⟩,⟨powerIntervalFromScaled (447214701828636277/1000000000000000000:ℚ) (3086480737482,3091735579686), powerIntervalFromScaled (318886941417064671/500000000000000000:ℚ) (5183837740547,5188768724091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574)⟩,⟨powerIntervalFromScaled (127244514038636277/1000000000000000000:ℚ) (492073914100,494223103250), powerIntervalFromScaled (151149643245864671/500000000000000000:ℚ) (1741835848588,1746246411961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16587484753566,16626213391765), powerIntervalFromScaled (263954041/201548800:ℚ) (17956073467482,18004574186619)⟩,⟨powerIntervalFromScaled (343510615054536277/1000000000000000000:ℚ) (2099363789775,2104111144978), powerIntervalFromScaled (269925612948114671/500000000000000000:ℚ) (4063479727255,4068778447154)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18928063318728,18983800755998), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19598671227361,19659537383508)⟩,⟨powerIntervalFromScaled (547279000277951899/1000000000000000000:ℚ) (4145411718515,4150697374961), powerIntervalFromScaled (5095780509068559/7812500000000000:ℚ) (5356736211495,5361577104195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16201752049818,16237819329183)⟩,⟨powerIntervalFromScaled (214180001856851899/1000000000000000000:ℚ) (1052887830412,1056323083238), powerIntervalFromScaled (9690253116508611/31250000000000000:ℚ) (1807783573473,1812263667875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (17956073467482,18004574186619), powerIntervalFromScaled (137031258847/102789888000:ℚ) (18662347952043,18716083537647)⟩,⟨powerIntervalFromScaled (450080015153351899/1000000000000000000:ℚ) (3115411446354,3120673412940), powerIntervalFromScaled (17434828767958611/31250000000000000:ℚ) (4263620779371,4268883471322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19598671227361,19659537383508), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (290796185977370029/500000000000000000:ℚ) (4530520057238,4535713654658), powerIntervalFromScaled (690925484125937229/1000000000000000000:ℚ) (5826884077172,5831439898613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16201752049818,16237819329183), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (120950227100220029/500000000000000000:ℚ) (1257761477933,1261540558589), powerIntervalFromScaled (342036400239337229/1000000000000000000:ℚ) (2086215240366,2090951872263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137031258847/102789888000:ℚ) (18662347952043,18716083537647), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (243980022211470029/500000000000000000:ℚ) (3505762891179,3511084351003), powerIntervalFromScaled (600371231970937229/1000000000000000000:ℚ) (4745797648225,4750918871413)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20977736856566,21049480988810)⟩,⟨powerIntervalFromScaled (76835149363645121/125000000000000000:ℚ) (4911945955618,4917001627139), powerIntervalFromScaled (29136170536377299/40000000000000000:ℚ) (6294332173563,6298550108538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482)⟩,⟨powerIntervalFromScaled (33547212501257621/125000000000000000:ℚ) (1463847825955,1467923770332), powerIntervalFromScaled (14911124055065299/40000000000000000:ℚ) (2365713201946,2370653073887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20119079209674,20183999007047)⟩,⟨powerIntervalFromScaled (65603284804782621/125000000000000000:ℚ) (3899334484252,3904652134773), powerIntervalFromScaled (25674242609325299/40000000000000000:ℚ) (5232379543014,5237286063580)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20977736856566,21049480988810), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21330413229154,21405008009640)⟩,⟨powerIntervalFromScaled (332855091543660239/500000000000000000:ℚ) (5518865482131,5523614556657), powerIntervalFromScaled (182198926109435657/250000000000000000:ℚ) (6299274106172,6303488193985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17767860319074,17814987570710)⟩,⟨powerIntervalFromScaled (156388353487360239/500000000000000000:ℚ) (1830726755651,1835230216153), powerIntervalFromScaled (92448415136185657/250000000000000000:ℚ) (2338096541066,2343018558232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20119079209674,20183999007047), powerIntervalFromScaled (286136007379/205579776000:ℚ) (20492498402798,20560365516218)⟩,⟨powerIntervalFromScaled (289922209199060239/500000000000000000:ℚ) (4510642740588,4515842284808), powerIntervalFromScaled (161082863773885657/250000000000000000:ℚ) (5261884175587,5266775508443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21330413229154,21405008009640), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21686261909432,21763760435964)⟩,⟨powerIntervalFromScaled (170447684398530219/250000000000000000:ℚ) (5714689205169,5719318212338), powerIntervalFromScaled (746144009376972423/1000000000000000000:ℚ) (6519519456320,6523556460725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17767860319074,17814987570710), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788)⟩,⟨powerIntervalFromScaled (81383861646530219/250000000000000000:ℚ) (1940837608086,1945447502457), powerIntervalFromScaled (383761231259372423/1000000000000000000:ℚ) (2468221811807,2473223917772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286136007379/205579776000:ℚ) (20492498402798,20560365516218), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20869622873413,20940498625787)⟩,⟨powerIntervalFromScaled (149499813739630219/250000000000000000:ℚ) (4718432139101,4723563359685), powerIntervalFromScaled (663817828359272423/1000000000000000000:ℚ) (5495963029494,5500725496829)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21686261909432,21763760435964), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22045287011908,22125742697406)⟩,⟨powerIntervalFromScaled (697554664447001043/1000000000000000000:ℚ) (5908734690249,5913235145420), powerIntervalFromScaled (47698749414589623/62500000000000000:ℚ) (6738108871929,6741959484683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18416162823412,18468059365745)⟩,⟨powerIntervalFromScaled (337973049304601043/1000000000000000000:ℚ) (2050109382652,2054815948838), powerIntervalFromScaled (24838228591708373/62500000000000000:ℚ) (2597519713464,2602591555044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20869622873413,20940498625787), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21250457918743,21324404037646)⟩,⟨powerIntervalFromScaled (615890760845101043/1000000000000000000:ℚ) (4926072291481,4931122010739), powerIntervalFromScaled (42690382791089623/62500000000000000:ℚ) (5730067311251,5734686474133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22045287011908,22125742697406), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22407492625233,22490959196088)⟩,⟨powerIntervalFromScaled (712999415500292849/1000000000000000000:ℚ) (6100821694385,6105185816369), powerIntervalFromScaled (779900858397384221/1000000000000000000:ℚ) (6954853223824,6958508892610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18416162823412,18468059365745), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585)⟩,⟨powerIntervalFromScaled (350086996650692849/1000000000000000000:ℚ) (2158334873277,2163128865972), powerIntervalFromScaled (410742180447084221/1000000000000000000:ℚ) (2725779008205,2730910814112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21250457918743,21324404037646), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21635008799345,21712087414692)⟩,⟨powerIntervalFromScaled (633516506183792849/1000000000000000000:ℚ) (5133364991235,5138320713598), powerIntervalFromScaled (702013680257784221/1000000000000000000:ℚ) (5963992446963,5968454595591)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22407492625233,22490959196088), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22772882812553,22859414307004)⟩,⟨powerIntervalFromScaled (18203062642493621/25000000000000000:ℚ) (6290775747339,6294996447425), powerIntervalFromScaled (398151946458847303/500000000000000000:ℚ) (7169569026252,7173021944342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771)⟩,⟨powerIntervalFromScaled (9046870820233621/25000000000000000:ℚ) (2265317409436,2270190095876), powerIntervalFromScaled (211875055547197303/500000000000000000:ℚ) (2852798088135,2857980663449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21635008799345,21712087414692), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22023280739666,22103554381416)⟩,⟨powerIntervalFromScaled (16271853077773621/25000000000000000:ℚ) (5340118879322,5344968785473), powerIntervalFromScaled (360358950179447303/500000000000000000:ℚ) (6197540421619,6201832569804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22772882812553,22859414307004), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23141461611862,23231112378388)⟩,⟨powerIntervalFromScaled (742921509987818643/1000000000000000000:ℚ) (6478427901944,6482498772536), powerIntervalFromScaled (406193220497780901/500000000000000000:ℚ) (7382078200840,7385321296339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683)⟩,⟨powerIntervalFromScaled (373334161544418643/1000000000000000000:ℚ) (2370870024864,2375813178918), powerIntervalFromScaled (218216413212530901/500000000000000000:ℚ) (2978384278171,2983608997459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22023280739666,22103554381416), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22415278928580,22498810524474)⟩,⟨powerIntervalFromScaled (667961302699118643/1000000000000000000:ℚ) (5546149024341,5550881964744), powerIntervalFromScaled (369578127802080901/500000000000000000:ℚ) (6430519395991,6434629275080)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (81/128:ℚ) (3687903999439,3704817819181)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23141461611862,23231112378388), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23326947996091,23418178875850)⟩,⟨powerIntervalFromScaled (768667560534977811/1000000000000000000:ℚ) (6809002736148,6812790679390), powerIntervalFromScaled (809358027116755381/1000000000000000000:ℚ) (7341912320719,7345195759954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19580897095444,19641625926394)⟩,⟨powerIntervalFromScaled (395736143439277811/1000000000000000000:ℚ) (2581537260748,2586600996725), powerIntervalFromScaled (431702732171155381/1000000000000000000:ℚ) (2931346736238,2936556586363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22415278928580,22498810524474), powerIntervalFromScaled (119766738413/82231910400:ℚ) (22612676978187,22697861272751)⟩,⟨powerIntervalFromScaled (696049292206777811/1000000000000000000:ℚ) (5890116237652,5894629431800), powerIntervalFromScaled (737326266806855381/1000000000000000000:ℚ) (6407275451584,6411404070871)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3687903999439,3704817819181), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23326947996091,23418178875850), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23513233036339,23606057732074)⟩,⟨powerIntervalFromScaled (775942698856621219/1000000000000000000:ℚ) (6903350195342,6907053083043), powerIntervalFromScaled (817034527094663409/1000000000000000000:ℚ) (7443860098586,7447040522507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19580897095444,19641625926394), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075)⟩,⟨powerIntervalFromScaled (401337608791921219/1000000000000000000:ℚ) (2635090334308,2640180670889), powerIntervalFromScaled (437676380694763409/1000000000000000000:ℚ) (2990789727048,2996018187962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119766738413/82231910400:ℚ) (22612676978187,22697861272751), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22811008519921,22897861393248)⟩,⟨powerIntervalFromScaled (704515597066221219/1000000000000000000:ℚ) (5995068092682,5999508372932), powerIntervalFromScaled (746214893212063409/1000000000000000000:ℚ) (6520424249191,6524460503676)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (83/128:ℚ) (3889309527995,3906194159403)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23513233036339,23606057732074), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23700317230431,23794749483223)⟩,⟨powerIntervalFromScaled (783135694472183093/1000000000000000000:ℚ) (6997034034929,7000650620674), powerIntervalFromScaled (206157315122324857/250000000000000000:ℚ) (7545157310813,7548233377598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19920760270792,19984127830485)⟩,⟨powerIntervalFromScaled (406855843637883093/1000000000000000000:ℚ) (2688185588495,2693300742550), powerIntervalFromScaled (110891773803874857/250000000000000000:ℚ) (3049774753555,3055019991260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22811008519921,22897861393248), powerIntervalFromScaled (201221029313/137053184000:ℚ) (23010274192622,23098811573904)⟩,⟨powerIntervalFromScaled (712913242830383093/1000000000000000000:ℚ) (6099744594099,6104109505195), powerIntervalFromScaled (188758867389349857/250000000000000000:ℚ) (6633322490015,6637263754588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3889309527995,3906194159403), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23700317230431,23794749483223), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23888201074684,23984254663853)⟩,⟨powerIntervalFromScaled (790246262973908547/1000000000000000000:ℚ) (7090034896988,7093564016201), powerIntervalFromScaled (166428384044566369/200000000000000000:ℚ) (7645783730007,7648754184191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19920760270792,19984127830485), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520)⟩,⟨powerIntervalFromScaled (412290567010008547/1000000000000000000:ℚ) (2740802714005,2745940964095), powerIntervalFromScaled (89874914457906369/200000000000000000:ℚ) (3108280779631,3113541026494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (23010274192622,23098811573904), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23210474633003,23300712500395)⟩,⟨powerIntervalFromScaled (721241959193008547/1000000000000000000:ℚ) (6204124672662,6208411841404), powerIntervalFromScaled (152757540775406369/200000000000000000:ℚ) (6745948382357,6749792117883)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23888201074684,23984254663853), powerIntervalFromScaled (6043143193/4030976000:ℚ) (24076885063913,24174573806925)⟩,⟨powerIntervalFromScaled (398637061564231099/500000000000000000:ℚ) (7182333720419,7185774289587), powerIntervalFromScaled (209893050661249547/250000000000000000:ℚ) (7745719423563,7748583095281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20263778807309,20329836899232)⟩,⟨powerIntervalFromScaled (208820750545731099/500000000000000000:ℚ) (2792921860943,2798081546673), powerIntervalFromScaled (113774627968924547/250000000000000000:ℚ) (3166287214935,3171560769036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23210474633003,23300712500395), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23411610475666,23503564856154)⟩,⟨powerIntervalFromScaled (364750739480181099/500000000000000000:ℚ) (6308187581915,6312394716656), powerIntervalFromScaled (193117826891974547/250000000000000000:ℚ) (6858280452621,6862024205459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (24076885063913,24174573806925), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24266369691444,24365707443814)⟩,⟨powerIntervalFromScaled (40210949840301631/50000000000000000:ℚ) (7273911735930,7277262751808), powerIntervalFromScaled (211729951864161393/250000000000000000:ℚ) (7844944748771,7847700552995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20263778807309,20329836899232), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841)⟩,⟨powerIntervalFromScaled (21145418557281631/50000000000000000:ℚ) (2844523625764,2849703147106), powerIntervalFromScaled (115184654314836393/250000000000000000:ℚ) (3223773902712,3229059127174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23411610475666,23503564856154), powerIntervalFromScaled (814542909/548212736:ℚ) (23613682353119,23707369322382)⟩,⟨powerIntervalFromScaled (36884576899066631/50000000000000000:ℚ) (6411912890316,6416037780436), powerIntervalFromScaled (195271498828361393/250000000000000000:ℚ) (6970297537735,6973938939241)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24266369691444,24365707443814), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24456655449125,24557656104321)⟩,⟨powerIntervalFromScaled (101385076113908061/125000000000000000:ℚ) (7364750461232,7368011000047), powerIntervalFromScaled (106773054704351453/125000000000000000:ℚ) (7943440348137,7946087283901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20609956928098,20678757677746)⟩,⟨powerIntervalFromScaled (53511363180858061/125000000000000000:ℚ) (2895589039016,2900786855615), powerIntervalFromScaled (58286824372163953/125000000000000000:ℚ) (3280721108331,3286016430628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23613682353119,23707369322382), powerIntervalFromScaled (613321879687/411159552000:ℚ) (23816690895790,23912126578069)⟩,⟨powerIntervalFromScaled (93226484384845561/125000000000000000:ℚ) (6515280473719,6519320989105), powerIntervalFromScaled (98703935626201453/125000000000000000:ℚ) (7081978777917,7085515543945)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24456655449125,24557656104321), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24647742827333,24750420316683)⟩,⟨powerIntervalFromScaled (81785868731759933/100000000000000000:ℚ) (7454831696456,7458000913101), powerIntervalFromScaled (861365799360650171/1000000000000000000:ℚ) (8041187144904,8043724294524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20609956928098,20678757677746), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539)⟩,⟨powerIntervalFromScaled (43318883521489933/100000000000000000:ℚ) (2946099553862,2951314184318), powerIntervalFromScaled (471766154746250171/1000000000000000000:ℚ) (3337109508526,3342413419766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (23816690895790,23912126578069), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24020636732043,24117837300006)⟩,⟨powerIntervalFromScaled (75386223198409933/100000000000000000:ℚ) (6618270508239,6622224598742), powerIntervalFromScaled (798107497692950171/1000000000000000000:ℚ) (7193303609794,7196733540179)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24647742827333,24750420316683), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24839632314985,24944000607584)⟩,⟨powerIntervalFromScaled (824552962802343969/1000000000000000000:ℚ) (7544137519755,7547214646976), powerIntervalFromScaled (217115900487428077/250000000000000000:ℚ) (8138166338765,8140592867047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20959298828880,21030894682021)⟩,⟨powerIntervalFromScaled (438201894550643969/1000000000000000000:ℚ) (2996037035300,3001267056429), powerIntervalFromScaled (119288252348353077/250000000000000000:ℚ) (3392920181273,3398231235467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24020636732043,24117837300006), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24225520488189,24324502162805)⟩,⟨powerIntervalFromScaled (761842353273343969/1000000000000000000:ℚ) (6720863463444,6724729158337), powerIntervalFromScaled (201628439367953077/250000000000000000:ℚ) (7304251759838,7307572737877)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24839632314985,24944000607584), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25032324399547,25138397502161)⟩,⟨powerIntervalFromScaled (166232633796878869/200000000000000000:ℚ) (7632650283105,7635634630683), powerIntervalFromScaled (175095511556819123/200000000000000000:ℚ) (8234359401756,8236674555200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20959298828880,21030894682021), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208)⟩,⟨powerIntervalFromScaled (88625964074778869/200000000000000000:ℚ) (3045383750030,3050627796112), powerIntervalFromScaled (96490974957759123/200000000000000000:ℚ) (3448134596259,3453451409573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24225520488189,24324502162805), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24431342788506,24532121838910)⟩,⟨powerIntervalFromScaled (153950397260958869/200000000000000000:ℚ) (6823040095856,6826815503277), powerIntervalFromScaled (162969998291799123/200000000000000000:ℚ) (7414803238102,7418013230020)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25032324399547,25138397502161), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25420118302067,25529643195242)⟩,⟨powerIntervalFromScaled (412390402508594659/500000000000000000:ℚ) (7547182976325,7550256936117), powerIntervalFromScaled (56375659335613951/62500000000000000:ℚ) (8601452767985,8603328125167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937)⟩,⟨powerIntervalFromScaled (217532057558244659/500000000000000000:ℚ) (2964749107162,2969969627632), powerIntervalFromScaled (31597516989957701/62500000000000000:ℚ) (3692009179886,3697336393334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24431342788506,24532121838910), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24845805508677,24950228310079)⟩,⟨powerIntervalFromScaled (382341321956544659/500000000000000000:ℚ) (6757498356904,6761331936196), powerIntervalFromScaled (52754316303345201/62500000000000000:ℚ) (7806399701908,7809197625065)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25420118302067,25529643195242), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25811128405966,25924161566534)⟩,⟨powerIntervalFromScaled (418623895320841761/500000000000000000:ℚ) (7714412594860,7717309919915), powerIntervalFromScaled (7326242929935659/8000000000000000:ℚ) (8793942983034,8795578614409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715)⟩,⟨powerIntervalFromScaled (222080624184841761/500000000000000000:ℚ) (3055744286666,3060991129700), powerIntervalFromScaled (4127183723680459/8000000000000000:ℚ) (3802811020310,3808135160541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24845805508677,24950228310079), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25264029846616,25372162050332)⟩,⟨powerIntervalFromScaled (389908255651341761/500000000000000000:ℚ) (6953754452277,6957411134208), powerIntervalFromScaled (6884643316974059/8000000000000000:ℚ) (8030478777419,8033028038490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25811128405966,25924161566534), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575)⟩,⟨powerIntervalFromScaled (53085821473997453/62500000000000000:ℚ) (7878164303615,7880883588495), powerIntervalFromScaled (929210521571012161/1000000000000000000:ℚ) (8982974445727,8984368731363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811)⟩,⟨powerIntervalFromScaled (28307034000391203/62500000000000000:ℚ) (3144094682788,3149363328917), powerIntervalFromScaled (525891495894612161/1000000000000000000:ℚ) (3910901350224,3916217989375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25264029846616,25372162050332), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25686020724735,25797928362802)⟩,⟨powerIntervalFromScaled (49666455478059953/62500000000000000:ℚ) (7148000943107,7151474652077), powerIntervalFromScaled (876807681593712161/1000000000000000000:ℚ) (8252641597853,8254935399432)⟩⟩])

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26602812589402,26723032906134)⟩,⟨powerIntervalFromScaled (172230974091179519/200000000000000000:ℚ) (8038310782090,8040851186979), powerIntervalFromScaled (942298839096258421/1000000000000000000:ℚ) (9168410028738,9169561972797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163)⟩,⟨powerIntervalFromScaled (92263206816299519/200000000000000000:ℚ) (3229677602762,3234963941272), powerIntervalFromScaled (535538713599158421/1000000000000000000:ℚ) (4016147971485,4021453151886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25686020724735,25797928362802), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26111783034234,26227532517401)⟩,⟨powerIntervalFromScaled (161844217391859519/200000000000000000:ℚ) (7340097716423,7343382970811), powerIntervalFromScaled (892748800222958421/1000000000000000000:ℚ) (8472739853944,8474772044190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26602812589402,26723032906134), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27003494299156,27127394096515)⟩,⟨powerIntervalFromScaled (872591016416092673/1000000000000000000:ℚ) (8194728691153,8197089927891), powerIntervalFromScaled (238760796247928379/250000000000000000:ℚ) (9350116533544,9351025750772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744)⟩,⟨powerIntervalFromScaled (469369788860592673/1000000000000000000:ℚ) (3312375912090,3317676227134), powerIntervalFromScaled (136209377778653379/250000000000000000:ℚ) (4118423997584,4123714218079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26111783034234,26227532517401), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26541321635538,26660979751278)⟩,⟨powerIntervalFromScaled (823488060899292673/1000000000000000000:ℚ) (7529908634225,7533000536654), powerIntervalFromScaled (227100437617003379/250000000000000000:ℚ) (8690629131293,8692394194604)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27003494299156,27127394096515), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27407407471286,27535044409848)⟩,⟨powerIntervalFromScaled (176735932737609831/200000000000000000:ℚ) (8347298581610,8349480899552), powerIntervalFromScaled (967441466210472461/1000000000000000000:ℚ) (9527964601054,9528631303069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933)⟩,⟨powerIntervalFromScaled (95414383068629831/200000000000000000:ℚ) (3392077841149,3397388797467), powerIntervalFromScaled (553785821418972461/1000000000000000000:ℚ) (4217607676039,4222879877931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26541321635538,26660979751278), powerIntervalFromScaled (324771174371/205579776000:ℚ) (26974641358718,27098275269273)⟩,⟨powerIntervalFromScaled (167492479465249831/200000000000000000:ℚ) (7717301393521,7720195620936), powerIntervalFromScaled (923764552152972461/1000000000000000000:ℚ) (8906168777421,8907661824912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27407407471286,27535044409848), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27814555866622,27945987899383)⟩,⟨powerIntervalFromScaled (178883786032355993/200000000000000000:ℚ) (8495904810364,8497908982063), powerIntervalFromScaled (979491628926545943/1000000000000000000:ℚ) (9701828629403,9702253610799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866)⟩,⟨powerIntervalFromScaled (96884111174355993/200000000000000000:ℚ) (3468676813520,3473995441803), powerIntervalFromScaled (562381616374845943/1000000000000000000:ℚ) (4313582229513,4318833782186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (26974641358718,27098275269273), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27411747003908,27539424244350)⟩,⟨powerIntervalFromScaled (170228463780995993/200000000000000000:ℚ) (7902147397932,7904840191508), powerIntervalFromScaled (938835263423245943/1000000000000000000:ℚ) (9119221779483,9120438539286)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27814555866622,27945987899383), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28638573264374,28777770507323)⟩,⟨powerIntervalFromScaled (873803226944888219/1000000000000000000:ℚ) (8211364364361,8213706290502), powerIntervalFromScaled (206589169643801847/200000000000000000:ℚ) (10484196404553,10484914821726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404)⟩,⟨powerIntervalFromScaled (460410145689488219/1000000000000000000:ℚ) (3220417021917,3225701605948), powerIntervalFromScaled (121782802145421847/200000000000000000:ℚ) (4844768195775,4849851366161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27411747003908,27539424244350), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28297335113590,28433303100815)⟩,⟨powerIntervalFromScaled (833522340673488219/1000000000000000000:ℚ) (7664319107728,7667269898536), powerIntervalFromScaled (199699821513641847/200000000000000000:ℚ) (9978082105181,9978113786792)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28638573264374,28777770507323), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29475576159252,29622773899283)⟩,⟨powerIntervalFromScaled (892158080365633433/1000000000000000000:ℚ) (8464551257492,8466593330148), powerIntervalFromScaled (1055949053677880667/1000000000000000000:ℚ) (10826507030551,10827753021132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771)⟩,⟨powerIntervalFromScaled (471963437112533433/1000000000000000000:ℚ) (3339148302379,3344452498191), powerIntervalFromScaled (624978104026680667/1000000000000000000:ℚ) (5032610072302,5037613025224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28297335113590,28433303100815), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29198123782117,29342657083047)⟩,⟨powerIntervalFromScaled (858034265287233433/1000000000000000000:ℚ) (7995794148112,7998382496593), powerIntervalFromScaled (1027937372054280667/1000000000000000000:ℚ) (10410125071181,10410731445578)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29475576159252,29622773899283), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30325593890817,30481029705653)⟩,⟨powerIntervalFromScaled (113634786373352359/125000000000000000:ℚ) (8700085863808,8701839153178), powerIntervalFromScaled (33672812177122859/31250000000000000:ℚ) (11150779353809,11152539616248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199)⟩,⟨powerIntervalFromScaled (60258255453164859/125000000000000000:ℚ) (3444075704816,3449392138593), powerIntervalFromScaled (19987588585079109/31250000000000000:ℚ) (5205568414793,5210488527925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29198123782117,29342657083047), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30114150373149,30267526470058)⟩,⟨powerIntervalFromScaled (110166631659164859/125000000000000000:ℚ) (8314937303065,8317157910398), powerIntervalFromScaled (8251403641472121/7812500000000000:ℚ) (10829956247320,10831207634664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30325593890817,30481029705653), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31188655479211,31352569216588)⟩,⟨powerIntervalFromScaled (184910087262270717/200000000000000000:ℚ) (8917239419281,8918718290252), powerIntervalFromScaled (17151152144410857/15625000000000000:ℚ) (11456158015358,11458415108948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952)⟩,⟨powerIntervalFromScaled (98140945004190717/200000000000000000:ℚ) (3534606629641,3539929898890), powerIntervalFromScaled (10199585518417107/15625000000000000:ℚ) (5362898696111,5367736227239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30114150373149,30267526470058), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31045451808306,31207951070043)⟩,⟨powerIntervalFromScaled (180681216908910717/200000000000000000:ℚ) (8620899886286,8622751304600), powerIntervalFromScaled (33850372580868589/31250000000000000:ℚ) (11236654406657,11238553169497)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31188655479211,31352569216588), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (431742773960437231/500000000000000000:ℚ) (8070111421302,8072615753840), powerIntervalFromScaled (1206185812408164937/1000000000000000000:ℚ) (13144987770789,13150197869428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (211395345331787231/500000000000000000:ℚ) (2843367408678,2848546500506), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31045451808306,31207951070043), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (424582590415187231/500000000000000000:ℚ) (7875346653299,7878069043585), powerIntervalFromScaled (1206185812408164937/1000000000000000000:ℚ) (13144987770789,13150197869428)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T17Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T17Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T17Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T17Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T17Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T17Pack4Fast.wy smallRowParametersB7T17Pack4Fast.wz smallRowParametersB7T17Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T18Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(409375663/642436800:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7538402273129/8000000000000:ℚ),(3505674273129/8000000000000:ℚ),(27001/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (943419449/6424368000:ℚ) (152681432033,155638659101)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39089708004033299/40000000000000000:ℚ) (9669305060444,9669775603675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39089708004033299/40000000000000000:ℚ) (9669305060444,9669775603675)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (943419449/6424368000:ℚ) (152681432033,155638659101), powerIntervalFromScaled (3565897591/17131648000:ℚ) (326622424648,331789242704)⟩,⟨powerIntervalFromScaled (421963162474120029/500000000000000000:ℚ) (7804471339565,7807271362667), powerIntervalFromScaled (28950563237708611/31250000000000000:ℚ) (8943565261545,8945010341204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129), powerIntervalFromScaled (7463809213/25697472000:ℚ) (675293981669,683694644415)⟩,⟨powerIntervalFromScaled (404367892388570029/500000000000000000:ℚ) (7333668080230,7336959760977), powerIntervalFromScaled (14062875101240243/15625000000000000:ℚ) (8573793725662,8575703020867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (257351689/1070728000:ℚ) (446939091095,453356516735)⟩,⟨powerIntervalFromScaled (415884798772570029/500000000000000000:ℚ) (7640786850843,7643762594889), powerIntervalFromScaled (28724214864796111/31250000000000000:ℚ) (8841601374518,8843176706811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (3565897591/17131648000:ℚ) (326622424648,331789242704), powerIntervalFromScaled (6924014977/25697472000:ℚ) (573349399042,580917802272)⟩,⟨powerIntervalFromScaled (882050359470736277/1000000000000000000:ℚ) (8324825211970,8327034139354), powerIntervalFromScaled (481055782384764671/500000000000000000:ℚ) (9451379913618,9452151640593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (675293981669,683694644415), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787)⟩,⟨powerIntervalFromScaled (838825616119236277/1000000000000000000:ℚ) (7735659507019,7738534012644), powerIntervalFromScaled (463622204533714671/500000000000000000:ℚ) (8955221948138,8956652029722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (446939091095,453356516735), powerIntervalFromScaled (5106487/16730125:ℚ) (752451024177,761433547531)⟩,⟨powerIntervalFromScaled (863998784944836277/1000000000000000000:ℚ) (8077119539724,8079615898376), powerIntervalFromScaled (475039949062414671/500000000000000000:ℚ) (9279217212641,9280221751097)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (6924014977/25697472000:ℚ) (573349399042,580917802272), powerIntervalFromScaled (10282132363/34263296000:ℚ) (725126594897,733907444708)⟩,⟨powerIntervalFromScaled (14376140116662817/15625000000000000:ℚ) (8854224031666,8855783331056), powerIntervalFromScaled (240101037393892929/250000000000000000:ℚ) (9426887545567,9427692671417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210)⟩,⟨powerIntervalFromScaled (6820592204814221/7812500000000000:ℚ) (8200831437006,8203185595374), powerIntervalFromScaled (229371477143342929/250000000000000000:ℚ) (8817878378748,8819483772747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (752451024177,761433547531), powerIntervalFromScaled (144618763/428291200:ℚ) (937774396089,948011304699)⟩,⟨powerIntervalFromScaled (28083205670853759/31250000000000000:ℚ) (8554854563829,8556787023285), powerIntervalFromScaled (235623496765517929/250000000000000000:ℚ) (9171183921396,9172332198896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (10282132363/34263296000:ℚ) (725126594897,733907444708), powerIntervalFromScaled (3399673427/10278988800:ℚ) (896357467767,906330036230)⟩,⟨powerIntervalFromScaled (462962847113270643/500000000000000000:ℚ) (8936622923154,8938076924742), powerIntervalFromScaled (965854448349579289/1000000000000000000:ℚ) (9505140559665,9505838654968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356)⟩,⟨powerIntervalFromScaled (437614056756970643/500000000000000000:ℚ) (8230932281471,8233251430940), powerIntervalFromScaled (919108188988679289/1000000000000000000:ℚ) (8840664321462,8842240842931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (937774396089,948011304699), powerIntervalFromScaled (396278647/1070728000:ℚ) (1145357055698,1156798403077)⟩,⟨powerIntervalFromScaled (450439428770920643/500000000000000000:ℚ) (8585692546904,8587587257873), powerIntervalFromScaled (944589668230379289/1000000000000000000:ℚ) (9200989249981,9202098054068)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (3399673427/10278988800:ℚ) (896357467767,906330036230), powerIntervalFromScaled (23714601907/68526592000:ℚ) (989376558946,999931038737)⟩,⟨powerIntervalFromScaled (937328978190778597/1000000000000000000:ℚ) (9097856208476,9099101002539), powerIntervalFromScaled (958181209198181651/1000000000000000000:ℚ) (9395030179411,9395878609744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1511450321429,1524607758727)⟩,⟨powerIntervalFromScaled (884861306191778597/1000000000000000000:ℚ) (8363609201873,8365772152555), powerIntervalFromScaled (907754998343581651/1000000000000000000:ℚ) (8681591816983,8683368118149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1145357055698,1156798403077), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1257612611713,1269630663767)⟩,⟨powerIntervalFromScaled (910359015687778597/1000000000000000000:ℚ) (8717996808170,8719727757127), powerIntervalFromScaled (933281250405081651/1000000000000000000:ℚ) (9040520501711,9041840168420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (23714601907/68526592000:ℚ) (989376558946,999931038737), powerIntervalFromScaled (37147071451/102789888000:ℚ) (1087385983168,1098509933811)⟩,⟨powerIntervalFromScaled (936990035066998763/1000000000000000000:ℚ) (9093050723852,9094301813321), powerIntervalFromScaled (957760011333664339/1000000000000000000:ℚ) (9388997750325,9389854363123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1511450321429,1524607758727), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825)⟩,⟨powerIntervalFromScaled (882793862365598763/1000000000000000000:ℚ) (8335078148372,8337274946699), powerIntervalFromScaled (905552635085364339/1000000000000000000:ℚ) (8650839613454,8652654052894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1257612611713,1269630663767), powerIntervalFromScaled (862020773/2141456000:ℚ) (1375570000843,1388144287349)⟩,⟨powerIntervalFromScaled (908026599713198763/1000000000000000000:ℚ) (8685386645326,8687158229297), powerIntervalFromScaled (930936406056964339/1000000000000000000:ℚ) (9007358339612,9008721071944)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (37147071451/102789888000:ℚ) (1087385983168,1098509933811), powerIntervalFromScaled (1679058693/4282912000:ℚ) (1298530825169,1310747374053)⟩,⟨powerIntervalFromScaled (924716648050324383/1000000000000000000:ℚ) (8919581376890,8921057246319), powerIntervalFromScaled (482017697565535033/500000000000000000:ℚ) (9479000701677,9479734653698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568)⟩,⟨powerIntervalFromScaled (867192411498824383/1000000000000000000:ℚ) (8120770773082,8123217267498), powerIntervalFromScaled (455043828988485033/500000000000000000:ℚ) (8714200898468,8715936586528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1375570000843,1388144287349), powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221)⟩,⟨powerIntervalFromScaled (891554006933524383/1000000000000000000:ℚ) (8456180136463,8458232299976), powerIntervalFromScaled (467608496681785033/500000000000000000:ℚ) (9067925863355,9069209807740)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (1679058693/4282912000:ℚ) (1298530825169,1310747374053), powerIntervalFromScaled (43447745813/102789888000:ℚ) (1530089188213,1543322109248)⟩,⟨powerIntervalFromScaled (229418795909773149/250000000000000000:ℚ) (8820535909375,8822137940342), powerIntervalFromScaled (956790382263611463/1000000000000000000:ℚ) (9375115292835,9375990714692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521)⟩,⟨powerIntervalFromScaled (214250303277948149/250000000000000000:ℚ) (7981735024933,7984339155280), powerIntervalFromScaled (899488739245011463/1000000000000000000:ℚ) (8566345898295,8568264310064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1905245268680,1919790637546)⟩,⟨powerIntervalFromScaled (220007082702323149/250000000000000000:ℚ) (8296961496576,8299203294022), powerIntervalFromScaled (923767624961211463/1000000000000000000:ℚ) (8906212055199,8907705047308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (43447745813/102789888000:ℚ) (1530089188213,1543322109248), powerIntervalFromScaled (23299041497/51394944000:ℚ) (1782339753582,1796496259111)⟩,⟨powerIntervalFromScaled (453182619169616077/500000000000000000:ℚ) (8662182208307,8663982599245), powerIntervalFromScaled (945349700776392897/1000000000000000000:ℚ) (9211806168238,9212900612146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396)⟩,⟨powerIntervalFromScaled (421363460055366077/500000000000000000:ℚ) (7788273316901,7791090952093), powerIntervalFromScaled (884870022575792897/1000000000000000000:ℚ) (8363729554451,8365892362055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1905245268680,1919790637546), powerIntervalFromScaled (107041121/214145600:ℚ) (2205334416373,2220680301460)⟩,⟨powerIntervalFromScaled (431973417052166077/500000000000000000:ℚ) (8076410077185,8078907243469), powerIntervalFromScaled (907834092729692897/1000000000000000000:ℚ) (8682696873832,8684471801594)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (23299041497/51394944000:ℚ) (1782339753582,1796496259111), powerIntervalFromScaled (13224689339/25697472000:ℚ) (2349953498960,2365616374909)⟩,⟨powerIntervalFromScaled (861301849067758733/1000000000000000000:ℚ) (8040315043105,8042853179867), powerIntervalFromScaled (937337393759915971/1000000000000000000:ℚ) (9097975533338,9099220171035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383)⟩,⟨powerIntervalFromScaled (792316194120358733/1000000000000000000:ℚ) (7117180735442,7120683990670), powerIntervalFromScaled (873863020561515971/1000000000000000000:ℚ) (8212185212613,8214526184656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2205334416373,2220680301460), powerIntervalFromScaled (151167271/267682000:ℚ) (2877452463128,2893941658624)⟩,⟨powerIntervalFromScaled (808469320696258733/1000000000000000000:ℚ) (7330138526323,7333433731361), powerIntervalFromScaled (895037927480815971/1000000000000000000:ℚ) (8504495463647,8506489221536)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (13224689339/25697472000:ℚ) (2349953498960,2365616374909), powerIntervalFromScaled (409375663/642436800:ℚ) (3744171307832,3761081936461)⟩,⟨powerIntervalFromScaled (739208537276170289/1000000000000000000:ℚ) (6431183851444,6435293193035), powerIntervalFromScaled (446347325052112769/500000000000000000:ℚ) (8471989117552,8474022214301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (411903806470012769/500000000000000000:ℚ) (7534177498529,7537264972268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2877452463128,2893941658624), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (419972376843712769/500000000000000000:ℚ) (7750740923016,7753599179822)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/642436800:ℚ) (3744171307832,3761081936461), powerIntervalFromScaled (11337850441/12848736000:ℚ) (7613095772535,7622625617202)⟩,⟨powerIntervalFromScaled (1827137191399/5000000000000:ℚ) (2297878335397,2302773504265), powerIntervalFromScaled (202238868663226851/250000000000000000:ℚ) (7336578471255,7339867244104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661)⟩,⟨powerIntervalFromScaled (2826364249339/10000000000000:ℚ) (1578839084448,1583061970119), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060)⟩,⟨powerIntervalFromScaled (112439003997/500000000000:ℚ) (1130589749034,1134161656329), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (11337850441/12848736000:ℚ) (7613095772535,7622625617202), powerIntervalFromScaled (2414697937/2141456000:ℚ) (12976973944317,12992567123539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (308482586763929971/500000000000000000:ℚ) (4938630920269,4943675298625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (266938269960929971/500000000000000000:ℚ) (3997951637733,4003259087559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237944012141679971/500000000000000000:ℚ) (3379788043843,3385097537662)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/2141456000:ℚ) (12976973944317,12992567123539), powerIntervalFromScaled (17638524803/12848736000:ℚ) (19888224961022,19951338740738)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24743601544089299/40000000000000000:ℚ) (4957642845256,4962679050412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26568741971925299/40000000000000000:ℚ) (5500810295477,5505569939742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37990573943457299/40000000000000000:ℚ) (9274715424524,9275725989081)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (17638524803/12848736000:ℚ) (19888224961022,19951338740738), powerIntervalFromScaled (12809128929/8565824000:ℚ) (23944649098373,24041191147866)⟩,⟨powerIntervalFromScaled (17123250030433433/1000000000000000000:ℚ) (26276687812,26503585925), powerIntervalFromScaled (674114663269458421/1000000000000000000:ℚ) (5620943835513,5625631553400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144)⟩,⟨powerIntervalFromScaled (62396420269733433/1000000000000000000:ℚ) (173753562663,174775529379), powerIntervalFromScaled (699268338797258421/1000000000000000000:ℚ) (5929951971107,5934437805741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580), powerIntervalFromScaled (429021187/267682000:ℚ) (27832054776474,27963650543563)⟩,⟨powerIntervalFromScaled (345616905757433433/1000000000000000000:ℚ) (2118194983657,2122957489118), powerIntervalFromScaled (1066360602839158421/1000000000000000000:ℚ) (10982573880505,10984065647439)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (12809128929/8565824000:ℚ) (23944649098373,24041191147866), powerIntervalFromScaled (16001022151/10278988800:ℚ) (26125716741568,26241592503250)⟩,⟨powerIntervalFromScaled (57291191413390717/200000000000000000:ℚ) (1610104657057,1614365358544), powerIntervalFromScaled (5106142729903371/7812500000000000:ℚ) (5372656292897,5377488480415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996)⟩,⟨powerIntervalFromScaled (62278621262910717/200000000000000000:ℚ) (1818908423940,1823399900605), powerIntervalFromScaled (10418036750034867/15625000000000000:ℚ) (5531515518702,5536257136825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27832054776474,27963650543563), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30334759929477,30490285188200)⟩,⟨powerIntervalFromScaled (135039304975410717/200000000000000000:ℚ) (5634126622317,5638806219867), powerIntervalFromScaled (16850867780041117/15625000000000000:ℚ) (11164753686754,11166536421979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16001022151/10278988800:ℚ) (26125716741568,26241592503250), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (178595837078287231/500000000000000000:ℚ) (2222619255886,2227461431772), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (185120661392437231/500000000000000000:ℚ) (2342232479505,2347157200582), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30334759929477,30490285188200), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (389047996473737231/500000000000000000:ℚ) (6931353584711,6935030867039), powerIntervalFromScaled (1206185812408164937/1000000000000000000:ℚ) (13144987770789,13150197869428)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T18Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T18Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (380041987/755808000:ℚ) (2234065018833,2249477261084)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (428014890571058421/1000000000000000000:ℚ) (2894837967536,2900035524550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (221487453/428291200:ℚ) (2375033565406,2390747178680)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (428014890571058421/1000000000000000000:ℚ) (2894837967536,2900035524550)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (380041987/755808000:ℚ) (2234065018833,2249477261084), powerIntervalFromScaled (4989435291/8565824000:ℚ) (3078330888061,3095013000488)⟩,⟨powerIntervalFromScaled (13383687683659953/62500000000000000:ℚ) (1052593418107,1056028137715), powerIntervalFromScaled (499513637648455381/1000000000000000000:ℚ) (3627680894542,3633007693480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2106458581403,2121562803081)⟩,⟨powerIntervalFromScaled (19467751417453703/62500000000000000:ℚ) (1819684264794,1824176531568), powerIntervalFromScaled (585292368397155381/1000000000000000000:ℚ) (4572686368936,4577866934249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2375033565406,2390747178680), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3331079680866,3347919433427)⟩,⟨powerIntervalFromScaled (11803022477791203/62500000000000000:ℚ) (876041817484,879133965553), powerIntervalFromScaled (485416782991155381/1000000000000000000:ℚ) (3479102504065,3484421986075)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (4989435291/8565824000:ℚ) (3078330888061,3095013000488), powerIntervalFromScaled (31983490061/51394944000:ℚ) (3555755517548,3572661237885)⟩,⟨powerIntervalFromScaled (363747104944018643/1000000000000000000:ℚ) (2282459197773,2287343804013), powerIntervalFromScaled (31134539505420873/62500000000000000:ℚ) (3613250829590,3618577309904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2106458581403,2121562803081), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2535111512002,2551120812466)⟩,⟨powerIntervalFromScaled (465901147485918643/1000000000000000000:ℚ) (3276678042760,3281972695619), powerIntervalFromScaled (37208741422033373/62500000000000000:ℚ) (4687810150611,4692952286026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3331079680866,3347919433427), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3875190678095,3892078944307)⟩,⟨powerIntervalFromScaled (331805334301818643/1000000000000000000:ℚ) (1995686351060,2000345853029), powerIntervalFromScaled (29554859550389623/62500000000000000:ℚ) (3348602328589,3353907820452)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (31983490061/51394944000:ℚ) (3555755517548,3572661237885), powerIntervalFromScaled (4253796047/6424368000:ℚ) (4070641274479,4087458622452)⟩,⟨powerIntervalFromScaled (98845888108380219/250000000000000000:ℚ) (2578177918457,2583239932531), powerIntervalFromScaled (20930424510945299/40000000000000000:ℚ) (3882353037492,3887672082829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2535111512002,2551120812466), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453)⟩,⟨powerIntervalFromScaled (125441022108355219/250000000000000000:ℚ) (3651581065772,3656908209881), powerIntervalFromScaled (25013000533129299/40000000000000000:ℚ) (5036691381418,5041692477466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3875190678095,3892078944307), powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300)⟩,⟨powerIntervalFromScaled (89015855637180219/250000000000000000:ℚ) (2212370931622,2217205608515), powerIntervalFromScaled (19652683868757299/40000000000000000:ℚ) (3541052184662,3546375811591)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/6424368000:ℚ) (4070641274479,4087458622452), powerIntervalFromScaled (70107615067/102789888000:ℚ) (4342264412550,4358912160332)⟩,⟨powerIntervalFromScaled (220607016592720029/500000000000000000:ℚ) (3026169445690,3031408169461), powerIntervalFromScaled (504432826148837229/1000000000000000000:ℚ) (3679987596163,3685314856234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3259412163277,3276216460094)⟩,⟨powerIntervalFromScaled (274741801604620029/500000000000000000:ℚ) (4169828668895,4175109976972), powerIntervalFromScaled (610793701410237229/1000000000000000000:ℚ) (4866631287500,4871705655340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4775545741582,4791763562454)⟩,⟨powerIntervalFromScaled (198964446486620029/500000000000000000:ℚ) (2602459819801,2607534137942), powerIntervalFromScaled (465085567036837229/1000000000000000000:ℚ) (3268302150894,3273595393916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (70107615067/102789888000:ℚ) (4342264412550,4358912160332), powerIntervalFromScaled (12025748897/17131648000:ℚ) (4623409017812,4639799201876)⟩,⟨powerIntervalFromScaled (445872748217551899/1000000000000000000:ℚ) (3072960510228,3078211888630), powerIntervalFromScaled (7929058211796493/15625000000000000:ℚ) (3712290379007,3717617385508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3259412163277,3276216460094), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651)⟩,⟨powerIntervalFromScaled (555879010540051899/1000000000000000000:ℚ) (4240915952336,4246183427169), powerIntervalFromScaled (19242029702571111/31250000000000000:ℚ) (4924368716244,4929419156430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4775545741582,4791763562454), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5098376091720,5114155448001)⟩,⟨powerIntervalFromScaled (398437123605051899/1000000000000000000:ℚ) (2607316803907,2612393543701), powerIntervalFromScaled (7252056135183993/15625000000000000:ℚ) (3258513559546,3263805115571)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (12025748897/17131648000:ℚ) (4623409017812,4639799201876), powerIntervalFromScaled (74201371697/102789888000:ℚ) (4914124545667,4930166016857)⟩,⟨powerIntervalFromScaled (447125538012236277/1000000000000000000:ℚ) (3085581828492,3090836443066), powerIntervalFromScaled (507093426163425311/1000000000000000000:ℚ) (3708376532064,3713703591014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152)⟩,⟨powerIntervalFromScaled (558714115882736277/1000000000000000000:ℚ) (4272550215314,4277810978258), powerIntervalFromScaled (617150693007725311/1000000000000000000:ℚ) (4940800447248,4945843898272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5098376091720,5114155448001), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5432666654959,5447893314477)⟩,⟨powerIntervalFromScaled (395352808250236277/1000000000000000000:ℚ) (2577885065918,2582946929585), powerIntervalFromScaled (459596718772625311/1000000000000000000:ℚ) (3212108793854,3217391771038)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (74201371697/102789888000:ℚ) (4914124545667,4930166016857), powerIntervalFromScaled (50149873903/68526592000:ℚ) (5063086547736,5078918502649)⟩,⟨powerIntervalFromScaled (115027622998456503/250000000000000000:ℚ) (3217355613626,3222639609181), powerIntervalFromScaled (490990596055929533/1000000000000000000:ℚ) (3537615121336,3542938559649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3938836160628,3955706188989)⟩,⟨powerIntervalFromScaled (143107930839956503/250000000000000000:ℚ) (4426654496826,4431877762670), powerIntervalFromScaled (602665431058829533/1000000000000000000:ℚ) (4772313277179,4777424595708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5432666654959,5447893314477), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5604128403302,5619034648389)⟩,⟨powerIntervalFromScaled (101524719354956503/250000000000000000:ℚ) (2680882468511,2685994299718), powerIntervalFromScaled (439136385126729533/1000000000000000000:ℚ) (3005375181035,3010607945847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (50149873903/68526592000:ℚ) (5063086547736,5078918502649), powerIntervalFromScaled (19062062503/25697472000:ℚ) (5214459313892,5230057797868)⟩,⟨powerIntervalFromScaled (458025123929155743/1000000000000000000:ℚ) (3196075936744,3201355725112), powerIntervalFromScaled (244232576230364671/500000000000000000:ℚ) (3511065451751,3516387269896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3938836160628,3955706188989), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656)⟩,⟨powerIntervalFromScaled (571039688850355743/1000000000000000000:ℚ) (4410937920573,4416165370653), powerIntervalFromScaled (300445095585764671/500000000000000000:ℚ) (4751791535395,4756910538327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5604128403302,5619034648389), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5778477691014,5793033498419)⟩,⟨powerIntervalFromScaled (401727553874055743/1000000000000000000:ℚ) (2638831318082,2643923453610), powerIntervalFromScaled (217180483452064671/500000000000000000:ℚ) (2957751987797,2962970318356)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (19062062503/25697472000:ℚ) (5214459313892,5230057797868), powerIntervalFromScaled (154543378339/205579776000:ℚ) (5368248715372,5383589392102)⟩,⟨powerIntervalFromScaled (1777753018464923/3906250000000000:ℚ) (3166350847465,3171624415313), powerIntervalFromScaled (242552522555779009/500000000000000000:ℚ) (3475839051792,3481158271435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4230178465527,4246905926625)⟩,⟨powerIntervalFromScaled (17774159977335009/31250000000000000:ℚ) (4385385292131,4390619372046), powerIntervalFromScaled (299120448102679009/500000000000000000:ℚ) (4721217670753,4726347884176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5778477691014,5793033498419), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5955721831969,5969896699814)⟩,⟨powerIntervalFromScaled (1548726726389923/3906250000000000:ℚ) (2588572118700,2593639440048), powerIntervalFromScaled (214351603699679009/500000000000000000:ℚ) (2901641181760,2906841079807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (154543378339/205579776000:ℚ) (5368248715372,5383589392102), powerIntervalFromScaled (26098376109/34263296000:ℚ) (5524460559140,5539518714115)⟩,⟨powerIntervalFromScaled (28209563532375779/62500000000000000:ℚ) (3128292069508,3133557082714), powerIntervalFromScaled (120228554485642929/250000000000000000:ℚ) (3432060998257,3437376267963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4230178465527,4246905926625), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994)⟩,⟨powerIntervalFromScaled (35352210326882029/62500000000000000:ℚ) (4350088586435,4355331469837), powerIntervalFromScaled (148680310731767929/250000000000000000:ℚ) (4680695977942,4685840607765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5955721831969,5969896699814), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6135868056816,6149631009100)⟩,⟨powerIntervalFromScaled (24396361688719529/62500000000000000:ℚ) (2530293347627,2535330124465), powerIntervalFromScaled (105541726570717929/250000000000000000:ℚ) (2837241170390,2842417975069)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (26098376109/34263296000:ℚ) (5524460559140,5539518714115), powerIntervalFromScaled (158637134969/205579776000:ℚ) (5683100589427,5697851133317)⟩,⟨powerIntervalFromScaled (223386792258920643/500000000000000000:ℚ) (3082034400277,3087288112834), powerIntervalFromScaled (237948392970807543/500000000000000000:ℚ) (3379878945619,3385188450493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4532805670177,4549287651571)⟩,⟨powerIntervalFromScaled (280814966346220643/500000000000000000:ℚ) (4305162312473,4310415801350), powerIntervalFromScaled (295167551926057543/500000000000000000:ℚ) (4630352955462,4635514788462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6135868056816,6149631009100), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6318923515049,6332243106051)⟩,⟨powerIntervalFromScaled (191667193622220643/500000000000000000:ℚ) (2464212401770,2469212191119), powerIntervalFromScaled (207378018087007543/500000000000000000:ℚ) (2764778388119,2769926675526)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (158637134969/205579776000:ℚ) (5683100589427,5697851133317), powerIntervalFromScaled (40171003321/51394944000:ℚ) (5844174489218,5858591961167)⟩,⟨powerIntervalFromScaled (44137036866541571/100000000000000000:ℚ) (3027735967545,3032975131834), powerIntervalFromScaled (470057048896579289/1000000000000000000:ℚ) (3319463387449,3324764760227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4532805670177,4549287651571), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819)⟩,⟨powerIntervalFromScaled (55676049450021571/100000000000000000:ℚ) (4250743653461,4256009079572), powerIntervalFromScaled (585086540821579289/1000000000000000000:ℚ) (4570337458560,4575518764680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6318923515049,6332243106051), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6504895277005,6517739595586)⟩,⟨powerIntervalFromScaled (37545560522351571/100000000000000000:ℚ) (2390576489886,2395532037003), powerIntervalFromScaled (406474756334379289/1000000000000000000:ℚ) (2684508120153,2689621604591)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (40171003321/51394944000:ℚ) (5844174489218,5858591961167), powerIntervalFromScaled (82388884957/102789888000:ℚ) (6173646331547,6187319807055)⟩,⟨powerIntervalFromScaled (418590101358978597/1000000000000000000:ℚ) (2802193682040,2807357032820), powerIntervalFromScaled (472280218306464339/1000000000000000000:ℚ) (3342422865937,3347727515038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261)⟩,⟨powerIntervalFromScaled (534926260538378597/1000000000000000000:ℚ) (4009440224170,4014746255063), powerIntervalFromScaled (587860531752264339/1000000000000000000:ℚ) (4602026310219,4607197475430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6504895277005,6517739595586), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6885615609080,6897411808692)⟩,⟨powerIntervalFromScaled (347580901195278597/1000000000000000000:ℚ) (2135801711586,2140578162827), powerIntervalFromScaled (406208139527764339/1000000000000000000:ℚ) (2681936229242,2687048541676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (82388884957/102789888000:ℚ) (6173646331547,6187319807055), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6512920378167,6525743635090)⟩,⟨powerIntervalFromScaled (403217021946624383/1000000000000000000:ℚ) (2653136103529,2658235047159), powerIntervalFromScaled (227704680146585033/500000000000000000:ℚ) (3169447028194,3174721262754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287)⟩,⟨powerIntervalFromScaled (520335795326924383/1000000000000000000:ℚ) (3850692738720,3856014097217), powerIntervalFromScaled (285984672941485033/500000000000000000:ℚ) (4421432131089,4426656796257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6885615609080,6897411808692), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347)⟩,⟨powerIntervalFromScaled (326921479620924383/1000000000000000000:ℚ) (1952921019134,1957542032901), powerIntervalFromScaled (192106216269935033/500000000000000000:ℚ) (2472462248182,2477466793989)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6512920378167,6525743635090), powerIntervalFromScaled (44264759951/51394944000:ℚ) (7221047824054,7231840583517)⟩,⟨powerIntervalFromScaled (87205834053048149/250000000000000000:ℚ) (2146963545470,2151748728701), powerIntervalFromScaled (447066581780992897/1000000000000000000:ℚ) (3084987503984,3090241967849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433)⟩,⟨powerIntervalFromScaled (116752665880148149/250000000000000000:ℚ) (3288083461659,3293379984475), powerIntervalFromScaled (564442129132192897/1000000000000000000:ℚ) (4336689467932,4341935584944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8098480081713,8106318918214)⟩,⟨powerIntervalFromScaled (65343875685623149/250000000000000000:ℚ) (1408391358692,1412391819976), powerIntervalFromScaled (370550209223592897/1000000000000000000:ℚ) (2345087616455,2350014197936)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (44264759951/51394944000:ℚ) (7221047824054,7231840583517), powerIntervalFromScaled (23155819133/25697472000:ℚ) (7968893978470,7977197626341)⟩,⟨powerIntervalFromScaled (300143723924558733/1000000000000000000:ℚ) (1723721812902,1728112650505), powerIntervalFromScaled (393466586712715971/1000000000000000000:ℚ) (2559938024908,2564990578906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455)⟩,⟨powerIntervalFromScaled (418727196413158733/1000000000000000000:ℚ) (2803534479820,2808698356923), powerIntervalFromScaled (511974078559915971/1000000000000000000:ℚ) (3760632230451,3765958098747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8098480081713,8106318918214), powerIntervalFromScaled (814772927/856582400:ℚ) (8966501513315,8970989568686)⟩,⟨powerIntervalFromScaled (200764529690058733/1000000000000000000:ℚ) (957953840513,961210775185), powerIntervalFromScaled (305723360946815971/1000000000000000000:ℚ) (1770732166593,1775173633666)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (23155819133/25697472000:ℚ) (7968893978470,7977197626341), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (156627442814970289/1000000000000000000:ℚ) (666559957142,669177278855), powerIntervalFromScaled (165400301076612769/500000000000000000:ℚ) (1986864586431,1991516258541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (224881800559562769/500000000000000000:ℚ) (3112212473284,3117473671289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8966501513315,8970989568686), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (30615256079270289/1000000000000000000:ℚ) (61406369946,61860581154), powerIntervalFromScaled (115519924334362769/500000000000000000:ℚ) (1176129231773,1179777595251)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13290046645990,13307477845325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (56217420915476851/250000000000000000:ℚ) (1130528612152,1134100415042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15167171260344,15196313775481)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3919413775481/10000000000000:ℚ) (2545454902972,2550499811379)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13290046645990,13307477845325), powerIntervalFromScaled (31343332393/25697472000:ℚ) (15387669293718,15418260949470)⟩,⟨powerIntervalFromScaled (524127941689221/7812500000000000:ℚ) (193166470512,194272840927), powerIntervalFromScaled (179610044197435033/500000000000000000:ℚ) (2241081616874,2245937129733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609), powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131156898517485033/500000000000000000:ℚ) (1415783255929,1419793958601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15167171260344,15196313775481), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17624525621307,17670613104091)⟩,⟨powerIntervalFromScaled (3981263093306567/15625000000000000:ℚ) (1356940145983,1360867748136), powerIntervalFromScaled (292227651928485033/500000000000000000:ℚ) (4563136138456,4568319704863)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (31343332393/25697472000:ℚ) (15387669293718,15418260949470), powerIntervalFromScaled (64733543101/51394944000:ℚ) (16498842956501,16536956292593)⟩,⟨powerIntervalFromScaled (223529069069736277/1000000000000000000:ℚ) (1120696281169,1124251230390), powerIntervalFromScaled (196544718246814671/500000000000000000:ℚ) (2556354259766,2561404932979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574)⟩,⟨powerIntervalFromScaled (127244514038636277/1000000000000000000:ℚ) (492073914100,494223103250), powerIntervalFromScaled (151149643245864671/500000000000000000:ℚ) (1741835848588,1746246411961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17624525621307,17670613104091), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18928063318728,18983800755998)⟩,⟨powerIntervalFromScaled (447214701828636277/1000000000000000000:ℚ) (3086480737482,3091735579686), powerIntervalFromScaled (318886941417064671/500000000000000000:ℚ) (5183837740547,5188768724091)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (64733543101/51394944000:ℚ) (16498842956501,16536956292593), powerIntervalFromScaled (131513964517/102789888000:ℚ) (17070121217610,17112238316797)⟩,⟨powerIntervalFromScaled (304356964055251899/1000000000000000000:ℚ) (1759182942395,1763612140517), powerIntervalFromScaled (12422812452802361/31250000000000000:ℚ) (2598649725035,2603722134308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15597073334517,15629054792574), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16201752049818,16237819329183)⟩,⟨powerIntervalFromScaled (214180001856851899/1000000000000000000:ℚ) (1052887830412,1056323083238), powerIntervalFromScaled (9690253116508611/31250000000000000:ℚ) (1807783573473,1812263667875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18928063318728,18983800755998), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19598671227361,19659537383508)⟩,⟨powerIntervalFromScaled (547279000277951899/1000000000000000000:ℚ) (4145411718515,4150697374961), powerIntervalFromScaled (5095780509068559/7812500000000000:ℚ) (5356736211495,5361577104195)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (131513964517/102789888000:ℚ) (17070121217610,17112238316797), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994)⟩,⟨powerIntervalFromScaled (164368685489820029/500000000000000000:ℚ) (1968787679830,1973423130068), powerIntervalFromScaled (425935299796137229/1000000000000000000:ℚ) (2874314256297,2879504610513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16201752049818,16237819329183), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (120950227100220029/500000000000000000:ℚ) (1257761477933,1261540558589), powerIntervalFromScaled (342036400239337229/1000000000000000000:ℚ) (2086215240366,2090951872263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19598671227361,19659537383508), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (290796185977370029/500000000000000000:ℚ) (4530520057238,4535713654658), powerIntervalFromScaled (690925484125937229/1000000000000000000:ℚ) (5826884077172,5831439898613)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222)⟩ ![
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994), powerIntervalFromScaled (269168563979/205579776000:ℚ) (17946731664693,17995163996129)⟩,⟨powerIntervalFromScaled (184805529207232641/500000000000000000:ℚ) (2336410147542,2341331059172), powerIntervalFromScaled (16918902565653299/40000000000000000:ℚ) (2845154387913,2850334143285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17132066645344,17174623270568)⟩,⟨powerIntervalFromScaled (143153112295532641/500000000000000000:ℚ) (1608875352566,1613134583931), powerIntervalFromScaled (13636739663409299/40000000000000000:ℚ) (2076261982481,2080990417222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20628228650940,20697174915959)⟩,⟨powerIntervalFromScaled (316304859745082641/500000000000000000:ℚ) (5122634846415,5127595735795), powerIntervalFromScaled (27726946244973299/40000000000000000:ℚ) (5854601926112,5859139183375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (269168563979/205579776000:ℚ) (17946731664693,17995163996129), powerIntervalFromScaled (135607721147/102789888000:ℚ) (18244200406761,18294821413180)⟩,⟨powerIntervalFromScaled (47645739610395121/125000000000000000:ℚ) (2443875426465,2448863319431), powerIntervalFromScaled (435671981914465021/1000000000000000000:ℚ) (2970802270467,2976024666129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17132066645344,17174623270568), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482)⟩,⟨powerIntervalFromScaled (37462426868532621/125000000000000000:ℚ) (1719995542822,1724382288500), powerIntervalFromScaled (355511777444665021/1000000000000000000:ℚ) (2207365577909,2212196567273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20628228650940,20697174915959), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20977736856566,21049480988810)⟩,⟨powerIntervalFromScaled (81164451938482621/125000000000000000:ℚ) (5321449813237,5326309756505), powerIntervalFromScaled (711137939477465021/1000000000000000000:ℚ) (6077567854487,6081948951652)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738)⟩ ![
    ⟨⟨powerIntervalFromScaled (135607721147/102789888000:ℚ) (18244200406761,18294821413180), powerIntervalFromScaled (91087440203/68526592000:ℚ) (18544307456024,18597159365921)⟩,⟨powerIntervalFromScaled (196178269053410239/500000000000000000:ℚ) (2549394627638,2554441627597), powerIntervalFromScaled (112002710016460657/250000000000000000:ℚ) (3094510700752,3099767559585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17448402095440,17493219368482), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17767860319074,17814987570710)⟩,⟨powerIntervalFromScaled (156388353487360239/500000000000000000:ℚ) (1830726755651,1835230216153), powerIntervalFromScaled (92448415136185657/250000000000000000:ℚ) (2338096541066,2343018558232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20977736856566,21049480988810), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21330413229154,21405008009640)⟩,⟨powerIntervalFromScaled (332855091543660239/500000000000000000:ℚ) (5518865482131,5523614556657), powerIntervalFromScaled (182198926109435657/250000000000000000:ℚ) (6299274106172,6303488193985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (91087440203/68526592000:ℚ) (18544307456024,18597159365921), powerIntervalFromScaled (68827299731/51394944000:ℚ) (18847056186905,18902181484593)⟩,⟨powerIntervalFromScaled (100795040070280219/250000000000000000:ℚ) (2652781791411,2657880567764), powerIntervalFromScaled (459986114239872423/1000000000000000000:ℚ) (3216085179605,3221368929715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17767860319074,17814987570710), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788)⟩,⟨powerIntervalFromScaled (81383861646530219/250000000000000000:ℚ) (1940837608086,1945447502457), powerIntervalFromScaled (383761231259372423/1000000000000000000:ℚ) (2468221811807,2473223917772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21330413229154,21405008009640), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21686261909432,21763760435964)⟩,⟨powerIntervalFromScaled (170447684398530219/250000000000000000:ℚ) (5714689205169,5719318212338), powerIntervalFromScaled (746144009376972423/1000000000000000000:ℚ) (6519519456320,6523556460725)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (73/128:ℚ) (2939856290437,2956412108412)⟩ ![
    ⟨⟨powerIntervalFromScaled (68827299731/51394944000:ℚ) (18847056186905,18902181484593), powerIntervalFromScaled (184221758721/137053184000:ℚ) (18999422231731,19055700234516)⟩,⟨powerIntervalFromScaled (105905995409246793/250000000000000000:ℚ) (2851557728919,2856739848653), powerIntervalFromScaled (28510984021527123/62500000000000000:ℚ) (3177241664339,3182517557972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18252912562885,18303598011599)⟩,⟨powerIntervalFromScaled (86990734686821793/250000000000000000:ℚ) (2139231920408,2144011064099), powerIntervalFromScaled (23810345128295873/62500000000000000:ℚ) (2441998711017,2446985493855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21686261909432,21763760435964), powerIntervalFromScaled (98271858029/68526592000:ℚ) (21865377151753,21944347561522)⟩,⟨powerIntervalFromScaled (176886138472421793/250000000000000000:ℚ) (6032758063474,6037171508294), powerIntervalFromScaled (46565029815314623/62500000000000000:ℚ) (6505438587370,6509487239017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2939856290437,2956412108412), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (184221758721/137053184000:ℚ) (18999422231731,19055700234516), powerIntervalFromScaled (16315063367/12092928000:ℚ) (19152449952907,19209891377205)⟩,⟨powerIntervalFromScaled (428870696676901043/1000000000000000000:ℚ) (2903297381080,2908497845540), powerIntervalFromScaled (461774483704209947/1000000000000000000:ℚ) (3234367368904,3239654581257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18252912562885,18303598011599), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18416162823412,18468059365745)⟩,⟨powerIntervalFromScaled (354219729792301043/1000000000000000000:ℚ) (2195656188139,2200478486732), powerIntervalFromScaled (387591282558209947/1000000000000000000:ℚ) (2504289888644,2509312412402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (21865377151753,21944347561522), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22045287011908,22125742697406)⟩,⟨powerIntervalFromScaled (715466188679101043/1000000000000000000:ℚ) (6131680119507,6136021517198), powerIntervalFromScaled (753359615724309947/1000000000000000000:ℚ) (6611825523995,6615785091201)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (75/128:ℚ) (3118285105875,3134998283832)⟩ ![
    ⟨⟨powerIntervalFromScaled (16315063367/12092928000:ℚ) (19152449952907,19209891377205), powerIntervalFromScaled (556759032793/411159552000:ℚ) (19306139766400,19364755360237)⟩,⟨powerIntervalFromScaled (54253046727656149/125000000000000000:ℚ) (2954404352664,2959621627033), powerIntervalFromScaled (467280474812284221/1000000000000000000:ℚ) (3290858912174,3296155881366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18416162823412,18468059365745), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18580197086281,18633317305354)⟩,⟨powerIntervalFromScaled (45049457608968649/125000000000000000:ℚ) (2251803551602,2256666708638), powerIntervalFromScaled (394136669323984221/1000000000000000000:ℚ) (2566309203840,2571365083549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22045287011908,22125742697406), powerIntervalFromScaled (99015454071/68526592000:ℚ) (22225992000174,22307946393023)⟩,⟨powerIntervalFromScaled (90413509965168649/125000000000000000:ℚ) (6230104791461,6234372213846), powerIntervalFromScaled (761599578090884221/1000000000000000000:ℚ) (6717734994228,6721603418303)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3118285105875,3134998283832), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (556759032793/411159552000:ℚ) (19306139766400,19364755360237), powerIntervalFromScaled (46567159259/34263296000:ℚ) (19460492086906,19520292629837)⟩,⟨powerIntervalFromScaled (439084690949492849/1000000000000000000:ℚ) (3004858373724,3010090987789), powerIntervalFromScaled (3781546959034257/8000000000000000:ℚ) (3346695130060,3352000363580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18580197086281,18633317305354), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585)⟩,⟨powerIntervalFromScaled (366490422937592849/1000000000000000000:ℚ) (2307649430444,2312551215224), powerIntervalFromScaled (3204810788432657/8000000000000000:ℚ) (2628031502258,2633118423469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (22225992000174,22307946393023), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22407492625233,22490959196088)⟩,⟨powerIntervalFromScaled (731069914326892849/1000000000000000000:ℚ) (6328010134928,6332201741584), powerIntervalFromScaled (6158080212035057/8000000000000000:ℚ) (6823144206351,6826919520641)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (77/128:ℚ) (3302418032556,3319244463222)⟩ ![
    ⟨⟨powerIntervalFromScaled (46567159259/34263296000:ℚ) (19460492086906,19520292629837), powerIntervalFromScaled (560852789423/411159552000:ℚ) (19615507327854,19676503630885)⟩,⟨powerIntervalFromScaled (222025664908759141/500000000000000000:ℚ) (3054639643258,3059886190505), powerIntervalFromScaled (239006412652897303/500000000000000000:ℚ) (3401855318069,3407167391877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18910619796552,18966225283638)⟩,⟨powerIntervalFromScaled (186251855379909141/500000000000000000:ℚ) (2363169847942,2368108095149), powerIntervalFromScaled (203492495290547303/500000000000000000:ℚ) (2689432208556,2694547926938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22407492625233,22490959196088), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22589789394183,22674781652629)⟩,⟨powerIntervalFromScaled (369375691825109141/500000000000000000:ℚ) (6425374552156,6429488589708), powerIntervalFromScaled (388920313740097303/500000000000000000:ℚ) (6928030711836,6931711041055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3302418032556,3319244463222), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (560852789423/411159552000:ℚ) (19615507327854,19676503630885), powerIntervalFromScaled (281449833869/205579776000:ℚ) (19771185901422,19833388806930)⟩,⟨powerIntervalFromScaled (11223099399046121/25000000000000000:ℚ) (3103728818393,3108987955066), powerIntervalFromScaled (120809625394923109/250000000000000000:ℚ) (3456319220999,3461636778616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18910619796552,18966225283638), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771)⟩,⟨powerIntervalFromScaled (9460880570791121/25000000000000000:ℚ) (2418341408122,2423314017407), powerIntervalFromScaled (103321817440948109/250000000000000000:ℚ) (2750487305424,2755629646331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22589789394183,22674781652629), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22772882812553,22859414307004)⟩,⟨powerIntervalFromScaled (18658804564868621/25000000000000000:ℚ) (6522176784721,6526211586135), powerIntervalFromScaled (196460262896773109/250000000000000000:ℚ) (7032372398264,7035955957805)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (79/128:ℚ) (3492282158188,3509176028281)⟩ ![
    ⟨⟨powerIntervalFromScaled (281449833869/205579776000:ℚ) (19771185901422,19833388806930), powerIntervalFromScaled (188315515351/137053184000:ℚ) (19927528218539,19990948600193)⟩,⟨powerIntervalFromScaled (453702318608979911/1000000000000000000:ℚ) (3152107004235,3157377448391), powerIntervalFromScaled (244185031588030901/500000000000000000:ℚ) (3510067023257,3515388774820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19077009328119,19133876488771), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19244185030385,19302326612314)⟩,⟨powerIntervalFromScaled (384284661278679911/1000000000000000000:ℚ) (2473141274530,2478146210053), powerIntervalFromScaled (209753932194080901/500000000000000000:ℚ) (2811173314075,2816340172071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22772882812553,22859414307004), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22956773384307,23044857701908)⟩,⟨powerIntervalFromScaled (753872009722079911/1000000000000000000:ℚ) (6618395906568,6622349890423), powerIntervalFromScaled (396880486673780901/500000000000000000:ℚ) (7136147482553,7139632577802)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3492282158188,3509176028281), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (188315515351/137053184000:ℚ) (19927528218539,19990948600193), powerIntervalFromScaled (35437089023/25697472000:ℚ) (20084534688896,20149183451580)⟩,⟨powerIntervalFromScaled (458386050586418643/1000000000000000000:ℚ) (3199755744343,3205036274868), powerIntervalFromScaled (123351794615324357/250000000000000000:ℚ) (3563079339744,3568404061050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19244185030385,19302326612314), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683)⟩,⟨powerIntervalFromScaled (390051731771018643/1000000000000000000:ℚ) (2527547150493,2532582440421), powerIntervalFromScaled (106411614142899357/250000000000000000:ℚ) (2871467276047,2876656614395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22956773384307,23044857701908), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23141461611862,23231112378388)⟩,⟨powerIntervalFromScaled (761310567163218643/1000000000000000000:ℚ) (6714011317357,6717882987110), powerIntervalFromScaled (200400017785524357/250000000000000000:ℚ) (7239334504519,7242719530144)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (81/128:ℚ) (3687903999439,3704817819181)⟩ ![
    ⟨⟨powerIntervalFromScaled (35437089023/25697472000:ℚ) (20084534688896,20149183451580), powerIntervalFromScaled (569040302683/411159552000:ℚ) (20242205720954,20308093800687)⟩,⟨powerIntervalFromScaled (462974868238377811/1000000000000000000:ℚ) (3246657011772,3251946467395), powerIntervalFromScaled (498349519600455381/1000000000000000000:ℚ) (3615337207283,3620663738814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19580897095444,19641625926394)⟩,⟨powerIntervalFromScaled (395736143439277811/1000000000000000000:ℚ) (2581537260748,2586600996725), powerIntervalFromScaled (431702732171155381/1000000000000000000:ℚ) (2931346736238,2936556586363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23141461611862,23231112378388), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23326947996091,23418178875850)⟩,⟨powerIntervalFromScaled (768667560534977811/1000000000000000000:ℚ) (6809002736148,6812790679390), powerIntervalFromScaled (809358027116755381/1000000000000000000:ℚ) (7341912320719,7345195759954)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3687903999439,3704817819181), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (569040302683/411159552000:ℚ) (20242205720954,20308093800687), powerIntervalFromScaled (95181196833/68526592000:ℚ) (20400541721953,20467680085812)⟩,⟨powerIntervalFromScaled (467468471342921219/1000000000000000000:ℚ) (3292793200659,3298090478938), powerIntervalFromScaled (503196762468463409/1000000000000000000:ℚ) (3666822076557,3672149322484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19580897095444,19641625926394), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075)⟩,⟨powerIntervalFromScaled (401337608791921219/1000000000000000000:ℚ) (2635090334308,2640180670889), powerIntervalFromScaled (437676380694763409/1000000000000000000:ℚ) (2990789727048,2996018187962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23326947996091,23418178875850), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23513233036339,23606057732074)⟩,⟨powerIntervalFromScaled (775942698856621219/1000000000000000000:ℚ) (6903350195342,6907053083043), powerIntervalFromScaled (817034527094663409/1000000000000000000:ℚ) (7443860098586,7447040522507)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (83/128:ℚ) (3889309527995,3906194159403)⟩ ![
    ⟨⟨powerIntervalFromScaled (95181196833/68526592000:ℚ) (20400541721953,20467680085812), powerIntervalFromScaled (573134059313/411159552000:ℚ) (20559543097916,20627942743963)⟩,⟨powerIntervalFromScaled (471866563033583093/1000000000000000000:ℚ) (3338147118319,3343451174612), powerIntervalFromScaled (126987146640824857/250000000000000000:ℚ) (3717515804504,3722842731673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19750434527996,19812476268075), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19920760270792,19984127830485)⟩,⟨powerIntervalFromScaled (406855843637883093/1000000000000000000:ℚ) (2688185588495,2693300742550), powerIntervalFromScaled (110891773803874857/250000000000000000:ℚ) (3049774753555,3055019991260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23513233036339,23606057732074), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23700317230431,23794749483223)⟩,⟨powerIntervalFromScaled (783135694472183093/1000000000000000000:ℚ) (6997034034929,7000650620674), powerIntervalFromScaled (206157315122324857/250000000000000000:ℚ) (7545157310813,7548233377598)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3889309527995,3906194159403), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (573134059313/411159552000:ℚ) (20559543097916,20627942743963), powerIntervalFromScaled (143795234407/102789888000:ℚ) (20719210253664,20788882210863)⟩,⟨powerIntervalFromScaled (476168849722408547/1000000000000000000:ℚ) (3382701977802,3388011824224), powerIntervalFromScaled (102520934984766369/200000000000000000:ℚ) (3767400647173,3772726284079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19920760270792,19984127830485), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520)⟩,⟨powerIntervalFromScaled (412290567010008547/1000000000000000000:ℚ) (2740802714005,2745940964095), powerIntervalFromScaled (89874914457906369/200000000000000000:ℚ) (3108280779631,3113541026494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23700317230431,23794749483223), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23888201074684,23984254663853)⟩,⟨powerIntervalFromScaled (790246262973908547/1000000000000000000:ℚ) (7090034896988,7093564016201), powerIntervalFromScaled (166428384044566369/200000000000000000:ℚ) (7645783730007,7648754184191)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858)⟩ ![
    ⟨⟨powerIntervalFromScaled (143795234407/102789888000:ℚ) (20719210253664,20788882210863), powerIntervalFromScaled (192409271981/137053184000:ℚ) (20879543592816,20950498920963)⟩,⟨powerIntervalFromScaled (240187520513231099/500000000000000000:ℚ) (3426441390909,3431756095267), powerIntervalFromScaled (129291178512199547/250000000000000000:ℚ) (3816459252976,3821782688714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20263778807309,20329836899232)⟩,⟨powerIntervalFromScaled (208820750545731099/500000000000000000:ℚ) (2792921860943,2798081546673), powerIntervalFromScaled (113774627968924547/250000000000000000:ℚ) (3166287214935,3171560769036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23888201074684,23984254663853), powerIntervalFromScaled (6043143193/4030976000:ℚ) (24076885063913,24174573806925)⟩,⟨powerIntervalFromScaled (398637061564231099/500000000000000000:ℚ) (7182333720419,7185774289587), powerIntervalFromScaled (209893050661249547/250000000000000000:ℚ) (7745719423563,7748583095281)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4096524194812,4113328878858), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (192409271981/137053184000:ℚ) (20879543592816,20950498920963), powerIntervalFromScaled (289637347129/205579776000:ℚ) (21040543517802,21112793307447)⟩,⟨powerIntervalFromScaled (24224242484816631/50000000000000000:ℚ) (3469349361609,3474668046332), powerIntervalFromScaled (130407098454986393/250000000000000000:ℚ) (3864674656349,3869995039558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20263778807309,20329836899232), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841)⟩,⟨powerIntervalFromScaled (21145418557281631/50000000000000000:ℚ) (2844523625764,2849703147106), powerIntervalFromScaled (115184654314836393/250000000000000000:ℚ) (3223773902712,3229059127174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (24076885063913,24174573806925), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24266369691444,24365707443814)⟩,⟨powerIntervalFromScaled (40210949840301631/50000000000000000:ℚ) (7273911735930,7277262751808), powerIntervalFromScaled (211729951864161393/250000000000000000:ℚ) (7844944748771,7847700552995)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448)⟩ ![
    ⟨⟨powerIntervalFromScaled (289637347129/205579776000:ℚ) (21040543517802,21112793307447), powerIntervalFromScaled (581321572573/411159552000:ℚ) (21202210429871,21275765802242)⟩,⟨powerIntervalFromScaled (61062248943383061/125000000000000000:ℚ) (3511410279860,3516732120905), powerIntervalFromScaled (65749425928363953/125000000000000000:ℚ) (3912030271771,3917346809559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20609956928098,20678757677746)⟩,⟨powerIntervalFromScaled (53511363180858061/125000000000000000:ℚ) (2895589039016,2900786855615), powerIntervalFromScaled (58286824372163953/125000000000000000:ℚ) (3280721108331,3286016430628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24266369691444,24365707443814), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24456655449125,24557656104321)⟩,⟨powerIntervalFromScaled (101385076113908061/125000000000000000:ℚ) (7364750461232,7368011000047), powerIntervalFromScaled (106773054704351453/125000000000000000:ℚ) (7943440348137,7946087283901)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4309572952741,4326245335448), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (581321572573/411159552000:ℚ) (21202210429871,21275765802242), powerIntervalFromScaled (24307018787/17131648000:ℚ) (21364544729095,21439416836025)⟩,⟨powerIntervalFromScaled (49241418539219933/100000000000000000:ℚ) (3552608915800,3557933141551), powerIntervalFromScaled (530265451294850171/1000000000000000000:ℚ) (3958509888135,3963821844986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20609956928098,20678757677746), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539)⟩,⟨powerIntervalFromScaled (43318883521489933/100000000000000000:ℚ) (2946099553862,2951314184318), powerIntervalFromScaled (471766154746250171/1000000000000000000:ℚ) (3337109508526,3342413419766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24456655449125,24557656104321), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24647742827333,24750420316683)⟩,⟨powerIntervalFromScaled (81785868731759933/100000000000000000:ℚ) (7454831696456,7458000913101), powerIntervalFromScaled (861365799360650171/1000000000000000000:ℚ) (8041187144904,8043724294524)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199)⟩ ![
    ⟨⟨powerIntervalFromScaled (24307018787/17131648000:ℚ) (21364544729095,21439416836025), powerIntervalFromScaled (585415329203/411159552000:ℚ) (21527546814378,21603746838230)⟩,⟨powerIntervalFromScaled (496233152978543969/1000000000000000000:ℚ) (3592930414281,3598256304428), powerIntervalFromScaled (133609556253578077/250000000000000000:ℚ) (4004097663441,4009404360117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20959298828880,21030894682021)⟩,⟨powerIntervalFromScaled (438201894550643969/1000000000000000000:ℚ) (2996037035300,3001267056429), powerIntervalFromScaled (119288252348353077/250000000000000000:ℚ) (3392920181273,3398231235467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24647742827333,24750420316683), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24839632314985,24944000607584)⟩,⟨powerIntervalFromScaled (824552962802343969/1000000000000000000:ℚ) (7544137519755,7547214646976), powerIntervalFromScaled (217115900487428077/250000000000000000:ℚ) (8138166338765,8140592867047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (585415329203/411159552000:ℚ) (21527546814378,21603746838230), powerIntervalFromScaled (293731103759/205579776000:ℚ) (21691217083465,21768756237058)⟩,⟨powerIntervalFromScaled (99990923784738869/200000000000000000:ℚ) (3632360289734,3637687174144), powerIntervalFromScaled (107702686254759123/200000000000000000:ℚ) (4048778119814,4054078932236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20959298828880,21030894682021), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208)⟩,⟨powerIntervalFromScaled (88625964074778869/200000000000000000:ℚ) (3045383750030,3050627796112), powerIntervalFromScaled (96490974957759123/200000000000000000:ℚ) (3448134596259,3453451409573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24839632314985,24944000607584), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25032324399547,25138397502161)⟩,⟨powerIntervalFromScaled (166232633796878869/200000000000000000:ℚ) (7632650283105,7635634630683), powerIntervalFromScaled (175095511556819123/200000000000000000:ℚ) (8234359401756,8236674555200)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102)⟩ ![
    ⟨⟨powerIntervalFromScaled (293731103759/205579776000:ℚ) (21691217083465,21768756237058), powerIntervalFromScaled (11559001683/8061952000:ℚ) (21855555932950,21934445459486)⟩,⟨powerIntervalFromScaled (251789155328189281/500000000000000000:ℚ) (3670884421356,3676211678933), powerIntervalFromScaled (33905673487138951/62500000000000000:ℚ) (4092536138803,4097830496924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21311808678384,21386252399349)⟩,⟨powerIntervalFromScaled (223986176181939281/500000000000000000:ℚ) (3094122356949,3099379118949), powerIntervalFromScaled (30479466861282701/62500000000000000:ℚ) (3502734605919,3508055855901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25032324399547,25138397502161), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25225819567043,25333611524020)⟩,⟨powerIntervalFromScaled (418844521132289281/500000000000000000:ℚ) (7720352608290,7723243562210), powerIntervalFromScaled (55150461390476451/62500000000000000:ℚ) (8329748074332,8331951180326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559001683/8061952000:ℚ) (21855555932950,21934445459486), powerIntervalFromScaled (147888991037/102789888000:ℚ) (22020563758278,22100814931271)⟩,⟨powerIntervalFromScaled (253551979178744659/500000000000000000:ℚ) (3708489048587,3713816106112), powerIntervalFromScaled (21854798690620661/40000000000000000:ℚ) (4135356956965,4140644343629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21311808678384,21386252399349), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937)⟩,⟨powerIntervalFromScaled (226364616450444659/500000000000000000:ℚ) (3142235898189,3147504122972), powerIntervalFromScaled (19712100645284661/40000000000000000:ℚ) (3556702436985,3562026861787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25225819567043,25333611524020), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25420118302067,25529643195242)⟩,⟨powerIntervalFromScaled (422065160883394659/500000000000000000:ℚ) (7807227383051,7810024404669), powerIntervalFromScaled (35570111746504661/40000000000000000:ℚ) (8424314361607,8426404827614)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760)⟩ ![
    ⟨⟨powerIntervalFromScaled (147888991037/102789888000:ℚ) (22020563758278,22100814931271), powerIntervalFromScaled (593602842463/411159552000:ℚ) (22186240953758,22267865076959)⟩,⟨powerIntervalFromScaled (12763282372583389/25000000000000000:ℚ) (3745160766866,3750487097834), powerIntervalFromScaled (4401205738275659/8000000000000000:ℚ) (4177226161710,4182506111497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21667490618726,21744835288721)⟩,⟨powerIntervalFromScaled (11435005175255889/25000000000000000:ℚ) (3189707790699,3194986280221), powerIntervalFromScaled (3982781907685259/8000000000000000:ℚ) (3610020682508,3615347080087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25420118302067,25529643195242), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25615221087789,25726493036392)⟩,⟨powerIntervalFromScaled (21262168732055889/25000000000000000:ℚ) (7893257757404,7895960382610), powerIntervalFromScaled (7168108105822059/8000000000000000:ℚ) (8518040529730,8520017842470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (593602842463/411159552000:ℚ) (22186240953758,22267865076959), powerIntervalFromScaled (99274953463/68526592000:ℚ) (22352587912570,22435596319893)⟩,⟨powerIntervalFromScaled (256930027905391761/500000000000000000:ℚ) (3780886523660,3786211647101), powerIntervalFromScaled (138458185074042881/250000000000000000:ℚ) (4218129687410,4223401785471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21667490618726,21744835288721), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715)⟩,⟨powerIntervalFromScaled (230992511153791761/500000000000000000:ℚ) (3236521818310,3241809428799), powerIntervalFromScaled (125701716044592881/250000000000000000:ℚ) (3662672294356,3667999521658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25615221087789,25726493036392), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25811128405966,25924161566534)⟩,⟨powerIntervalFromScaled (428379034606941761/500000000000000000:ℚ) (7978427140111,7981034978476), powerIntervalFromScaled (225672316240067881/250000000000000000:ℚ) (8610909102457,8612772827079)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (99274953463/68526592000:ℚ) (22352587912570,22435596319893), powerIntervalFromScaled (18741983669/12848736000:ℚ) (22687292687286,22773103784910)⟩,⟨powerIntervalFromScaled (31469943390272453/62500000000000000:ℚ) (3670253851008,3675581107203), powerIntervalFromScaled (574325223804512161/1000000000000000000:ℚ) (4448061090039,4453278526992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811)⟩,⟨powerIntervalFromScaled (28307034000391203/62500000000000000:ℚ) (3144094682788,3149363328917), powerIntervalFromScaled (525891495894612161/1000000000000000000:ℚ) (3910901350224,3916217989375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25811128405966,25924161566534), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575)⟩,⟨powerIntervalFromScaled (53085821473997453/62500000000000000:ℚ) (7878164303615,7880883588495), powerIntervalFromScaled (929210521571012161/1000000000000000000:ℚ) (8982974445727,8984368731363)⟩⟩])

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (18741983669/12848736000:ℚ) (22687292687286,22773103784910), powerIntervalFromScaled (301918617019/205579776000:ℚ) (23024681205506,23113340689299)⟩,⟨powerIntervalFromScaled (101869656642879519/200000000000000000:ℚ) (3732489949741,3737816590759), powerIntervalFromScaled (581329617412758421/1000000000000000000:ℚ) (4527530313941,4532724813892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163)⟩,⟨powerIntervalFromScaled (92263206816299519/200000000000000000:ℚ) (3229677602762,3234963941272), powerIntervalFromScaled (535538713599158421/1000000000000000000:ℚ) (4016147971485,4021453151886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26602812589402,26723032906134)⟩,⟨powerIntervalFromScaled (172230974091179519/200000000000000000:ℚ) (8038310782090,8040851186979), powerIntervalFromScaled (942298839096258421/1000000000000000000:ℚ) (9168410028738,9169561972797)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (301918617019/205579776000:ℚ) (23024681205506,23113340689299), powerIntervalFromScaled (50660915889/34263296000:ℚ) (23364756572663,23456310377266)⟩,⟨powerIntervalFromScaled (514777878026492673/1000000000000000000:ℚ) (3790755804730,3796080508283), powerIntervalFromScaled (146983703266703379/250000000000000000:ℚ) (4602875816408,4608046705410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744)⟩,⟨powerIntervalFromScaled (469369788860592673/1000000000000000000:ℚ) (3312375912090,3317676227134), powerIntervalFromScaled (136209377778653379/250000000000000000:ℚ) (4118423997584,4123714218079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26602812589402,26723032906134), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27003494299156,27127394096515)⟩,⟨powerIntervalFromScaled (872591016416092673/1000000000000000000:ℚ) (8194728691153,8197089927891), powerIntervalFromScaled (238760796247928379/250000000000000000:ℚ) (9350116533544,9351025750772)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (50660915889/34263296000:ℚ) (23364756572663,23456310377266), powerIntervalFromScaled (306012373649/205579776000:ℚ) (23707521876765,23802016174478)⟩,⟨powerIntervalFromScaled (103961178207749831/200000000000000000:ℚ) (3844965435369,3850287172171), powerIntervalFromScaled (594138642673472461/1000000000000000000:ℚ) (4673999150274,4679146113882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933)⟩,⟨powerIntervalFromScaled (95414383068629831/200000000000000000:ℚ) (3392077841149,3397388797467), powerIntervalFromScaled (553785821418972461/1000000000000000000:ℚ) (4217607676039,4222879877931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27003494299156,27127394096515), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27407407471286,27535044409848)⟩,⟨powerIntervalFromScaled (176735932737609831/200000000000000000:ℚ) (8347298581610,8349480899552), powerIntervalFromScaled (967441466210472461/1000000000000000000:ℚ) (9527964601054,9528631303069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (306012373649/205579776000:ℚ) (23707521876765,23802016174478), powerIntervalFromScaled (77014812991/51394944000:ℚ) (24052980188610,24150461388287)⟩,⟨powerIntervalFromScaled (104886074141935993/200000000000000000:ℚ) (3895038200843,3900356214381), powerIntervalFromScaled (599938977816945943/1000000000000000000:ℚ) (4740807011194,4745930074659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866)⟩,⟨powerIntervalFromScaled (96884111174355993/200000000000000000:ℚ) (3468676813520,3473995441803), powerIntervalFromScaled (562381616374845943/1000000000000000000:ℚ) (4313582229513,4318833782186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27407407471286,27535044409848), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27814555866622,27945987899383)⟩,⟨powerIntervalFromScaled (178883786032355993/200000000000000000:ℚ) (8495904810364,8497908982063), powerIntervalFromScaled (979491628926545943/1000000000000000000:ℚ) (9701828629403,9702253610799)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (77014812991/51394944000:ℚ) (24052980188610,24150461388287), powerIntervalFromScaled (103368710093/68526592000:ℚ) (24401134561992,24501649307957)⟩,⟨powerIntervalFromScaled (528649400272680573/1000000000000000000:ℚ) (3940898736573,3946212522564), powerIntervalFromScaled (121066745656481847/200000000000000000:ℚ) (4803211170479,4808310678630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790)⟩,⟨powerIntervalFromScaled (491413886818480573/1000000000000000000:ℚ) (3542071293639,3547394975566), powerIntervalFromScaled (114124581053141847/200000000000000000:ℚ) (4406235713683,4411464399903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27814555866622,27945987899383), powerIntervalFromScaled (55270596361/34263296000:ℚ) (28224943224770,28360228595766)⟩,⟨powerIntervalFromScaled (904806968073880573/1000000000000000000:ℚ) (8640435463562,8642262770282), powerIntervalFromScaled (198238331412661847/200000000000000000:ℚ) (9871586698290,9871771322557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (103368710093/68526592000:ℚ) (24401134561992,24501649307957), powerIntervalFromScaled (9180970841/6046464000:ℚ) (24751988033911,24855583204874)⟩,⟨powerIntervalFromScaled (532461096481888219/1000000000000000000:ℚ) (3982476902245,3987786187797), powerIntervalFromScaled (610320840659834173/1000000000000000000:ℚ) (4861128418151,4866205014968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404)⟩,⟨powerIntervalFromScaled (498050117343288219/1000000000000000000:ℚ) (3612164651733,3617491104692), powerIntervalFromScaled (578507733412834173/1000000000000000000:ℚ) (4495460890116,4500664891046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (28224943224770,28360228595766), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28638573264374,28777770507323)⟩,⟨powerIntervalFromScaled (914841962759688219/1000000000000000000:ℚ) (8780782286187,8782434503256), powerIntervalFromScaled (1002539570904734173/1000000000000000000:ℚ) (10037066684672,10037120499411)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (9180970841/6046464000:ℚ) (24751988033911,24855583204874), powerIntervalFromScaled (13176948551/8565824000:ℚ) (25461804338596,25571701927924)⟩,⟨powerIntervalFromScaled (503499557319333433/1000000000000000000:ℚ) (3670045818112,3675373073817), powerIntervalFromScaled (650841856541980667/1000000000000000000:ℚ) (5339732155189,5344582270214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771)⟩,⟨powerIntervalFromScaled (471963437112533433/1000000000000000000:ℚ) (3339148302379,3344452498191), powerIntervalFromScaled (624978104026680667/1000000000000000000:ℚ) (5032610072302,5037613025224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28638573264374,28777770507323), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29475576159252,29622773899283)⟩,⟨powerIntervalFromScaled (892158080365633433/1000000000000000000:ℚ) (8464551257492,8466593330148), powerIntervalFromScaled (1055949053677880667/1000000000000000000:ℚ) (10826507030551,10827753021132)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (13176948551/8565824000:ℚ) (25461804338596,25571701927924), powerIntervalFromScaled (160170260927/102789888000:ℚ) (26182453070350,26298843379125)⟩,⟨powerIntervalFromScaled (63462638615152359/125000000000000000:ℚ) (3714870231172,3720197199835), powerIntervalFromScaled (20603479906722859/31250000000000000:ℚ) (5441544057170,5446337792743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199)⟩,⟨powerIntervalFromScaled (60258255453164859/125000000000000000:ℚ) (3444075704816,3449392138593), powerIntervalFromScaled (19987588585079109/31250000000000000:ℚ) (5205568414793,5210488527925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29475576159252,29622773899283), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30325593890817,30481029705653)⟩,⟨powerIntervalFromScaled (113634786373352359/125000000000000000:ℚ) (8700085863808,8701839153178), powerIntervalFromScaled (33672812177122859/31250000000000000:ℚ) (11150779353809,11152539616248)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (160170260927/102789888000:ℚ) (26182453070350,26298843379125), powerIntervalFromScaled (81108569621/51394944000:ℚ) (26913957940704,27037033107500)⟩,⟨powerIntervalFromScaled (102047270852930717/200000000000000000:ℚ) (3742000495177,3747326909290), powerIntervalFromScaled (10408126973960857/15625000000000000:ℚ) (5523830827744,5528576980505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952)⟩,⟨powerIntervalFromScaled (98140945004190717/200000000000000000:ℚ) (3534606629641,3539929898890), powerIntervalFromScaled (10199585518417107/15625000000000000:ℚ) (5362898696111,5367736227239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30325593890817,30481029705653), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31188655479211,31352569216588)⟩,⟨powerIntervalFromScaled (184910087262270717/200000000000000000:ℚ) (8917239419281,8918718290252), powerIntervalFromScaled (17151152144410857/15625000000000000:ℚ) (11456158015358,11458415108948)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81108569621/51394944000:ℚ) (26913957940704,27037033107500), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (218007897035087231/500000000000000000:ℚ) (2974227690412,2979451139313), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (211395345331787231/500000000000000000:ℚ) (2843367408678,2848546500506), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31188655479211,31352569216588), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (431742773960437231/500000000000000000:ℚ) (8070111421302,8072615753840), powerIntervalFromScaled (1206185812408164937/1000000000000000000:ℚ) (13144987770789,13150197869428)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T18Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T18Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T18Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T18Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T18Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T18Pack4Fast.wy smallRowParametersB7T18Pack4Fast.wz smallRowParametersB7T18Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T19Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(409375663/642436800:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(8174981273129/8000000000000:ℚ),(2473021273129/8000000000000:ℚ),(16467/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (31885837/160609200:ℚ) (294621026338,299423211452)⟩,⟨powerIntervalFromScaled (14731051316787231/500000000000000000:ℚ) (58057097830,58491282085), powerIntervalFromScaled (709089018828858421/1000000000000000000:ℚ) (6052004839451,6056404449009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (1263498283/12848736000:ℚ) (63696719433,65191342250)⟩,⟨powerIntervalFromScaled (3184835971537231/500000000000000000:ℚ) (6197113435,6263705290), powerIntervalFromScaled (623782084055258421/1000000000000000000:ℚ) (5018547174121,5023556488551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (44982853/535364000:ℚ) (45205083422,46338641416)⟩,⟨powerIntervalFromScaled (2260254170987231/500000000000000000:ℚ) (3755159734,3798263654), powerIntervalFromScaled (623782084055258421/1000000000000000000:ℚ) (5018547174121,5023556488551)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (294621026338,299423211452), powerIntervalFromScaled (12240313/200761500:ℚ) (22466962452,23104322534)⟩,⟨powerIntervalFromScaled (32583116920872453/62500000000000000:ℚ) (3861444140403,3866764755463), powerIntervalFromScaled (36351139426945299/40000000000000000:ℚ) (8695894763058,8697653272320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1263498283/12848736000:ℚ) (63696719433,65191342250), powerIntervalFromScaled (943419449/6424368000:ℚ) (152681432033,155638659101)⟩,⟨powerIntervalFromScaled (31754777317328703/62500000000000000:ℚ) (3718882778520,3724209683181), powerIntervalFromScaled (35414211950137299/40000000000000000:ℚ) (8370430928650,8372585765561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (45205083422,46338641416), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (31295864450978703/62500000000000000:ℚ) (3640633414007,3645960428194), powerIntervalFromScaled (35338801146801299/40000000000000000:ℚ) (8344405966133,8346591713965)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB7T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (22466962452,23104322534), powerIntervalFromScaled (306312941/1606092000:ℚ) (269936081505,274446053431)⟩,⟨powerIntervalFromScaled (424830321937770029/500000000000000000:ℚ) (7882060117446,7884775106250), powerIntervalFromScaled (496263555494564671/500000000000000000:ℚ) (9891022055797,9891178891422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (943419449/6424368000:ℚ) (152681432033,155638659101), powerIntervalFromScaled (6924014977/25697472000:ℚ) (573349399042,580917802272)⟩,⟨powerIntervalFromScaled (409506734495720029/500000000000000000:ℚ) (7470213250515,7473366715905), powerIntervalFromScaled (489752832015514671/500000000000000000:ℚ) (9702031710491,9702456406898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (5106487/16730125:ℚ) (752451024177,761433547531)⟩,⟨powerIntervalFromScaled (400480947232770029/500000000000000000:ℚ) (7230916645111,7234309914347), powerIntervalFromScaled (486131258048914671/500000000000000000:ℚ) (9597405370983,9597976075749)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (269936081505,274446053431), powerIntervalFromScaled (821016319/3212184000:ℚ) (511048358217,518067661265)⟩,⟨powerIntervalFromScaled (29426779556585009/31250000000000000:ℚ) (9159287829514,9160451822833), powerIntervalFromScaled (1011373499688779289/1000000000000000000:ℚ) (10166338914735,10166581961349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6924014977/25697472000:ℚ) (573349399042,580917802272), powerIntervalFromScaled (3399673427/10278988800:ℚ) (896357467767,906330036230)⟩,⟨powerIntervalFromScaled (3526682454352423/3906250000000000:ℚ) (8612880201651,8614741499666), powerIntervalFromScaled (981032167935079289/1000000000000000000:ℚ) (9724127476607,9724521128773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (752451024177,761433547531), powerIntervalFromScaled (396278647/1070728000:ℚ) (1145357055698,1156798403077)⟩,⟨powerIntervalFromScaled (27430745988422509/31250000000000000:ℚ) (8266067204260,8268345288723), powerIntervalFromScaled (963122005421579289/1000000000000000000:ℚ) (9465883826633,9466635732177)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (511048358217,518067661265), powerIntervalFromScaled (74016923/256974720:ℚ) (663102344095,671407451550)⟩,⟨powerIntervalFromScaled (970181336909478597/1000000000000000000:ℚ) (9567409259228,9568021521008), powerIntervalFromScaled (1005592831406564339/1000000000000000000:ℚ) (10081688050639,10081806911721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3399673427/10278988800:ℚ) (896357467767,906330036230), powerIntervalFromScaled (37147071451/102789888000:ℚ) (1087385983168,1098509933811)⟩,⟨powerIntervalFromScaled (927471088683378597/1000000000000000000:ℚ) (8958420243649,8959846206312), powerIntervalFromScaled (967061920451564339/1000000000000000000:ℚ) (9522504510504,9523178729787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1145357055698,1156798403077), powerIntervalFromScaled (862020773/2141456000:ℚ) (1375570000843,1388144287349)⟩,⟨powerIntervalFromScaled (898507653329578597/1000000000000000000:ℚ) (8552700152876,8554635243528), powerIntervalFromScaled (942161961658464339/1000000000000000000:ℚ) (9166464569076,9167619083939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (663102344095,671407451550), powerIntervalFromScaled (257351689/803046000:ℚ) (836786735513,846363491092)⟩,⟨powerIntervalFromScaled (971155036346424383/1000000000000000000:ℚ) (9581439537481,9582032378417), powerIntervalFromScaled (503231879519185033/500000000000000000:ℚ) (10094427481615,10094564966124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37147071451/102789888000:ℚ) (1087385983168,1098509933811), powerIntervalFromScaled (1679058693/4282912000:ℚ) (1298530825169,1310747374053)⟩,⟨powerIntervalFromScaled (924716648050324383/1000000000000000000:ℚ) (8919581376890,8921057246319), powerIntervalFromScaled (482017697565535033/500000000000000000:ℚ) (9479000701677,9479734653698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1375570000843,1388144287349), powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221)⟩,⟨powerIntervalFromScaled (891554006933524383/1000000000000000000:ℚ) (8456180136463,8458232299976), powerIntervalFromScaled (467608496681785033/500000000000000000:ℚ) (9067925863355,9069209807740)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (836786735513,846363491092), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1250693786137,1262677673341)⟩,⟨powerIntervalFromScaled (236434906807448149/250000000000000000:ℚ) (9217357226656,9218444294035), powerIntervalFromScaled (1014679946046392897/1000000000000000000:ℚ) (10214857759880,10215172446928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679058693/4282912000:ℚ) (1298530825169,1310747374053), powerIntervalFromScaled (23299041497/51394944000:ℚ) (1782339753582,1796496259111)⟩,⟨powerIntervalFromScaled (223089442163198149/250000000000000000:ℚ) (8467319069839,8469357803441), powerIntervalFromScaled (968505537080792897/1000000000000000000:ℚ) (9543277434069,9543923029778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221), powerIntervalFromScaled (107041121/214145600:ℚ) (2205334416373,2220680301460)⟩,⟨powerIntervalFromScaled (212484841104473149/250000000000000000:ℚ) (7885837540011,7888548360635), powerIntervalFromScaled (935482779778392897/1000000000000000000:ℚ) (9071690788234,9072969815759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1250693786137,1262677673341), powerIntervalFromScaled (144618763/321218400:ℚ) (1755758650755,1769826015116)⟩,⟨powerIntervalFromScaled (920880885047058733/1000000000000000000:ℚ) (8865584145140,8867128993035), powerIntervalFromScaled (990501990504415971/1000000000000000000:ℚ) (9861554447469,9861753394202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23299041497/51394944000:ℚ) (1782339753582,1796496259111), powerIntervalFromScaled (13224689339/25697472000:ℚ) (2349953498960,2365616374909)⟩,⟨powerIntervalFromScaled (861301849067758733/1000000000000000000:ℚ) (8040315043105,8042853179867), powerIntervalFromScaled (937337393759915971/1000000000000000000:ℚ) (9097975533338,9099220171035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2205334416373,2220680301460), powerIntervalFromScaled (151167271/267682000:ℚ) (2877452463128,2893941658624)⟩,⟨powerIntervalFromScaled (808469320696258733/1000000000000000000:ℚ) (7330138526323,7333433731361), powerIntervalFromScaled (895037927480815971/1000000000000000000:ℚ) (8504495463647,8506489221536)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1755758650755,1769826015116), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (476057067462362769/500000000000000000:ℚ) (9308255190442,9309220782843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13224689339/25697472000:ℚ) (2349953498960,2365616374909), powerIntervalFromScaled (409375663/642436800:ℚ) (3744171307832,3761081936461)⟩,⟨powerIntervalFromScaled (739208537276170289/1000000000000000000:ℚ) (6431183851444,6435293193035), powerIntervalFromScaled (446347325052112769/500000000000000000:ℚ) (8471989117552,8474022214301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2877452463128,2893941658624), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (419972376843712769/500000000000000000:ℚ) (7750740923016,7753599179822)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T19Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (674132563/803046000:ℚ) (6828583803728,6840543277062)⟩,⟨powerIntervalFromScaled (2218178361469/5000000000000:ℚ) (3050463568276,3055708992079), powerIntervalFromScaled (219606621028726851/250000000000000000:ℚ) (8274908853156,8277176569643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/642436800:ℚ) (3744171307832,3761081936461), powerIntervalFromScaled (11337850441/12848736000:ℚ) (7613095772535,7622625617202)⟩,⟨powerIntervalFromScaled (1827137191399/5000000000000:ℚ) (2297878335397,2302773504265), powerIntervalFromScaled (202238868663226851/250000000000000000:ℚ) (7336578471255,7339867244104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060)⟩,⟨powerIntervalFromScaled (112439003997/500000000000:ℚ) (1130589749034,1134161656329), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6828583803728,6840543277062), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (347708185204279971/500000000000000000:ℚ) (5882293794167,5886812315155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11337850441/12848736000:ℚ) (7613095772535,7622625617202), powerIntervalFromScaled (2414697937/2141456000:ℚ) (12976973944317,12992567123539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (308482586763929971/500000000000000000:ℚ) (4938630920269,4943675298625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237944012141679971/500000000000000000:ℚ) (3379788043843,3385097537662)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22940779114013299/40000000000000000:ℚ) (4438947907551,4444167844231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/2141456000:ℚ) (12976973944317,12992567123539), powerIntervalFromScaled (17638524803/12848736000:ℚ) (19888224961022,19951338740738)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24743601544089299/40000000000000000:ℚ) (4957642845256,4962679050412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37990573943457299/40000000000000000:ℚ) (9274715424524,9275725989081)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23696670063716,23791070911745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649102639657358421/1000000000000000000:ℚ) (5318900218304,5323761524976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17638524803/12848736000:ℚ) (19888224961022,19951338740738), powerIntervalFromScaled (12809128929/8565824000:ℚ) (23944649098373,24041191147866)⟩,⟨powerIntervalFromScaled (17123250030433433/1000000000000000000:ℚ) (26276687812,26503585925), powerIntervalFromScaled (674114663269458421/1000000000000000000:ℚ) (5620943835513,5625631553400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580), powerIntervalFromScaled (429021187/267682000:ℚ) (27832054776474,27963650543563)⟩,⟨powerIntervalFromScaled (345616905757433433/1000000000000000000:ℚ) (2118194983657,2122957489118), powerIntervalFromScaled (1066360602839158421/1000000000000000000:ℚ) (10982573880505,10984065647439)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23696670063716,23791070911745), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25995570755361,26110268377409)⟩,⟨powerIntervalFromScaled (52331610720250717/200000000000000000:ℚ) (1410616014209,1414619563628), powerIntervalFromScaled (20014183026360359/31250000000000000:ℚ) (5215689597132,5220604602491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12809128929/8565824000:ℚ) (23944649098373,24041191147866), powerIntervalFromScaled (16001022151/10278988800:ℚ) (26125716741568,26241592503250)⟩,⟨powerIntervalFromScaled (57291191413390717/200000000000000000:ℚ) (1610104657057,1614365358544), powerIntervalFromScaled (5106142729903371/7812500000000000:ℚ) (5372656292897,5377488480415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27832054776474,27963650543563), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30334759929477,30490285188200)⟩,⟨powerIntervalFromScaled (135039304975410717/200000000000000000:ℚ) (5634126622317,5638806219867), powerIntervalFromScaled (16850867780041117/15625000000000000:ℚ) (11164753686754,11166536421979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25995570755361,26110268377409), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (172088537767937231/500000000000000000:ℚ) (2105316510476,2110068681159), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16001022151/10278988800:ℚ) (26125716741568,26241592503250), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (178595837078287231/500000000000000000:ℚ) (2222619255886,2227461431772), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30334759929477,30490285188200), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (389047996473737231/500000000000000000:ℚ) (6931353584711,6935030867039), powerIntervalFromScaled (1206185812408164937/1000000000000000000:ℚ) (13144987770789,13150197869428)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB7T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T19Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T19Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (322836769/535364000:ℚ) (3319920966577,3336755667662)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343090962675358421/1000000000000000000:ℚ) (2095618249551,2100362562257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (380041987/755808000:ℚ) (2234065018833,2249477261084)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (428014890571058421/1000000000000000000:ℚ) (2894837967536,2900035524550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (221487453/428291200:ℚ) (2375033565406,2390747178680)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (428014890571058421/1000000000000000000:ℚ) (2894837967536,2900035524550)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3319920966577,3336755667662), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4252164467550,4268877354752)⟩,⟨powerIntervalFromScaled (6047035469509953/62500000000000000:ℚ) (329781175803,331413402022), powerIntervalFromScaled (390928042874055381/1000000000000000000:ℚ) (2535846796457,2540886566990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380041987/755808000:ℚ) (2234065018833,2249477261084), powerIntervalFromScaled (4989435291/8565824000:ℚ) (3078330888061,3095013000488)⟩,⟨powerIntervalFromScaled (13383687683659953/62500000000000000:ℚ) (1052593418107,1056028137715), powerIntervalFromScaled (499513637648455381/1000000000000000000:ℚ) (3627680894542,3633007693480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2375033565406,2390747178680), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3331079680866,3347919433427)⟩,⟨powerIntervalFromScaled (11803022477791203/62500000000000000:ℚ) (876041817484,879133965553), powerIntervalFromScaled (485416782991155381/1000000000000000000:ℚ) (3479102504065,3484421986075)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4252164467550,4268877354752), powerIntervalFromScaled (1524218139/2141456000:ℚ) (4765371630130,4781601678615)⟩,⟨powerIntervalFromScaled (242853060871018643/1000000000000000000:ℚ) (1265003642071,1268793941155), powerIntervalFromScaled (23798079633614623/62500000000000000:ℚ) (2440161272649,2445146966570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4989435291/8565824000:ℚ) (3078330888061,3095013000488), powerIntervalFromScaled (31983490061/51394944000:ℚ) (3555755517548,3572661237885)⟩,⟨powerIntervalFromScaled (363747104944018643/1000000000000000000:ℚ) (2282459197773,2287343804013), powerIntervalFromScaled (31134539505420873/62500000000000000:ℚ) (3613250829590,3618577309904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3331079680866,3347919433427), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3875190678095,3892078944307)⟩,⟨powerIntervalFromScaled (331805334301818643/1000000000000000000:ℚ) (1995686351060,2000345853029), powerIntervalFromScaled (29554859550389623/62500000000000000:ℚ) (3348602328589,3353907820452)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524218139/2141456000:ℚ) (4765371630130,4781601678615), powerIntervalFromScaled (120138137/160609200:ℚ) (5310370635762,5325810736666)⟩,⟨powerIntervalFromScaled (67887085253030219/250000000000000000:ℚ) (1489180102398,1493289507096), powerIntervalFromScaled (16091960060617299/40000000000000000:ℚ) (2644316591329,2649411350710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31983490061/51394944000:ℚ) (3555755517548,3572661237885), powerIntervalFromScaled (4253796047/6424368000:ℚ) (4070641274479,4087458622452)⟩,⟨powerIntervalFromScaled (98845888108380219/250000000000000000:ℚ) (2578177918457,2583239932531), powerIntervalFromScaled (20930424510945299/40000000000000000:ℚ) (3882353037492,3887672082829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3875190678095,3892078944307), powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300)⟩,⟨powerIntervalFromScaled (89015855637180219/250000000000000000:ℚ) (2212370931622,2217205608515), powerIntervalFromScaled (19652683868757299/40000000000000000:ℚ) (3541052184662,3546375811591)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5310370635762,5325810736666), powerIntervalFromScaled (3281307341/4282912000:ℚ) (5594881783818,5609805927675)⟩,⟨powerIntervalFromScaled (158062328225570029/500000000000000000:ℚ) (1859423676915,1863955777649), powerIntervalFromScaled (380459890020537229/1000000000000000000:ℚ) (2437265444068,2442249417772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/6424368000:ℚ) (4070641274479,4087458622452), powerIntervalFromScaled (70107615067/102789888000:ℚ) (4342264412550,4358912160332)⟩,⟨powerIntervalFromScaled (220607016592720029/500000000000000000:ℚ) (3026169445690,3031408169461), powerIntervalFromScaled (504432826148837229/1000000000000000000:ℚ) (3679987596163,3685314856234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4775545741582,4791763562454)⟩,⟨powerIntervalFromScaled (198964446486620029/500000000000000000:ℚ) (2602459819801,2607534137942), powerIntervalFromScaled (465085567036837229/1000000000000000000:ℚ) (3268302150894,3273595393916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (3281307341/4282912000:ℚ) (5594881783818,5609805927675), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5887447108464,5901771613728)⟩,⟨powerIntervalFromScaled (319675507032351899/1000000000000000000:ℚ) (1890013165262,1894575088898), powerIntervalFromScaled (5971843569190243/15625000000000000:ℚ) (2453548067525,2458541649063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70107615067/102789888000:ℚ) (4342264412550,4358912160332), powerIntervalFromScaled (12025748897/17131648000:ℚ) (4623409017812,4639799201876)⟩,⟨powerIntervalFromScaled (445872748217551899/1000000000000000000:ℚ) (3072960510228,3078211888630), powerIntervalFromScaled (7929058211796493/15625000000000000:ℚ) (3712290379007,3717617385508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4775545741582,4791763562454), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5098376091720,5114155448001)⟩,⟨powerIntervalFromScaled (398437123605051899/1000000000000000000:ℚ) (2607316803907,2612393543701), powerIntervalFromScaled (7252056135183993/15625000000000000:ℚ) (3258513559546,3263805115571)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5887447108464,5901771613728), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6188100580107,6201739540965)⟩,⟨powerIntervalFromScaled (319968185601436277/1000000000000000000:ℚ) (1892541517109,1897105873488), powerIntervalFromScaled (380689617098225311/1000000000000000000:ℚ) (2439415580812,2444400832243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12025748897/17131648000:ℚ) (4623409017812,4639799201876), powerIntervalFromScaled (74201371697/102789888000:ℚ) (4914124545667,4930166016857)⟩,⟨powerIntervalFromScaled (447125538012236277/1000000000000000000:ℚ) (3085581828492,3090836443066), powerIntervalFromScaled (507093426163425311/1000000000000000000:ℚ) (3708376532064,3713703591014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5098376091720,5114155448001), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5432666654959,5447893314477)⟩,⟨powerIntervalFromScaled (395352808250236277/1000000000000000000:ℚ) (2577885065918,2582946929585), powerIntervalFromScaled (459596718772625311/1000000000000000000:ℚ) (3212108793854,3217391771038)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6188100580107,6201739540965), powerIntervalFromScaled (878544601/1070728000:ℚ) (6496875531298,6509740852231)⟩,⟨powerIntervalFromScaled (79257064258906503/250000000000000000:ℚ) (1867192975419,1871732719334), powerIntervalFromScaled (187981874611814671/500000000000000000:ℚ) (2395304362435,2400262847773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74201371697/102789888000:ℚ) (4914124545667,4930166016857), powerIntervalFromScaled (19062062503/25697472000:ℚ) (5214459313892,5230057797868)⟩,⟨powerIntervalFromScaled (111249140617981503/250000000000000000:ℚ) (3064143019646,3069392092697), powerIntervalFromScaled (251680676333814671/500000000000000000:ℚ) (3668574294916,3673901546666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5432666654959,5447893314477), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5778477691014,5793033498419)⟩,⟨powerIntervalFromScaled (97174748104206503/250000000000000000:ℚ) (2514752061596,2519780366681), powerIntervalFromScaled (225753570869214671/500000000000000000:ℚ) (3129852693757,3135118070873)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6496875531298,6509740852231), powerIntervalFromScaled (431016251/513949440:ℚ) (6813804682720,6825806111795)⟩,⟨powerIntervalFromScaled (9715096898678759/31250000000000000:ℚ) (1814558193082,1819045230627), powerIntervalFromScaled (92012884087492929/250000000000000000:ℚ) (2322023075089,2326934483307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19062062503/25697472000:ℚ) (5214459313892,5230057797868), powerIntervalFromScaled (26098376109/34263296000:ℚ) (5524460559140,5539518714115)⟩,⟨powerIntervalFromScaled (13734745016428759/31250000000000000:ℚ) (3009129599613,3014363455683), powerIntervalFromScaled (124073289522642929/250000000000000000:ℚ) (3593565106113,3598891017204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5778477691014,5793033498419), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6135868056816,6149631009100)⟩,⟨powerIntervalFromScaled (5914072047300317/15625000000000000:ℚ) (2418951847064,2423924826273), powerIntervalFromScaled (109972830094592929/250000000000000000:ℚ) (3012925763406,3018160715974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6813804682720,6825806111795), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7138920167582,7149965328530)⟩,⟨powerIntervalFromScaled (150781082498270643/500000000000000000:ℚ) (1735634808669,1740038650114), powerIntervalFromScaled (356986639567279289/1000000000000000000:ℚ) (2220755740616,2225596558014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26098376109/34263296000:ℚ) (5524460559140,5539518714115), powerIntervalFromScaled (40171003321/51394944000:ℚ) (5844174489218,5858591961167)⟩,⟨powerIntervalFromScaled (215349750866420643/500000000000000000:ℚ) (2921400702746,2926607269454), powerIntervalFromScaled (485921051925279289/1000000000000000000:ℚ) (3484383527582,3489703424777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6135868056816,6149631009100), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6504895277005,6517739595586)⟩,⟨powerIntervalFromScaled (182392369145470643/500000000000000000:ℚ) (2291976900629,2296868044568), powerIntervalFromScaled (424780302157679289/1000000000000000000:ℚ) (2862935372279,2868121641760)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7138920167582,7149965328530), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7813835869164,7822683021417)⟩,⟨powerIntervalFromScaled (255053779922778597/1000000000000000000:ℚ) (1358908392724,1362838833412), powerIntervalFromScaled (179440988344835033/500000000000000000:ℚ) (2238000823452,2242854126145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40171003321/51394944000:ℚ) (5844174489218,5858591961167), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6512920378167,6525743635090)⟩,⟨powerIntervalFromScaled (384747718555478597/1000000000000000000:ℚ) (2477495898459,2482503326836), powerIntervalFromScaled (244178272263035033/500000000000000000:ℚ) (3509925085984,3515246828048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6504895277005,6517739595586), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347)⟩,⟨powerIntervalFromScaled (308452176229778597/1000000000000000000:ℚ) (1793868192314,1798333909679), powerIntervalFromScaled (211142232873685033/500000000000000000:ℚ) (2838395412882,2843572649944)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7813835869164,7822683021417), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (173153206541912769/500000000000000000:ℚ) (2124371006440,2129138427794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6512920378167,6525743635090), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (238198981091762769/500000000000000000:ℚ) (3385079908190,3390390039662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7278084103741,7288699058347), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199940794813062769/500000000000000000:ℚ) (2621136651629,2626220210313)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1573797636551/5000000000000:ℚ) (1847705485840,1852225969593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13290046645990,13307477845325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (56217420915476851/250000000000000000:ℚ) (1130528612152,1134100415042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15167171260344,15196313775481)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3919413775481/10000000000000:ℚ) (2545454902972,2550499811379)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15374957107431,15405464816953)⟩,⟨powerIntervalFromScaled (221969650023378597/1000000000000000000:ℚ) (1109293343930,1112828590622), powerIntervalFromScaled (178970237571585033/500000000000000000:ℚ) (2229429133860,2234276254867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13290046645990,13307477845325), powerIntervalFromScaled (1189015421/1007744000:ℚ) (14318148672148,14341852123633)⟩,⟨powerIntervalFromScaled (110946746663478597/1000000000000000000:ℚ) (402786776213,404663220124), powerIntervalFromScaled (125789602905585033/500000000000000000:ℚ) (1331950198397,1335841399170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15167171260344,15196313775481), powerIntervalFromScaled (10750315417/8565824000:ℚ) (16370991012562,16408220766910)⟩,⟨powerIntervalFromScaled (298659208098878597/1000000000000000000:ℚ) (1711281634452,1715658765438), powerIntervalFromScaled (229108035069435033/500000000000000000:ℚ) (3198022551769,3203302733500)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15374957107431,15405464816953), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16384140712644,16421461131115)⟩,⟨powerIntervalFromScaled (8611856958760009/31250000000000000:ℚ) (1521584221642,1525735518762), powerIntervalFromScaled (425133220950779289/1000000000000000000:ℚ) (2866410770763,2871598294758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1189015421/1007744000:ℚ) (14318148672148,14341852123633), powerIntervalFromScaled (31343332393/25697472000:ℚ) (15387669293718,15418260949470)⟩,⟨powerIntervalFromScaled (2654665299250317/15625000000000000:ℚ) (750651709902,753469674513), powerIntervalFromScaled (324813202786279289/1000000000000000000:ℚ) (1934550482928,1939154548708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/8565824000:ℚ) (16370991012562,16408220766910), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17624525621307,17670613104091)⟩,⟨powerIntervalFromScaled (732778932018399/1953125000000000:ℚ) (2388039594627,2392993559566), powerIntervalFromScaled (550048418248379289/1000000000000000000:ℚ) (4176091519940,4181371679296)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16384140712644,16421461131115), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16901724832782,16942652380314)⟩,⟨powerIntervalFromScaled (87759103380781503/250000000000000000:ℚ) (2166890867517,2171691431388), powerIntervalFromScaled (216829522632864671/500000000000000000:ℚ) (2950772278458,2955988400684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31343332393/25697472000:ℚ) (15387669293718,15418260949470), powerIntervalFromScaled (42473402629/34263296000:ℚ) (15938035091460,15972307323053)⟩,⟨powerIntervalFromScaled (62847317907631503/250000000000000000:ℚ) (1330481473908,1334370514259), powerIntervalFromScaled (168312269769814671/500000000000000000:ℚ) (2038170907864,2042867330953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17624525621307,17670613104091), powerIntervalFromScaled (22616024897/17131648000:ℚ) (18270026383322,18320838476169)⟩,⟨powerIntervalFromScaled (118768726097356503/250000000000000000:ℚ) (3371355322710,3376663775628), powerIntervalFromScaled (285738827425614671/500000000000000000:ℚ) (4415880814703,4421106957552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16901724832782,16942652380314), powerIntervalFromScaled (331943657/256974720:ℚ) (17427998780285,17472669435570)⟩,⟨powerIntervalFromScaled (374934622976136277/1000000000000000000:ℚ) (2385732228218,2390684750740), powerIntervalFromScaled (461321271501625311/1000000000000000000:ℚ) (3229731167464,3235017516011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42473402629/34263296000:ℚ) (15938035091460,15972307323053), powerIntervalFromScaled (64733543101/51394944000:ℚ) (16498842956501,16536956292593)⟩,⟨powerIntervalFromScaled (278565648843936277/1000000000000000000:ℚ) (1545730618708,1549912481221), powerIntervalFromScaled (367749957203925311/1000000000000000000:ℚ) (2319244150785,2324153708530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22616024897/17131648000:ℚ) (18270026383322,18320838476169), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18928063318728,18983800755998)⟩,⟨powerIntervalFromScaled (511764778030136277/1000000000000000000:ℚ) (3758386581673,3763712522848), powerIntervalFromScaled (612434403544425311/1000000000000000000:ℚ) (4885740014373,4890806572260)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17427998780285,17472669435570), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17962983454834,18011534773814)⟩,⟨powerIntervalFromScaled (397272546433651899/1000000000000000000:ℚ) (2596191572034,2601262745475), powerIntervalFromScaled (7616556940490243/15625000000000000:ℚ) (3500512246161,3505833339736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64733543101/51394944000:ℚ) (16498842956501,16536956292593), powerIntervalFromScaled (131513964517/102789888000:ℚ) (17070121217610,17112238316797)⟩,⟨powerIntervalFromScaled (304356964055251899/1000000000000000000:ℚ) (1759182942395,1763612140517), powerIntervalFromScaled (12422812452802361/31250000000000000:ℚ) (2598649725035,2603722134308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18928063318728,18983800755998), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19598671227361,19659537383508)⟩,⟨powerIntervalFromScaled (547279000277951899/1000000000000000000:ℚ) (4145411718515,4150697374961), powerIntervalFromScaled (5095780509068559/7812500000000000:ℚ) (5356736211495,5361577104195)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17962983454834,18011534773814), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18233748779561,18284292502606)⟩,⟨powerIntervalFromScaled (217353138800289563/500000000000000000:ℚ) (2961187567729,2966406976523), powerIntervalFromScaled (484546203857337229/1000000000000000000:ℚ) (3469991197586,3475309935995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131513964517/102789888000:ℚ) (17070121217610,17112238316797), powerIntervalFromScaled (265074807349/205579776000:ℚ) (17359695498144,17403876135148)⟩,⟨powerIntervalFromScaled (172710026939089563/500000000000000000:ℚ) (2116432792384,2121193890425), powerIntervalFromScaled (396504567111537229/1000000000000000000:ℚ) (2588863264568,2593930733704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19598671227361,19659537383508), powerIntervalFromScaled (47091039899/34263296000:ℚ) (19938700044312,20002207642332)⟩,⟨powerIntervalFromScaled (299137527426639563/500000000000000000:ℚ) (4721611478123,4726741548966), powerIntervalFromScaled (656337717829937229/1000000000000000000:ℚ) (5405728850396,5410542735815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18233748779561,18284292502606), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (222550063587370029/500000000000000000:ℚ) (3065184825888,3070434173232), powerIntervalFromScaled (496024409400587371/1000000000000000000:ℚ) (3590722747197,3596048563227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265074807349/205579776000:ℚ) (17359695498144,17403876135148), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994)⟩,⟨powerIntervalFromScaled (178847399516520029/500000000000000000:ℚ) (2227194138525,2232039639874), powerIntervalFromScaled (409915694116987371/1000000000000000000:ℚ) (2717770436514,2722898758329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47091039899/34263296000:ℚ) (19938700044312,20002207642332), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (307797626824920029/500000000000000000:ℚ) (4922619926837,4927671106198), powerIntervalFromScaled (674905878446787371/1000000000000000000:ℚ) (5630584057170,5635265841258)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18781838203874,18836471848837)⟩,⟨powerIntervalFromScaled (227545613202832641/500000000000000000:ℚ) (3166213169141,3171486707241), powerIntervalFromScaled (20284133976485299/40000000000000000:ℚ) (3708482543131,3713809600739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17651897834196,17698183461994), powerIntervalFromScaled (269168563979/205579776000:ℚ) (17946731664693,17995163996129)⟩,⟨powerIntervalFromScaled (184805529207232641/500000000000000000:ℚ) (2336410147542,2341331059172), powerIntervalFromScaled (16918902565653299/40000000000000000:ℚ) (2845154387913,2850334143285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20628228650940,20697174915959)⟩,⟨powerIntervalFromScaled (316304859745082641/500000000000000000:ℚ) (5122634846415,5127595735795), powerIntervalFromScaled (27726946244973299/40000000000000000:ℚ) (5854601926112,5859139183375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18781838203874,18836471848837), powerIntervalFromScaled (1017399767/755808000:ℚ) (19059167379879,19115898927695)⟩,⟨powerIntervalFromScaled (58084571350157621/125000000000000000:ℚ) (3264104366254,3269396891021), powerIntervalFromScaled (517779733365965021/1000000000000000000:ℚ) (3823091168566,3828414236466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269168563979/205579776000:ℚ) (17946731664693,17995163996129), powerIntervalFromScaled (135607721147/102789888000:ℚ) (18244200406761,18294821413180)⟩,⟨powerIntervalFromScaled (47645739610395121/125000000000000000:ℚ) (2443875426465,2448863319431), powerIntervalFromScaled (435671981914465021/1000000000000000000:ℚ) (2970802270467,2976024666129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20628228650940,20697174915959), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20977736856566,21049480988810)⟩,⟨powerIntervalFromScaled (81164451938482621/125000000000000000:ℚ) (5321449813237,5326309756505), powerIntervalFromScaled (711137939477465021/1000000000000000000:ℚ) (6077567854487,6081948951652)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19059167379879,19115898927695), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19338689558943,19397554559384)⟩,⟨powerIntervalFromScaled (236926617709310239/500000000000000000:ℚ) (3358698112685,3364004945928), powerIntervalFromScaled (132012589853035657/250000000000000000:ℚ) (3934376897527,3939691332027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135607721147/102789888000:ℚ) (18244200406761,18294821413180), powerIntervalFromScaled (91087440203/68526592000:ℚ) (18544307456024,18597159365921)⟩,⟨powerIntervalFromScaled (196178269053410239/500000000000000000:ℚ) (2549394627638,2554441627597), powerIntervalFromScaled (112002710016460657/250000000000000000:ℚ) (3094510700752,3099767559585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20977736856566,21049480988810), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21330413229154,21405008009640)⟩,⟨powerIntervalFromScaled (332855091543660239/500000000000000000:ℚ) (5518865482131,5523614556657), powerIntervalFromScaled (182198926109435657/250000000000000000:ℚ) (6299274106172,6303488193985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19338689558943,19397554559384), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19620407243867,19681441436973)⟩,⟨powerIntervalFromScaled (120654592643255219/250000000000000000:ℚ) (3449841729843,3455158700720), powerIntervalFromScaled (537912109477872423/1000000000000000000:ℚ) (4042175411135,4047477138223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91087440203/68526592000:ℚ) (18544307456024,18597159365921), powerIntervalFromScaled (68827299731/51394944000:ℚ) (18847056186905,18902181484593)⟩,⟨powerIntervalFromScaled (100795040070280219/250000000000000000:ℚ) (2652781791411,2657880567764), powerIntervalFromScaled (459986114239872423/1000000000000000000:ℚ) (3216085179605,3221368929715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21330413229154,21405008009640), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21686261909432,21763760435964)⟩,⟨powerIntervalFromScaled (170447684398530219/250000000000000000:ℚ) (5714689205169,5719318212338), powerIntervalFromScaled (746144009376972423/1000000000000000000:ℚ) (6519519456320,6523556460725)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19620407243867,19681441436973), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19904322923593,19967562238804)⟩,⟨powerIntervalFromScaled (490969197890501043/1000000000000000000:ℚ) (3537389900216,3542713326000), powerIntervalFromScaled (34210121548327123/62500000000000000:ℚ) (4146329546192,4151615042939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68827299731/51394944000:ℚ) (18847056186905,18902181484593), powerIntervalFromScaled (16315063367/12092928000:ℚ) (19152449952907,19209891377205)⟩,⟨powerIntervalFromScaled (413634092194301043/1000000000000000000:ℚ) (2753859776834,2759003530692), powerIntervalFromScaled (29474678663333373/62500000000000000:ℚ) (3335339585306,3340643248041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21686261909432,21763760435964), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22045287011908,22125742697406)⟩,⟨powerIntervalFromScaled (697554664447001043/1000000000000000000:ℚ) (5908734690249,5913235145420), powerIntervalFromScaled (47698749414589623/62500000000000000:ℚ) (6738108871929,6741959484683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19904322923593,19967562238804), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20190439073384,20255919628671)⟩,⟨powerIntervalFromScaled (498903006668792849/1000000000000000000:ℚ) (3621204434086,3626531100314), powerIntervalFromScaled (556396901655684221/1000000000000000000:ℚ) (4246689072308,4251955347641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16315063367/12092928000:ℚ) (19152449952907,19209891377205), powerIntervalFromScaled (46567159259/34263296000:ℚ) (19460492086906,19520292629837)⟩,⟨powerIntervalFromScaled (423715709600192849/1000000000000000000:ℚ) (2852459766383,2857642217511), powerIntervalFromScaled (482834201772284221/1000000000000000000:ℚ) (3452095729365,3457412906408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22045287011908,22125742697406), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22407492625233,22490959196088)⟩,⟨powerIntervalFromScaled (712999415500292849/1000000000000000000:ℚ) (6100821694385,6105185816369), powerIntervalFromScaled (779900858397384221/1000000000000000000:ℚ) (6954853223824,6958508892610)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20190439073384,20255919628671), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20478758154977,20546516255993)⟩,⟨powerIntervalFromScaled (12660428762871121/25000000000000000:ℚ) (3701154064247,3706481204286), powerIntervalFromScaled (282507043908297303/500000000000000000:ℚ) (4343110494411,4348355069299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46567159259/34263296000:ℚ) (19460492086906,19520292629837), powerIntervalFromScaled (281449833869/205579776000:ℚ) (19771185901422,19833388806930)⟩,⟨powerIntervalFromScaled (10835561296676121/25000000000000000:ℚ) (2948420833412,2953636206278), powerIntervalFromScaled (246850671455147303/500000000000000000:ℚ) (3566182965819,3571507825455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22407492625233,22490959196088), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22772882812553,22859414307004)⟩,⟨powerIntervalFromScaled (18203062642493621/25000000000000000:ℚ) (6290775747339,6294996447425), powerIntervalFromScaled (398151946458847303/500000000000000000:ℚ) (7169569026252,7173021944342)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20478758154977,20546516255993), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20769282616756,20839354755983)⟩,⟨powerIntervalFromScaled (513509044230218643/1000000000000000000:ℚ) (3777114265665,3782439539754), powerIntervalFromScaled (286605339377530901/500000000000000000:ℚ) (4435456877910,4440677765005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281449833869/205579776000:ℚ) (19771185901422,19833388806930), powerIntervalFromScaled (35437089023/25697472000:ℚ) (20084534688896,20149183451580)⟩,⟨powerIntervalFromScaled (442751818874718643/1000000000000000000:ℚ) (3041589563151,3046832572192), powerIntervalFromScaled (252096774157380901/500000000000000000:ℚ) (3677437846533,3682765109194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22772882812553,22859414307004), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23141461611862,23231112378388)⟩,⟨powerIntervalFromScaled (742921509987818643/1000000000000000000:ℚ) (6478427901944,6482498772536), powerIntervalFromScaled (406193220497780901/500000000000000000:ℚ) (7382078200840,7385321296339)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20769282616756,20839354755983), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21062014893902,21134437749821)⟩,⟨powerIntervalFromScaled (520176160923121219/1000000000000000000:ℚ) (3848967097592,3854288571370), powerIntervalFromScaled (580983914513855381/1000000000000000000:ℚ) (4523597694261,4528793377025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35437089023/25697472000:ℚ) (20084534688896,20149183451580), powerIntervalFromScaled (95181196833/68526592000:ℚ) (20400541721953,20467680085812)⟩,⟨powerIntervalFromScaled (451701368137121219/1000000000000000000:ℚ) (3131819719759,3137085553946), powerIntervalFromScaled (514308148112955381/1000000000000000000:ℚ) (3785703816336,3791028739477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23141461611862,23231112378388), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23513233036339,23606057732074)⟩,⟨powerIntervalFromScaled (757394060433721219/1000000000000000000:ℚ) (6663614508005,6667529810898), powerIntervalFromScaled (828145912739155381/1000000000000000000:ℚ) (7592207862169,7595234786888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21062014893902,21134437749821), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21356957408552,21431767844812)⟩,⟨powerIntervalFromScaled (526416029321008547/1000000000000000000:ℚ) (3916601065889,3921917188460), powerIntervalFromScaled (147082774162049857/250000000000000000:ℚ) (4607408684947,4612578096297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95181196833/68526592000:ℚ) (20400541721953,20467680085812), powerIntervalFromScaled (143795234407/102789888000:ℚ) (20719210253664,20788882210863)⟩,⟨powerIntervalFromScaled (460268712126108547/1000000000000000000:ℚ) (3218971953207,3224256259987), powerIntervalFromScaled (131010633313324857/250000000000000000:ℚ) (3890830942845,3896149305231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23513233036339,23606057732074), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23888201074684,23984254663853)⟩,⟨powerIntervalFromScaled (771537843564708547/1000000000000000000:ℚ) (6846177007078,6849931661397), powerIntervalFromScaled (210894944638074857/250000000000000000:ℚ) (7799790122556,7802595240536)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21356957408552,21431767844812), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21654112569956,21731347634554)⟩,⟨powerIntervalFromScaled (26611311563496631/50000000000000000:ℚ) (3979911003815,3985220585353), powerIntervalFromScaled (148812396351974547/250000000000000000:ℚ) (4686771742237,4691914242718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143795234407/102789888000:ℚ) (20719210253664,20788882210863), powerIntervalFromScaled (289637347129/205579776000:ℚ) (21040543517802,21112793307447)⟩,⟨powerIntervalFromScaled (23422575789056631/50000000000000000:ℚ) (3302913540899,3308212409560), powerIntervalFromScaled (133348538174299547/250000000000000000:ℚ) (3992675676641,3997983762094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23888201074684,23984254663853), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24266369691444,24365707443814)⟩,⟨powerIntervalFromScaled (39267529894156631/50000000000000000:ℚ) (7025961745844,7029551315694), powerIntervalFromScaled (214671391583474547/250000000000000000:ℚ) (8004661913983,8007240289701)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21654112569956,21731347634554), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21953482774619,22033179699094)⟩,⟨powerIntervalFromScaled (53760439940069933/100000000000000000:ℚ) (4038797969684,4044100158614), powerIntervalFromScaled (75217099639013953/125000000000000000:ℚ) (4761574805269,4766690160794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289637347129/205579776000:ℚ) (21040543517802,21112793307447), powerIntervalFromScaled (24307018787/17131648000:ℚ) (21364544729095,21439416836025)⟩,⟨powerIntervalFromScaled (47624749418529933/100000000000000000:ℚ) (3383518159707,3388828104239), powerIntervalFromScaled (67795063850651453/125000000000000000:ℚ) (4091100638230,4096395218866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24266369691444,24365707443814), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24647742827333,24750420316683)⟩,⟨powerIntervalFromScaled (79883011154949933/100000000000000000:ℚ) (7202819806093,7206240487921), powerIntervalFromScaled (109182607358876453/125000000000000000:ℚ) (8206664825396,8209012211677)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21953482774619,22033179699094), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22255070406456,22337266605085)⟩,⟨powerIntervalFromScaled (108509642989558869/200000000000000000:ℚ) (4093169160097,4098463419864), powerIntervalFromScaled (151947550424953077/250000000000000000:ℚ) (4831711770280,4836800129441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24307018787/17131648000:ℚ) (21364544729095,21439416836025), powerIntervalFromScaled (293731103759/205579776000:ℚ) (21691217083465,21768756237058)⟩,⟨powerIntervalFromScaled (96730882079078869/200000000000000000:ℚ) (3460665684883,3465983626357), powerIntervalFromScaled (137734791224278077/250000000000000000:ℚ) (4185974428685,4191252747702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24647742827333,24750420316683), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25032324399547,25138397502161)⟩,⟨powerIntervalFromScaled (162394844043838869/200000000000000000:ℚ) (7376606849590,7379855459293), powerIntervalFromScaled (221975822851853077/250000000000000000:ℚ) (8405644953835,8407757779483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22255070406456,22337266605085), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22558877836934,22643610905939)⟩,⟨powerIntervalFromScaled (273527702854044659/500000000000000000:ℚ) (4142937837665,4148223923091), powerIntervalFromScaled (38337957527470201/62500000000000000:ℚ) (4897082413911,4902144284876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293731103759/205579776000:ℚ) (21691217083465,21768756237058), powerIntervalFromScaled (147888991037/102789888000:ℚ) (22020563758278,22100814931271)⟩,⟨powerIntervalFromScaled (245335036704494659/500000000000000000:ℚ) (3534242012777,3539565261284), powerIntervalFromScaled (34945482685795201/62500000000000000:ℚ) (4277171461417,4282431215437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25032324399547,25138397502161), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25420118302067,25529643195242)⟩,⟨powerIntervalFromScaled (412390402508594659/500000000000000000:ℚ) (7547182976325,7550256936117), powerIntervalFromScaled (56375659335613951/62500000000000000:ℚ) (8601452767985,8603328125167)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22558877836934,22643610905939), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22864907425214,22952215141978)⟩,⟨powerIntervalFromScaled (275561872064191761/500000000000000000:ℚ) (4188023272288,4193301205553), powerIntervalFromScaled (4948685790290859/8000000000000000:ℚ) (4957592328737,4962628555750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147888991037/102789888000:ℚ) (22020563758278,22100814931271), powerIntervalFromScaled (99274953463/68526592000:ℚ) (22352587912570,22435596319893)⟩,⟨powerIntervalFromScaled (248646168131391761/500000000000000000:ℚ) (3604138904885,3609465141068), powerIntervalFromScaled (4535390732622859/8000000000000000:ℚ) (4364571812833,4369811133854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25420118302067,25529643195242), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25811128405966,25924161566534)⟩,⟨powerIntervalFromScaled (418623895320841761/500000000000000000:ℚ) (7714412594860,7717309919915), powerIntervalFromScaled (7326242929935659/8000000000000000:ℚ) (8793942983034,8795578614409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22864907425214,22952215141978), powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580)⟩,⟨powerIntervalFromScaled (34671940344297453/62500000000000000:ℚ) (4228350695233,4233620741466), powerIntervalFromScaled (623323029371512161/1000000000000000000:ℚ) (5013152870255,5018164609742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99274953463/68526592000:ℚ) (22352587912570,22435596319893), powerIntervalFromScaled (18741983669/12848736000:ℚ) (22687292687286,22773103784910)⟩,⟨powerIntervalFromScaled (31469943390272453/62500000000000000:ℚ) (3670253851008,3675581107203), powerIntervalFromScaled (574325223804512161/1000000000000000000:ℚ) (4448061090039,4453278526992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25811128405966,25924161566534), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575)⟩,⟨powerIntervalFromScaled (53085821473997453/62500000000000000:ℚ) (7878164303615,7880883588495), powerIntervalFromScaled (929210521571012161/1000000000000000000:ℚ) (8982974445727,8984368731363)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23796352546819,23891612671153)⟩,⟨powerIntervalFromScaled (529625909305092673/1000000000000000000:ℚ) (3951537424443,3956850119057), powerIntervalFromScaled (659156815598158421/1000000000000000000:ℚ) (5439680886865,5444475679094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18741983669/12848736000:ℚ) (22687292687286,22773103784910), powerIntervalFromScaled (50660915889/34263296000:ℚ) (23364756572663,23456310377266)⟩,⟨powerIntervalFromScaled (481039026204492673/1000000000000000000:ℚ) (3433362234684,3438677633399), powerIntervalFromScaled (615626586209458421/1000000000000000000:ℚ) (4922985944075,4928036968802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26205358559701,26321956762575), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27003494299156,27127394096515)⟩,⟨powerIntervalFromScaled (832845613445992673/1000000000000000000:ℚ) (7655230690649,7658191131069), powerIntervalFromScaled (982734958134358421/1000000000000000000:ℚ) (9748793643513,9749152554367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23796352546819,23891612671153), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24428469460337,24529223363312)⟩,⟨powerIntervalFromScaled (106662687543015993/200000000000000000:ℚ) (3991793096149,3997101286947), powerIntervalFromScaled (666859361556872461/1000000000000000000:ℚ) (5532788207965,5537529073600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50660915889/34263296000:ℚ) (23364756572663,23456310377266), powerIntervalFromScaled (77014812991/51394944000:ℚ) (24052980188610,24150461388287)⟩,⟨powerIntervalFromScaled (98030768059895993/200000000000000000:ℚ) (3528811425667,3534134358805), powerIntervalFromScaled (628983164054372461/1000000000000000000:ℚ) (5079792153813,5084773349051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27003494299156,27127394096515), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27814555866622,27945987899383)⟩,⟨powerIntervalFromScaled (170805522589755993/200000000000000000:ℚ) (7941309990262,7943959299496), powerIntervalFromScaled (1008535815163972461/1000000000000000000:ℚ) (10124756659441,10124938575193)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24428469460337,24529223363312), powerIntervalFromScaled (6541502223/4282912000:ℚ) (25069530610574,25175933684689)⟩,⟨powerIntervalFromScaled (535194586316388219/1000000000000000000:ℚ) (4012378563429,4017684223760), powerIntervalFromScaled (134552433191121847/200000000000000000:ℚ) (5604476985745,5609174784067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77014812991/51394944000:ℚ) (24052980188610,24150461388287), powerIntervalFromScaled (9180970841/6046464000:ℚ) (24751988033911,24855583204874)⟩,⟨powerIntervalFromScaled (497645659143688219/1000000000000000000:ℚ) (3607880287536,3613206627989), powerIntervalFromScaled (128145423594821847/200000000000000000:ℚ) (5218940799266,5223854157838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27814555866622,27945987899383), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28638573264374,28777770507323)⟩,⟨powerIntervalFromScaled (873803226944888219/1000000000000000000:ℚ) (8211364364361,8213706290502), powerIntervalFromScaled (206589169643801847/200000000000000000:ℚ) (10484196404553,10484914821726)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (25069530610574,25175933684689), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25719554167234,25831763209200)⟩,⟨powerIntervalFromScaled (535253814985633433/1000000000000000000:ℚ) (4013027246803,4018332824908), powerIntervalFromScaled (676847984669580667/1000000000000000000:ℚ) (5654268897120,5658936001316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9180970841/6046464000:ℚ) (24751988033911,24855583204874), powerIntervalFromScaled (13176948551/8565824000:ℚ) (25461804338596,25571701927924)⟩,⟨powerIntervalFromScaled (503499557319333433/1000000000000000000:ℚ) (3670045818112,3675373073817), powerIntervalFromScaled (650841856541980667/1000000000000000000:ℚ) (5339732155189,5344582270214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28638573264374,28777770507323), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29475576159252,29622773899283)⟩,⟨powerIntervalFromScaled (892158080365633433/1000000000000000000:ℚ) (8464551257492,8466593330148), powerIntervalFromScaled (1055949053677880667/1000000000000000000:ℚ) (10826507030551,10827753021132)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25719554167234,25831763209200), powerIntervalFromScaled (3387186643/2141456000:ℚ) (27046560292000,27170857219540)⟩,⟨powerIntervalFromScaled (92789292790610717/200000000000000000:ℚ) (3256615054484,3261906278391), powerIntervalFromScaled (11664261579009867/15625000000000000:ℚ) (6524226544714,6528259645756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13176948551/8565824000:ℚ) (25461804338596,25571701927924), powerIntervalFromScaled (81108569621/51394944000:ℚ) (26913957940704,27037033107500)⟩,⟨powerIntervalFromScaled (87634296217850717/200000000000000000:ℚ) (2995733274757,3000963205930), powerIntervalFromScaled (11455161403947367/15625000000000000:ℚ) (6354080336501,6358251384303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29475576159252,29622773899283), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31188655479211,31352569216588)⟩,⟨powerIntervalFromScaled (167909732630970717/200000000000000000:ℚ) (7745402176591,7748266190253), powerIntervalFromScaled (18198186574397367/15625000000000000:ℚ) (12490469679455,12494495544874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (27046560292000,27170857219540), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (224638014599887231/500000000000000000:ℚ) (3107285109436,3112545114287), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81108569621/51394944000:ℚ) (26913957940704,27037033107500), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (218007897035087231/500000000000000000:ℚ) (2974227690412,2979451139313), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31188655479211,31352569216588), powerIntervalFromScaled (927505853/535364000:ℚ) (32954024755078,33135622859420)⟩,⟨powerIntervalFromScaled (431742773960437231/500000000000000000:ℚ) (8070111421302,8072615753840), powerIntervalFromScaled (1206185812408164937/1000000000000000000:ℚ) (13144987770789,13150197869428)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T19Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T19Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T19Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T19Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T19Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T19Pack4Fast.wy smallRowParametersB7T19Pack4Fast.wz smallRowParametersB7T19Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(2414697937/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7341184273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3614176273129/8000000000000:ℚ)):ℝ)*|v|^p+(((2949/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(409375663/642436800:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7538402273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3505674273129/8000000000000:ℚ)):ℝ)*|v|^p+(((27001/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(409375663/642436800:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8174981273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2473021273129/8000000000000:ℚ)):ℝ)*|v|^p+(((16467/250000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T17Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T18Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB7T19Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
