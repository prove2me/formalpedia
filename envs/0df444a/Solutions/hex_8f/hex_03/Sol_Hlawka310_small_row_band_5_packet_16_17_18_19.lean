-- Prove2me | solution 1 for Hlawka310.small_row_band_5_packet_16_17_18_19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:04:36.78116+00:00
-- url     : https://prove2.me/submissions/53218592-585a-4cf2-b5cc-19093d96cbff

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

def smallRowParametersB5T16Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7914151273129/8000000000000:ℚ),(6830207273129/8000000000000:ℚ),(-2259/5000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (442417719125863229/500000000000000000:ℚ) (8358866623913,8361069190962)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451), powerIntervalFromScaled (1776981197/6424368000:ℚ) (622875475765,630932222132)⟩,⟨powerIntervalFromScaled (810513994241181199/1000000000000000000:ℚ) (7350612846053,7353938890717), powerIntervalFromScaled (48441605695291061/50000000000000000:ℚ) (9546682770371,9547333708978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994)⟩,⟨powerIntervalFromScaled (707378311854981199/1000000000000000000:ℚ) (6021744395767,6026235013472), powerIntervalFromScaled (44516935368956061/50000000000000000:ℚ) (8435145581745,8437255600460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442), powerIntervalFromScaled (837540147/2141456000:ℚ) (1316316706432,1328732104746)⟩,⟨powerIntervalFromScaled (740734005979781199/1000000000000000000:ℚ) (6442287303314,6446451910206), powerIntervalFromScaled (46157979341326061/50000000000000000:ℚ) (8894600593585,8896132059220)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (622875475765,630932222132), powerIntervalFromScaled (1401204777/4282912000:ℚ) (895131642500,905189035922)⟩,⟨powerIntervalFromScaled (900285751408506601/1000000000000000000:ℚ) (8573574920505,8575514404669), powerIntervalFromScaled (38959091300859221/40000000000000000:ℚ) (9621055069466,9621601340878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2025303541948,2040331883161)⟩,⟨powerIntervalFromScaled (786771466684606601/1000000000000000000:ℚ) (7037300402435,7040935422524), powerIntervalFromScaled (34856699929079221/40000000000000000:ℚ) (8173810116067,8176232944664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1316316706432,1328732104746), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1711630735530,1725675383000)⟩,⟨powerIntervalFromScaled (818237116700706601/1000000000000000000:ℚ) (7453458925325,7456679231151), powerIntervalFromScaled (36185326378191221/40000000000000000:ℚ) (8634300419435,8636164055879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (895131642500,905189035922), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904)⟩,⟨powerIntervalFromScaled (113988306163570243/125000000000000000:ℚ) (8736198911979,8737933868194), powerIntervalFromScaled (245429232527245163/250000000000000000:ℚ) (9733274448401,9733661193846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2025303541948,2040331883161), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663)⟩,⟨powerIntervalFromScaled (98648614116582743/125000000000000000:ℚ) (7069003117608,7072607790301), powerIntervalFromScaled (217174935041045163/250000000000000000:ℚ) (8136488033234,8138954543191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1711630735530,1725675383000), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2163140591911,2178527559717)⟩,⟨powerIntervalFromScaled (102167806615907743/125000000000000000:ℚ) (7441521788696,7444754474850), powerIntervalFromScaled (225016755201495163/250000000000000000:ℚ) (8570523242738,8572466521902)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1404327022826,1417147839751)⟩,⟨powerIntervalFromScaled (232181789867953061/250000000000000000:ℚ) (8973304392736,8974733207179), powerIntervalFromScaled (481641192314200999/500000000000000000:ℚ) (9466668337507,9467430933960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663), powerIntervalFromScaled (371798021/685265920:ℚ) (2669362471135,2685734456615)⟩,⟨powerIntervalFromScaled (200467124446353061/250000000000000000:ℚ) (7236023473804,7239464841118), powerIntervalFromScaled (420484882299850999/500000000000000000:ℚ) (7758799211513,7761693421939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2163140591911,2178527559717), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2410280042946,2426209525220)⟩,⟨powerIntervalFromScaled (206955247731228061/250000000000000000:ℚ) (7581712891996,7584798420423), powerIntervalFromScaled (434531288964300999/500000000000000000:ℚ) (8141467628605,8143928325002)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1404327022826,1417147839751), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984)⟩,⟨powerIntervalFromScaled (461604523431792959/500000000000000000:ℚ) (8895298796423,8896829355891), powerIntervalFromScaled (119615911633208599/125000000000000000:ℚ) (9375305447454,9376194323949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2669362471135,2685734456615), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405)⟩,⟨powerIntervalFromScaled (396262791060742959/500000000000000000:ℚ) (7112834879854,7116397250981), powerIntervalFromScaled (103802968529346099/125000000000000000:ℚ) (7616663434844,7619711680450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2410280042946,2426209525220), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2671830955375,2688206577245)⟩,⟨powerIntervalFromScaled (407953989118742959/500000000000000000:ℚ) (7422394855750,7425647320333), powerIntervalFromScaled (107041498881708599/125000000000000000:ℚ) (7967332556315,7969993875972)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035)⟩,⟨powerIntervalFromScaled (445766246885029441/500000000000000000:ℚ) (8451721264009,8453811037407), powerIntervalFromScaled (763920796132453/800000000000000:ℚ) (9346233918450,9347162703604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154)⟩,⟨powerIntervalFromScaled (377086739829079441/500000000000000000:ℚ) (6614258181569,6618277704674), powerIntervalFromScaled (659616802380293/800000000000000:ℚ) (7537473183430,7540605564372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2671830955375,2688206577245), powerIntervalFromScaled (762384863/1284873600:ℚ) (3238604652912,3255553201676)⟩,⟨powerIntervalFromScaled (385646342352979441/500000000000000000:ℚ) (6835385802515,6839209143791), powerIntervalFromScaled (678298917359893/800000000000000:ℚ) (7852298161793,7855088956820)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (461940414563562769/500000000000000000:ℚ) (8904783736541,8906301977964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (393359093286412769/500000000000000000:ℚ) (7036602189532,7040237875628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3238604652912,3255553201676), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (401914767354512769/500000000000000000:ℚ) (7261965357195,7265380848433)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (51477517/75580800:ℚ) (4362397034202,4379183345083)⟩,⟨powerIntervalFromScaled (6897716654917/10000000000000:ℚ) (5803427764818,5808070796992), powerIntervalFromScaled (832301851113916693/1000000000000000000:ℚ) (7641914793238,7644935955868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5867735559342,5882235786319)⟩,⟨powerIntervalFromScaled (5394664213681/10000000000000:ℚ) (4048523875570,4053907828432), powerIntervalFromScaled (685620465246316693/1000000000000000000:ℚ) (5752328329996,5757005310813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (5111228189/6424368000:ℚ) (6102403182459,6116372813453)⟩,⟨powerIntervalFromScaled (5160527186547/10000000000000:ℚ) (3793703675846,3799111727607), powerIntervalFromScaled (685620465246316693/1000000000000000000:ℚ) (5752328329996,5757005310813)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4362397034202,4379183345083), powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924)⟩,⟨powerIntervalFromScaled (440476020616187/800000000000000:ℚ) (4171470336077,4176834136430), powerIntervalFromScaled (187174588283221939/250000000000000000:ℚ) (6544025162133,6548104740575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5867735559342,5882235786319), powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744)⟩,⟨powerIntervalFromScaled (322042548870587/800000000000000:ℚ) (2636453629554,2641624462651), powerIntervalFromScaled (149541125154721939/250000000000000000:ℚ) (4709949814239,4715164571585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5111228189/6424368000:ℚ) (6102403182459,6116372813453), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405)⟩,⟨powerIntervalFromScaled (279401577857707/800000000000000:ℚ) (2141141244523,2145996867785), powerIntervalFromScaled (143674434576796939/250000000000000000:ℚ) (4441716931951,4447017930950)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7649532023751,7659026894699)⟩,⟨powerIntervalFromScaled (104561804042779837/250000000000000000:ℚ) (2788402169925,2793640938655), powerIntervalFromScaled (676293854708293399/1000000000000000000:ℚ) (5638046709719,5642797193307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9051382392449,9055559881764)⟩,⟨powerIntervalFromScaled (69648479366154837/250000000000000000:ℚ) (1537513366828,1541750335697), powerIntervalFromScaled (527848130418893399/1000000000000000000:ℚ) (3921420370616,3926819386397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405), powerIntervalFromScaled (2136844021/2141456000:ℚ) (9953538935957,9953753535333)⟩,⟨powerIntervalFromScaled (47193638026929837/250000000000000000:ℚ) (869306565064,872432995138), powerIntervalFromScaled (474365920691993399/1000000000000000000:ℚ) (3353270500806,3358659817438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7649532023751,7659026894699), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (14817411332648939/50000000000000000:ℚ) (1683173942611,1687587794626), powerIntervalFromScaled (616819581170518801/1000000000000000000:ℚ) (4926713328201,4931841928107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9051382392449,9055559881764), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930)⟩,⟨powerIntervalFromScaled (8547433794393939/50000000000000000:ℚ) (751725199944,754589906674), powerIntervalFromScaled (476634544300718801/1000000000000000000:ℚ) (3376792378596,3382184751966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2136844021/2141456000:ℚ) (9953538935957,9953753535333), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (1856537958138939/50000000000000000:ℚ) (80259000892,80830183419), powerIntervalFromScaled (386418889949918801/1000000000000000000:ℚ) (2483090018893,2488179216393)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182)⟩,⟨powerIntervalFromScaled (92968380470136771/500000000000000000:ℚ) (850227504505,853313148562), powerIntervalFromScaled (57146792164968213/100000000000000000:ℚ) (4405191715674,4410502648168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118)⟩,⟨powerIntervalFromScaled (40785163523336771/500000000000000000:ℚ) (254254186227,255630063224), powerIntervalFromScaled (44636328236178213/100000000000000000:ℚ) (3067276051090,3072608270395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (453519761/377904000:ℚ) (14801702175504,14828724917209)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31325561668818213/100000000000000000:ℚ) (1825716006915,1830284965617)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13157814183046,13174619829418)⟩,⟨powerIntervalFromScaled (218820682769419603/1000000000000000000:ℚ) (1079326217262,1082863523666), powerIntervalFromScaled (109616991165019543/250000000000000000:ℚ) (2988115237393,2993424873772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575)⟩,⟨powerIntervalFromScaled (127553024053719603/1000000000000000000:ℚ) (489477770353,491653011404), powerIntervalFromScaled (83672598250819543/250000000000000000:ℚ) (2011625267618,2016372080645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14801702175504,14828724917209), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16175025434584,16211244063194)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37849632049469543/250000000000000000:ℚ) (629191558498,631754500685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13157814183046,13174619829418), powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006)⟩,⟨powerIntervalFromScaled (9115187409378979/50000000000000000:ℚ) (825999143359,829032082759), powerIntervalFromScaled (419443781633605457/1000000000000000000:ℚ) (2800097692045,2805341176488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511)⟩,⟨powerIntervalFromScaled (5291529571853979/50000000000000000:ℚ) (372341997852,374147066988), powerIntervalFromScaled (328728764148005457/1000000000000000000:ℚ) (1959345659318,1964045118427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16175025434584,16211244063194), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17613712901052,17660150722730)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6816539724241021/50000000000000000:ℚ) (539609430503,541929788568)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833)⟩,⟨powerIntervalFromScaled (37399410525425147/250000000000000000:ℚ) (618256680008,620791076057), powerIntervalFromScaled (202203684179351/500000000000000:ℚ) (2654264533547,2659443982163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415)⟩,⟨powerIntervalFromScaled (22408042060875147/250000000000000000:ℚ) (291902497226,293422549813), powerIntervalFromScaled (164213789565051/500000000000000:ℚ) (1956716080156,1961413103690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17613712901052,17660150722730), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19118154398834,19175867300421)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46026697089274853/250000000000000000:ℚ) (837995724778,841054889642)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325)⟩,⟨powerIntervalFromScaled (60402065302480087/500000000000000000:ℚ) (452004833715,454066693863), powerIntervalFromScaled (78688520327542873/200000000000000000:ℚ) (2549494735578,2554620941475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415), powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724)⟩,⟨powerIntervalFromScaled (39538100882530087/500000000000000000:ℚ) (242945558658,244276573674), powerIntervalFromScaled (66777368997902873/200000000000000000:ℚ) (2004553221160,2009293746520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19118154398834,19175867300421), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20688727076541,20758802625193)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (114032366390919913/500000000000000000:ℚ) (1146781081472,1150436953914)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17961751237408,18010745703844)⟩,⟨powerIntervalFromScaled (171752445783127583/1000000000000000000:ℚ) (756909276653,759786064617), powerIntervalFromScaled (158812986579115527/500000000000000000:ℚ) (1863155212968,1867762141488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923)⟩,⟨powerIntervalFromScaled (139797005875227583/1000000000000000000:ℚ) (559828519070,562205424912), powerIntervalFromScaled (138099230558415527/500000000000000000:ℚ) (1518183138153,1522395146977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20688727076541,20758802625193), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21498927215445,21575601593249)⟩,⟨powerIntervalFromScaled (14299226508084473/500000000000000000:ℚ) (54747252387,55167881953), powerIntervalFromScaled (184733143157372417/1000000000000000000:ℚ) (842176027872,845244271588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17961751237408,18010745703844), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191)⟩,⟨powerIntervalFromScaled (1270046119033641/7812500000000000:ℚ) (698339198547,701076359985), powerIntervalFromScaled (313100012739107347/1000000000000000000:ℚ) (1824387460020,1828955050730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020)⟩,⟨powerIntervalFromScaled (4400667392293939/31250000000000000:ℚ) (565848794615,568242327945), powerIntervalFromScaled (281380335449807347/1000000000000000000:ℚ) (1560095908787,1564361584576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21498927215445,21575601593249), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22325796271749,22409352871125)⟩,⟨powerIntervalFromScaled (40617585064592653/1000000000000000000:ℚ) (91538623422,92172264087), powerIntervalFromScaled (3149358422767093/15625000000000000:ℚ) (956903492872,960209463868)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309)⟩,⟨powerIntervalFromScaled (154417706199876639/1000000000000000000:ℚ) (647659752372,650270273463), powerIntervalFromScaled (309624536665942117/1000000000000000000:ℚ) (1794794009933,1799330757638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565)⟩,⟨powerIntervalFromScaled (143324353174276639/1000000000000000000:ℚ) (580644990749,583078990853), powerIntervalFromScaled (288044229148542117/1000000000000000000:ℚ) (1614525256703,1618858159297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22325796271749,22409352871125), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23169378194569,23260104139042)⟩,⟨powerIntervalFromScaled (51607008194557883/1000000000000000000:ℚ) (130007538257,130839983286), powerIntervalFromScaled (217368573573423361/1000000000000000000:ℚ) (1068848560223,1072366902510)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (73658799502377731/500000000000000000:ℚ) (604500022560,606998100612), powerIntervalFromScaled (153604063601812769/500000000000000000:ℚ) (1774309205668,1778824183850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (73658799502377731/500000000000000000:ℚ) (604500022560,606998100612), powerIntervalFromScaled (148100236944212769/500000000000000000:ℚ) (1681944568643,1686357007740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23169378194569,23260104139042), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (30778909728337231/500000000000000000:ℚ) (168329079048,169342592145), powerIntervalFromScaled (116075984994972269/500000000000000000:ℚ) (1177017119301,1180724220471)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T16Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T16Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (416966512945863229/500000000000000000:ℚ) (7663867685628,7666865203448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (433046117968013229/500000000000000000:ℚ) (8100731040543,8103239164380)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969)⟩,⟨powerIntervalFromScaled (550239487257481199/1000000000000000000:ℚ) (4167524396865,4172888927567), powerIntervalFromScaled (37480646138501061/50000000000000000:ℚ) (6555740377744,6559810015257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994)⟩,⟨powerIntervalFromScaled (707378311854981199/1000000000000000000:ℚ) (6021744395767,6026235013472), powerIntervalFromScaled (44516935368956061/50000000000000000:ℚ) (8435145581745,8437255600460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2733486743574,2749949787006)⟩,⟨powerIntervalFromScaled (598612237753781199/1000000000000000000:ℚ) (4715115957399,4720328829218), powerIntervalFromScaled (40186379030971061/50000000000000000:ℚ) (7260615915428,7264032756044)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351)⟩,⟨powerIntervalFromScaled (623325318565606601/1000000000000000000:ℚ) (5003031810518,5008126708490), powerIntervalFromScaled (28583626188591221/40000000000000000:ℚ) (6111911002507,6116335255161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2025303541948,2040331883161)⟩,⟨powerIntervalFromScaled (786771466684606601/1000000000000000000:ℚ) (7037300402435,7040935422524), powerIntervalFromScaled (34856699929079221/40000000000000000:ℚ) (8173810116067,8176232944664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2733486743574,2749949787006), powerIntervalFromScaled (894817157/1511616000:ℚ) (3222200022969,3239138873617)⟩,⟨powerIntervalFromScaled (666890767639006601/1000000000000000000:ℚ) (5523567737276,5528388439061), powerIntervalFromScaled (30516646229623221/40000000000000000:ℚ) (6726898328266,6730819252452)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351), powerIntervalFromScaled (331943657/513949440:ℚ) (3889654176110,3906695396154)⟩,⟨powerIntervalFromScaled (80565708660445243/125000000000000000:ℚ) (5254298464501,5259270456627), powerIntervalFromScaled (344550643257287381/500000000000000000:ℚ) (5795165986726,5799814552669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2025303541948,2040331883161), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2229406471430,2244951173534)⟩,⟨powerIntervalFromScaled (101337511443195243/125000000000000000:ℚ) (7353085699598,7356409226526), powerIntervalFromScaled (426171589988437381/500000000000000000:ℚ) (7913018125039,7915740883566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3222200022969,3239138873617), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3482801508484,3499849942885)⟩,⟨powerIntervalFromScaled (85651276826307743/125000000000000000:ℚ) (5747286121426,5751966416064), powerIntervalFromScaled (366326765937387381/500000000000000000:ℚ) (6339584708401,6343832756739)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3889654176110,3906695396154), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (5114588868444687/8000000000000000:ℚ) (5192282298781,5197286299915), powerIntervalFromScaled (170566169186995163/250000000000000000:ℚ) (5711125076144,5715828945670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2229406471430,2244951173534), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663)⟩,⟨powerIntervalFromScaled (6463501357706287/8000000000000000:ℚ) (7316405895884,7319766642875), powerIntervalFromScaled (212072361803995163/250000000000000000:ℚ) (7857940671125,7860725172711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3482801508484,3499849942885), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3754317153905,3771383718755)⟩,⟨powerIntervalFromScaled (5414444750432687/8000000000000000:ℚ) (5644298297398,5649044847487), powerIntervalFromScaled (180737485877645163/250000000000000000:ℚ) (6216947092359,6221291574150)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689)⟩,⟨powerIntervalFromScaled (157776747519503061/250000000000000000:ℚ) (5094805830004,5099857938292), powerIntervalFromScaled (336225307645300999/500000000000000000:ℚ) (5591166683690,5595946338955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663), powerIntervalFromScaled (371798021/685265920:ℚ) (2669362471135,2685734456615)⟩,⟨powerIntervalFromScaled (200467124446353061/250000000000000000:ℚ) (7236023473804,7239464841118), powerIntervalFromScaled (420484882299850999/500000000000000000:ℚ) (7758799211513,7761693421939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3754317153905,3771383718755), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4036807828956,4053796778694)⟩,⟨powerIntervalFromScaled (166265566394378061/250000000000000000:ℚ) (5501393158341,5506227060710), powerIntervalFromScaled (354972460864600999/500000000000000000:ℚ) (6053782631919,6058249894198)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559)⟩,⟨powerIntervalFromScaled (309956107903042959/500000000000000000:ℚ) (4962946428392,4968059242818), powerIntervalFromScaled (82462816117058599/125000000000000000:ℚ) (5436558081155,5441429824951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2669362471135,2685734456615), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405)⟩,⟨powerIntervalFromScaled (396262791060742959/500000000000000000:ℚ) (7112834879854,7116397250981), powerIntervalFromScaled (103802968529346099/125000000000000000:ℚ) (7616663434844,7619711680450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4036807828956,4053796778694), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4330332680615,4347144080114)⟩,⟨powerIntervalFromScaled (325007113975292959/500000000000000000:ℚ) (5319982956524,5324919874000), powerIntervalFromScaled (86709901556583599/125000000000000000:ℚ) (5851658817026,5856269199870)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559), powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953)⟩,⟨powerIntervalFromScaled (289378007189129441/500000000000000000:ℚ) (4487746489758,4493034342364), powerIntervalFromScaled (521514929612773/800000000000000:ℚ) (5342534607574,5347459207301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154)⟩,⟨powerIntervalFromScaled (377086739829079441/500000000000000000:ℚ) (6614258181569,6618277704674), powerIntervalFromScaled (659616802380293/800000000000000:ℚ) (7537473183430,7540605564372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4330332680615,4347144080114), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4950713498775,4966853714173)⟩,⟨powerIntervalFromScaled (300081316728129441/500000000000000000:ℚ) (4733018834154,4738225107542), powerIntervalFromScaled (545618779340693/800000000000000:ℚ) (5708167151517,5712872934587)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (305590116537762769/500000000000000000:ℚ) (4860860527931,4866016813231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (393359093286412769/500000000000000000:ℚ) (7036602189532,7040237875628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4950713498775,4966853714173), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (316309325061362769/500000000000000000:ℚ) (5112695100117,5117738583313)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7614823949609,7624436260785)⟩,⟨powerIntervalFromScaled (730492747843/2000000000000:ℚ) (2286322553737,2291286473744), powerIntervalFromScaled (507956820795416693/1000000000000000000:ℚ) (3706824719261,3712235318922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5867735559342,5882235786319)⟩,⟨powerIntervalFromScaled (5394664213681/10000000000000:ℚ) (4048523875570,4053907828432), powerIntervalFromScaled (685620465246316693/1000000000000000000:ℚ) (5752328329996,5757005310813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2301965011/2569747200:ℚ) (7884423869937,7893105013943)⟩,⟨powerIntervalFromScaled (3383794986057/10000000000000:ℚ) (2044194436178,2048969735966), powerIntervalFromScaled (507956820795416693/1000000000000000000:ℚ) (3706824719261,3712235318922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7614823949609,7624436260785), powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571)⟩,⟨powerIntervalFromScaled (189328106724427/800000000000000:ℚ) (1210655286177,1214418037696), powerIntervalFromScaled (105863915398046939/250000000000000000:ℚ) (2839423962822,2844682778803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5867735559342,5882235786319), powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744)⟩,⟨powerIntervalFromScaled (322042548870587/800000000000000:ℚ) (2636453629554,2641624462651), powerIntervalFromScaled (149541125154721939/250000000000000000:ℚ) (4709949814239,4715164571585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2301965011/2569747200:ℚ) (7884423869937,7893105013943), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9628033657546,9629723440019)⟩,⟨powerIntervalFromScaled (141880731008587/800000000000000:ℚ) (793329548887,796289757792), powerIntervalFromScaled (99123917389846939/250000000000000000:ℚ) (2578532504773,2583674090634)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082)⟩,⟨powerIntervalFromScaled (31522114583204837/250000000000000000:ℚ) (481265569519,483416336699), powerIntervalFromScaled (361337887072193399/1000000000000000000:ℚ) (2250566619456,2255505160487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9051382392449,9055559881764)⟩,⟨powerIntervalFromScaled (69648479366154837/250000000000000000:ℚ) (1537513366828,1541750335697), powerIntervalFromScaled (527848130418893399/1000000000000000000:ℚ) (3921420370616,3926819386397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9628033657546,9629723440019), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11552162037597,11559917350149)⟩,⟨powerIntervalFromScaled (7039542656529837/250000000000000000:ℚ) (53516810268,53929787903), powerIntervalFromScaled (301771979244693399/1000000000000000000:ℚ) (1728498880533,1732963910080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (1856537958138939/50000000000000000:ℚ) (80259000892,80830183419), powerIntervalFromScaled (323987759874218801/1000000000000000000:ℚ) (1918083406289,1922744044422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9051382392449,9055559881764), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930)⟩,⟨powerIntervalFromScaled (8547433794393939/50000000000000000:ℚ) (751725199944,754589906674), powerIntervalFromScaled (476634544300718801/1000000000000000000:ℚ) (3376792378596,3382184751966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11552162037597,11559917350149), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226556579785918801/1000000000000000000:ℚ) (1135687527764,1139324311775)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790)⟩,⟨powerIntervalFromScaled (32440623089736771/500000000000000000:ℚ) (181809460101,182883430705), powerIntervalFromScaled (115021712018070939/500000000000000000:ℚ) (1161387594480,1165068359302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930), powerIntervalFromScaled (371798021/342632960:ℚ) (11920035852554,11929777423415)⟩,⟨powerIntervalFromScaled (93519981608486771/500000000000000000:ℚ) (857628588523,860730128246), powerIntervalFromScaled (181575544854870939/500000000000000000:ℚ) (2267132055611,2272082457594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14789388777080,14816331686622)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50807731551863229/500000000000000000:ℚ) (350817006412,352548578393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209)⟩,⟨powerIntervalFromScaled (45593605119204567/1000000000000000000:ℚ) (108427219581,109150599404), powerIntervalFromScaled (22473798179848213/100000000000000000:ℚ) (1122356049051,1125969682678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11920035852554,11929777423415), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118)⟩,⟨powerIntervalFromScaled (154670224328304567/1000000000000000000:ℚ) (649212066290,651826550882), powerIntervalFromScaled (34620400086818213/100000000000000000:ℚ) (2113819669336,2118653322186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14789388777080,14816331686622), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15963849509261,15998617350292)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (146744132189095433/1000000000000000000:ℚ) (601055504522,603544417128)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298)⟩,⟨powerIntervalFromScaled (81299731581419603/1000000000000000000:ℚ) (253019396115,254390411330), powerIntervalFromScaled (178311847766483351/1000000000000000000:ℚ) (799635233177,802609631935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13510927762091,13529850878848)⟩,⟨powerIntervalFromScaled (183297577826419603/1000000000000000000:ℚ) (832604826689,835652238143), powerIntervalFromScaled (286731768598983351/1000000000000000000:ℚ) (1603758542094,1608078363666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15963849509261,15998617350292), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16569111391972,16608071811687)⟩,⟨powerIntervalFromScaled (12774829582116649/1000000000000000000:ℚ) (16810864692,16969446178), powerIntervalFromScaled (124524515457480397/1000000000000000000:ℚ) (472544995063,474669547085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083)⟩,⟨powerIntervalFromScaled (78405670506792139/1000000000000000000:ℚ) (239933276055,241252211619), powerIntervalFromScaled (44777398253369543/250000000000000000:ℚ) (804882091070,807868241119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13510927762091,13529850878848), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575)⟩,⟨powerIntervalFromScaled (172964121557592139/1000000000000000000:ℚ) (764745566011,767640516885), powerIntervalFromScaled (70118992384794543/250000000000000000:ℚ) (1552755015492,1557011412650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16569111391972,16608071811687), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17186436147516,17229779376878)⟩,⟨powerIntervalFromScaled (6335598362230457/250000000000000000:ℚ) (45861808614,46226200460), powerIntervalFromScaled (141284174472707861/1000000000000000000:ℚ) (568575547293,570976580561)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689)⟩,⟨powerIntervalFromScaled (3862137725963979/50000000000000000:ℚ) (234737399298,236035367500), powerIntervalFromScaled (90823868419147653/500000000000000000:ℚ) (821647997711,824671361939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14630926707368,14656846547691)⟩,⟨powerIntervalFromScaled (8199981150953979/50000000000000000:ℚ) (707381141539,710140316027), powerIntervalFromScaled (137802463916347653/500000000000000000:ℚ) (1513405613863,1517611398092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17186436147516,17229779376878), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17815854602283,17863773448713)⟩,⟨powerIntervalFromScaled (18271125564352347/500000000000000000:ℚ) (78402154003,78962838310), powerIntervalFromScaled (7834653354156021/50000000000000000:ℚ) (661689633839,664335779678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437)⟩,⟨powerIntervalFromScaled (77828236107436771/1000000000000000000:ℚ) (237348801190,238657328386), powerIntervalFromScaled (185941611329905457/1000000000000000000:ℚ) (850259999857,853345713913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14630926707368,14656846547691), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511)⟩,⟨powerIntervalFromScaled (156419799700036771/1000000000000000000:ℚ) (659999627972,662641505945), powerIntervalFromScaled (272132529201405457/1000000000000000000:ℚ) (1485551279686,1489720328545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17815854602283,17863773448713), powerIntervalFromScaled (100510561/75580800:ℚ) (18457397143707,18510086959955)⟩,⟨powerIntervalFromScaled (46360260290094543/1000000000000000000:ℚ) (111108834976,111846089266), powerIntervalFromScaled (170735209944363229/1000000000000000000:ℚ) (750350310130,753211803927)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16240991527088,16277666000148)⟩,⟨powerIntervalFromScaled (26428335417550147/250000000000000000:ℚ) (371737766925,373540798457), powerIntervalFromScaled (32762625665313321/200000000000000000:ℚ) (706202900060,708959215757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511), powerIntervalFromScaled (42013176373/34263296000:ℚ) (15502302786395,15533945564953)⟩,⟨powerIntervalFromScaled (45021346297425147/250000000000000000:ℚ) (811314774877,814315263376), powerIntervalFromScaled (48375853456413321/200000000000000000:ℚ) (1249972157375,1253798212518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18457397143707,18510086959955), powerIntervalFromScaled (137809757023/102789888000:ℚ) (18782724326268,18837873671826)⟩,⟨powerIntervalFromScaled (16595135790386679/200000000000000000:ℚ) (260697724341,262098829114), powerIntervalFromScaled (37576856374399853/250000000000000000:ℚ) (622559176553,625104838250)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16240991527088,16277666000148), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789)⟩,⟨powerIntervalFromScaled (26942244967941179/250000000000000000:ℚ) (382376219524,384214916715), powerIntervalFromScaled (10428606335348711/62500000000000000:ℚ) (725515743299,728318556293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42013176373/34263296000:ℚ) (15502302786395,15533945564953), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15798759646591,15832402415809)⟩,⟨powerIntervalFromScaled (44457502542441179/250000000000000000:ℚ) (796471416136,799438704462), powerIntervalFromScaled (15045410964679961/62500000000000000:ℚ) (1241254395198,1245066573100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (18782724326268,18837873671826), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19111093733651,19168752387538)⟩,⟨powerIntervalFromScaled (5457223659526289/62500000000000000:ℚ) (280915863216,282394626508), powerIntervalFromScaled (38951246750783821/250000000000000000:ℚ) (656202375722,658834640997)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16750259594550,16790495116345)⟩,⟨powerIntervalFromScaled (22054404135091293/200000000000000000:ℚ) (395458005264,397339962287), powerIntervalFromScaled (42587053270099137/250000000000000000:ℚ) (747859782115,750715446425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15798759646591,15832402415809), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16098222231725,16133911716135)⟩,⟨powerIntervalFromScaled (35186072139291293/200000000000000000:ℚ) (784036914381,786976077078), powerIntervalFromScaled (59982419050399137/250000000000000000:ℚ) (1235238814007,1239041363578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19111093733651,19168752387538), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19442509046687,19502727097716)⟩,⟨powerIntervalFromScaled (22825933126100863/250000000000000000:ℚ) (299912678703,301462448770), powerIntervalFromScaled (32190235492328707/200000000000000000:ℚ) (688200045287,690912317199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16750259594550,16790495116345), powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002)⟩,⟨powerIntervalFromScaled (113224359585089543/1000000000000000000:ℚ) (411066331132,412999069666), powerIntervalFromScaled (87143193905901/500000000000000:ℚ) (773326258271,776240961791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16098222231725,16133911716135), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415)⟩,⟨powerIntervalFromScaled (174388150043789543/1000000000000000000:ℚ) (773987890979,776904111725), powerIntervalFromScaled (119745062047151/500000000000000:ℚ) (1231924724053,1235721950796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19442509046687,19502727097716), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19776973921172,19839801766161)⟩,⟨powerIntervalFromScaled (47469278700949/500000000000000:ℚ) (317566401916,319180563922), powerIntervalFromScaled (165744253130810457/1000000000000000000:ℚ) (718433555935,721219406995)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17267946943146,17311876718340)⟩,⟨powerIntervalFromScaled (58313928951730087/500000000000000000:ℚ) (429296014636,431286958970), powerIntervalFromScaled (178673919020921939/1000000000000000000:ℚ) (802015265319,804995000856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16706180308904,16746104708072)⟩,⟨powerIntervalFromScaled (86602529465130087/500000000000000000:ℚ) (766306835379,769205390784), powerIntervalFromScaled (239409444312421939/1000000000000000000:ℚ) (1231316729983,1235112978790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19776973921172,19839801766161), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20114491988234,20179980330240)⟩,⟨powerIntervalFromScaled (98218499597278061/1000000000000000000:ℚ) (333768995015,335440979441), powerIntervalFromScaled (85091251643269913/500000000000000000:ℚ) (746794156649,749647322959)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17267946943146,17311876718340), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523)⟩,⟨powerIntervalFromScaled (30121085997529429/250000000000000000:ℚ) (450252865983,452309316017), powerIntervalFromScaled (183512470409453493/1000000000000000000:ℚ) (834035347187,837085882506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16706180308904,16746104708072), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17014683594915,17056796843947)⟩,⟨powerIntervalFromScaled (43095684186929429/250000000000000000:ℚ) (760982369542,763868612937), powerIntervalFromScaled (239689133833653493/1000000000000000000:ℚ) (1233424847136,1237224484881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20114491988234,20179980330240), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20455066854695,20523266701272)⟩,⟨powerIntervalFromScaled (101142034099346507/1000000000000000000:ℚ) (348424921510,350148207575), powerIntervalFromScaled (43566062246195571/250000000000000000:ℚ) (773182340919,776096714304)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17794071471559,17841830201486)⟩,⟨powerIntervalFromScaled (4991824577998783/40000000000000000:ℚ) (474053018341,476182120517), powerIntervalFromScaled (188803676980236351/1000000000000000000:ℚ) (869503073510,872629920434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17014683594915,17056796843947), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17326208194707,17370558318792)⟩,⟨powerIntervalFromScaled (6876912108774783/40000000000000000:ℚ) (758009479999,760888825192), powerIntervalFromScaled (240330662446536351/1000000000000000000:ℚ) (1238264593280,1242071991186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20455066854695,20523266701272), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20798702103419,20869664764904)⟩,⟨powerIntervalFromScaled (103707663531463649/1000000000000000000:ℚ) (361450187720,363218302979), powerIntervalFromScaled (7119513675673217/40000000000000000:ℚ) (797507324041,800476942524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17794071471559,17841830201486), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116)⟩,⟨powerIntervalFromScaled (129563435257756713/1000000000000000000:ℚ) (500822228090,503030944333), powerIntervalFromScaled (38909829208222873/200000000000000000:ℚ) (908542600628,911750983259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17326208194707,17370558318792), powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724)⟩,⟨powerIntervalFromScaled (171826846996956713/1000000000000000000:ℚ) (757389713998,760267618944), powerIntervalFromScaled (48267094745262873/200000000000000000:ℚ) (1245857055137,1249676570907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20798702103419,20869664764904), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21145401293658,21219178381471)⟩,⟨powerIntervalFromScaled (21182783428977127/200000000000000000:ℚ) (372771595020,374578111976), powerIntervalFromScaled (181351663177743287/1000000000000000000:ℚ) (819686612137,822705649034)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18328650865849,18380374733433)⟩,⟨powerIntervalFromScaled (134789542824227583/1000000000000000000:ℚ) (530695164665,532990239486), powerIntervalFromScaled (40150091631417021/200000000000000000:ℚ) (951285226384,954580048527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17958336616119,18007305844694)⟩,⟨powerIntervalFromScaled (172096431698127583/1000000000000000000:ℚ) (759131336813,762013287143), powerIntervalFromScaled (48540997192117021/200000000000000000:ℚ) (1256228929489,1260064889177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21145401293658,21219178381471), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21495167961387,21571811386362)⟩,⟨powerIntervalFromScaled (21551869976822979/200000000000000000:ℚ) (382326160094,384164690491), powerIntervalFromScaled (184354122468672417/1000000000000000000:ℚ) (839645648029,842708399884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18328650865849,18380374733433), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760)⟩,⟨powerIntervalFromScaled (140475645006238181/1000000000000000000:ℚ) (563814706683,566202632645), powerIntervalFromScaled (103704584026515527/500000000000000000:ℚ) (997868945833,1001254757726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17958336616119,18007305844694), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923)⟩,⟨powerIntervalFromScaled (172733091889938181/1000000000000000000:ℚ) (763249448069,766140940422), powerIntervalFromScaled (122220296513015527/500000000000000000:ℚ) (1269412538982,1273269218592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21495167961387,21571811386362), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21848005619633,21927567590364)⟩,⟨powerIntervalFromScaled (54621270750384473/500000000000000000:ℚ) (390060672568,391924859840), powerIntervalFromScaled (186993656854161819/1000000000000000000:ℚ) (857317522484,860418396016)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18871702604878,18927529259900)⟩,⟨powerIntervalFromScaled (4581981939543939/31250000000000000:ℚ) (600331257826,602818239603), powerIntervalFromScaled (21452680547248151/100000000000000000:ℚ) (1048438013918,1051918978376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18602595864219,18656380115343)⟩,⟨powerIntervalFromScaled (1357330754071141/7812500000000000:ℚ) (769766055801,772672580893), powerIntervalFromScaled (24654366522158151/100000000000000000:ℚ) (1285445823172,1289327429966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21848005619633,21927567590364), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22203917758797,22286450780009)⟩,⟨powerIntervalFromScaled (11036209571161849/100000000000000000:ℚ) (395931367991,397814878273), powerIntervalFromScaled (2957323905398343/15625000000000000:ℚ) (872642741900,875776240105)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18871702604878,18927529259900), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303)⟩,⟨powerIntervalFromScaled (76617263789636801/500000000000000000:ℚ) (640402092762,642994010021), powerIntervalFromScaled (222104875992107347/1000000000000000000:ℚ) (1103142520068,1106722378146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18602595864219,18656380115343), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020)⟩,⟨powerIntervalFromScaled (87556824653786801/500000000000000000:ℚ) (778710107889,781637133256), powerIntervalFromScaled (249015550058007347/1000000000000000000:ℚ) (1304372305672,1308282959176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22203917758797,22286450780009), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22562907846968,22648464717910)⟩,⟨powerIntervalFromScaled (111116639399792653/1000000000000000000:ℚ) (399903700512,401800212539), powerIntervalFromScaled (95588915490713199/500000000000000000:ℚ) (885569045509,888729753046)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19423243965520,19483312510231)⟩,⟨powerIntervalFromScaled (160310589307676639/1000000000000000000:ℚ) (684190740364,686893109719), powerIntervalFromScaled (46028972359797417/200000000000000000:ℚ) (1162137978619,1165820014911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020), powerIntervalFromScaled (371798021/274106368:ℚ) (19259015807423,19317813507570)⟩,⟨powerIntervalFromScaled (176860489573776639/1000000000000000000:ℚ) (790117481427,793070433784), powerIntervalFromScaled (50371514602317417/200000000000000000:ℚ) (1326241038659,1330184751357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22562907846968,22648464717910), powerIntervalFromScaled (151194485779/102789888000:ℚ) (22924979330233,23013613143084)⟩,⟨powerIntervalFromScaled (22300964370682583/200000000000000000:ℚ) (401952204400,403855398561), powerIntervalFromScaled (192719473977623361/1000000000000000000:ℚ) (896051266793,899233834734)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19423243965520,19483312510231), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917)⟩,⟨powerIntervalFromScaled (167853210016973383/1000000000000000000:ℚ) (731866408830,734684345109), powerIntervalFromScaled (238648222428342117/1000000000000000000:ℚ) (1225584937932,1229371945615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19259015807423,19317813507570), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565)⟩,⟨powerIntervalFromScaled (178980293052173383/1000000000000000000:ℚ) (804030931514,807015178669), powerIntervalFromScaled (255071038238042117/1000000000000000000:ℚ) (1351106526185,1355087183895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (22924979330233,23013613143084), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23290135632975,23381899771282)⟩,⟨powerIntervalFromScaled (111525314042957883/1000000000000000000:ℚ) (402060437422,403963984206), powerIntervalFromScaled (193892196919526617/1000000000000000000:ℚ) (904051235040,907250365085)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19983292027677,20047743002731)⟩,⟨powerIntervalFromScaled (87931984132277731/500000000000000000:ℚ) (783603455137,786541632178), powerIntervalFromScaled (61904098867135309/250000000000000000:ℚ) (1293648610284,1297542856011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19927625904115,19991637958929)⟩,⟨powerIntervalFromScaled (90737236322377731/500000000000000000:ℚ) (820500001748,823520834034), powerIntervalFromScaled (64664307313610309/250000000000000000:ℚ) (1379028628096,1383049970023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23290135632975,23381899771282), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23658380158172,23753328295297)⟩,⟨powerIntervalFromScaled (27794201982814691/250000000000000000:ℚ) (400221002294,402118550357), powerIntervalFromScaled (97347280496022269/500000000000000000:ℚ) (909537714078,912748142295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19983292027677,20047743002731), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (184344419148183421/1000000000000000000:ℚ) (839580899435,842643510614), powerIntervalFromScaled (128525398616262769/500000000000000000:ℚ) (1366498523737,1370501712475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19927625904115,19991637958929), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (184344419148183421/1000000000000000000:ℚ) (839580899435,842643510614), powerIntervalFromScaled (131308704794362769/500000000000000000:ℚ) (1410072446464,1414138044940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23658380158172,23753328295297), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (55229007908487231/500000000000000000:ℚ) (396435645353,398320809417), powerIntervalFromScaled (195125149846516579/1000000000000000000:ℚ) (912486376094,915702856263)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T16Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T16Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T16Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T16Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T16Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T16Pack4Fast.wy smallRowParametersB5T16Pack4Fast.wz smallRowParametersB5T16Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T17Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8122183273129/8000000000000:ℚ),(7821463273129/8000000000000:ℚ),(-613349/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451), powerIntervalFromScaled (1776981197/6424368000:ℚ) (622875475765,630932222132)⟩,⟨powerIntervalFromScaled (810513994241181199/1000000000000000000:ℚ) (7350612846053,7353938890717), powerIntervalFromScaled (48441605695291061/50000000000000000:ℚ) (9546682770371,9547333708978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442), powerIntervalFromScaled (232871063/642436800:ℚ) (1117006883237,1128399793969)⟩,⟨powerIntervalFromScaled (760767237057481199/1000000000000000000:ℚ) (6699155840290,6703101307581), powerIntervalFromScaled (46157979341326061/50000000000000000:ℚ) (8894600593585,8896132059220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994)⟩,⟨powerIntervalFromScaled (707378311854981199/1000000000000000000:ℚ) (6021744395767,6026235013472), powerIntervalFromScaled (44516935368956061/50000000000000000:ℚ) (8435145581745,8437255600460)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (622875475765,630932222132), powerIntervalFromScaled (1401204777/4282912000:ℚ) (895131642500,905189035922)⟩,⟨powerIntervalFromScaled (900285751408506601/1000000000000000000:ℚ) (8573574920505,8575514404669), powerIntervalFromScaled (38959091300859221/40000000000000000:ℚ) (9621055069466,9621601340878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1117006883237,1128399793969), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1372347353957,1385023911536)⟩,⟨powerIntervalFromScaled (852302263847106601/1000000000000000000:ℚ) (7912461593907,7915184979140), powerIntervalFromScaled (36982565670971221/40000000000000000:ℚ) (8914434766360,8915940458819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2025303541948,2040331883161)⟩,⟨powerIntervalFromScaled (786771466684606601/1000000000000000000:ℚ) (7037300402435,7040935422524), powerIntervalFromScaled (34856699929079221/40000000000000000:ℚ) (8173810116067,8176232944664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (895131642500,905189035922), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904)⟩,⟨powerIntervalFromScaled (113988306163570243/125000000000000000:ℚ) (8736198911979,8737933868194), powerIntervalFromScaled (245429232527245163/250000000000000000:ℚ) (9733274448401,9733661193846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1372347353957,1385023911536), powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697)⟩,⟨powerIntervalFromScaled (108525064128657743/125000000000000000:ℚ) (8129638207495,8132112707152), powerIntervalFromScaled (233498839740820163/250000000000000000:ℚ) (9047978582596,9049309064667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2025303541948,2040331883161), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663)⟩,⟨powerIntervalFromScaled (98648614116582743/125000000000000000:ℚ) (7069003117608,7072607790301), powerIntervalFromScaled (217174935041045163/250000000000000000:ℚ) (8136488033234,8138954543191)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984)⟩,⟨powerIntervalFromScaled (227230588587128061/250000000000000000:ℚ) (8694345956114,8696133977688), powerIntervalFromScaled (121908217857121099/125000000000000000:ℚ) (9639708150560,9640228038118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1968672570545,1983541108842)⟩,⟨powerIntervalFromScaled (218021958140678061/250000000000000000:ℚ) (8183023931375,8185435937675), powerIntervalFromScaled (116468712065508599/125000000000000000:ℚ) (9016123377539,9017495918214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405)⟩,⟨powerIntervalFromScaled (194559722401603061/250000000000000000:ℚ) (6925765459127,6929505572888), powerIntervalFromScaled (106619140353533599/125000000000000000:ℚ) (7921315890777,7924029298446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035)⟩,⟨powerIntervalFromScaled (445766246885029441/500000000000000000:ℚ) (8451721264009,8453811037407), powerIntervalFromScaled (763920796132453/800000000000000:ℚ) (9346233918450,9347162703604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1968672570545,1983541108842), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2310427825949,2326152991161)⟩,⟨powerIntervalFromScaled (432116352878729441/500000000000000000:ℚ) (8075261658528,8077799282316), powerIntervalFromScaled (734551588146293/800000000000000:ℚ) (8824528932828,8826150931083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154)⟩,⟨powerIntervalFromScaled (377086739829079441/500000000000000000:ℚ) (6614258181569,6618277704674), powerIntervalFromScaled (659616802380293/800000000000000:ℚ) (7537473183430,7540605564372)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (461940414563562769/500000000000000000:ℚ) (8904783736541,8906301977964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2310427825949,2326152991161), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (448323608702662769/500000000000000000:ℚ) (8522855833648,8524858183573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (393359093286412769/500000000000000000:ℚ) (7036602189532,7040237875628)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (51477517/75580800:ℚ) (4362397034202,4379183345083)⟩,⟨powerIntervalFromScaled (6897716654917/10000000000000:ℚ) (5803427764818,5808070796992), powerIntervalFromScaled (832301851113916693/1000000000000000000:ℚ) (7641914793238,7644935955868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (698613189/1070728000:ℚ) (3975982464751,3992996082933)⟩,⟨powerIntervalFromScaled (7283903917067/10000000000000:ℚ) (6285611880967,6289902802960), powerIntervalFromScaled (832301851113916693/1000000000000000000:ℚ) (7641914793238,7644935955868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5867735559342,5882235786319)⟩,⟨powerIntervalFromScaled (5394664213681/10000000000000:ℚ) (4048523875570,4053907828432), powerIntervalFromScaled (685620465246316693/1000000000000000000:ℚ) (5752328329996,5757005310813)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4362397034202,4379183345083), powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924)⟩,⟨powerIntervalFromScaled (440476020616187/800000000000000:ℚ) (4171470336077,4176834136430), powerIntervalFromScaled (187174588283221939/250000000000000000:ℚ) (6544025162133,6548104740575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3975982464751,3992996082933), powerIntervalFromScaled (232871063/321218400:ℚ) (4992069695119,5008151854695)⟩,⟨powerIntervalFromScaled (511606457834507/800000000000000:ℚ) (5194477375941,5199480262608), powerIntervalFromScaled (196834952519496939/250000000000000000:ℚ) (7044749666029,7048377574130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5867735559342,5882235786319), powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744)⟩,⟨powerIntervalFromScaled (322042548870587/800000000000000:ℚ) (2636453629554,2641624462651), powerIntervalFromScaled (149541125154721939/250000000000000000:ℚ) (4709949814239,4715164571585)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7649532023751,7659026894699)⟩,⟨powerIntervalFromScaled (104561804042779837/250000000000000000:ℚ) (2788402169925,2793640938655), powerIntervalFromScaled (676293854708293399/1000000000000000000:ℚ) (5638046709719,5642797193307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4992069695119,5008151854695), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6133224190180,6147121001294)⟩,⟨powerIntervalFromScaled (142359451377904837/250000000000000000:ℚ) (4382282682327,4387599618380), powerIntervalFromScaled (765368375487393399/1000000000000000000:ℚ) (6758600853838,6762493525918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9051382392449,9055559881764)⟩,⟨powerIntervalFromScaled (69648479366154837/250000000000000000:ℚ) (1537513366828,1541750335697), powerIntervalFromScaled (527848130418893399/1000000000000000000:ℚ) (3921420370616,3926819386397)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7649532023751,7659026894699), powerIntervalFromScaled (159992501/171316480:ℚ) (8626786446102,8632687948683)⟩,⟨powerIntervalFromScaled (19998525075628939/50000000000000000:ℚ) (2611708420902,2616866990282), powerIntervalFromScaled (138352817421000449/250000000000000000:ℚ) (4202768226001,4208126039612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6133224190180,6147121001294), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6751308836976,6763598912316)⟩,⟨powerIntervalFromScaled (29343970257463939/50000000000000000:ℚ) (4580334345209,4585593660204), powerIntervalFromScaled (176260513260275449/250000000000000000:ℚ) (5992628528554,5997140154222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9051382392449,9055559881764), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963548704258,9963717153741)⟩,⟨powerIntervalFromScaled (13343379050338939/50000000000000000:ℚ) (1443632548098,1447744859440), powerIntervalFromScaled (103306558203550449/250000000000000000:ℚ) (2739495685313,2744713949696)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8626786446102,8632687948683), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (87475908682938123/250000000000000000:ℚ) (2146997089375,2151857354608), powerIntervalFromScaled (519094138935418801/1000000000000000000:ℚ) (3826506564069,3831912889714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6751308836976,6763598912316), powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366)⟩,⟨powerIntervalFromScaled (143906459580763123/250000000000000000:ℚ) (4452230286063,4457528343867), powerIntervalFromScaled (706641899848018801/1000000000000000000:ℚ) (6012561950353,6017059215834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963548704258,9963717153741), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930)⟩,⟨powerIntervalFromScaled (56126020991663123/250000000000000000:ℚ) (1120645059657,1124255705293), powerIntervalFromScaled (385417913119818801/1000000000000000000:ℚ) (2473671808062,2478755546780)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10768192088088,10771899564549)⟩,⟨powerIntervalFromScaled (151413874551786771/500000000000000000:ℚ) (1737366040261,1741840875960), powerIntervalFromScaled (244127864498820939/500000000000000000:ℚ) (3498099519113,3503503869166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366), powerIntervalFromScaled (232871063/256974720:ℚ) (8083627042182,8091592754302)⟩,⟨powerIntervalFromScaled (285429215064136771/500000000000000000:ℚ) (4398309869411,4403622623803), powerIntervalFromScaled (357429183118420939/500000000000000000:ℚ) (6115266034610,6119687779992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930), powerIntervalFromScaled (371798021/342632960:ℚ) (11920035852554,11929777423415)⟩,⟨powerIntervalFromScaled (93519981608486771/500000000000000000:ℚ) (857628588523,860730128246), powerIntervalFromScaled (181575544854870939/500000000000000000:ℚ) (2267132055611,2272082457594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10768192088088,10771899564549), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182)⟩,⟨powerIntervalFromScaled (259036658221904567/1000000000000000000:ℚ) (1381993454923,1386019067618), powerIntervalFromScaled (46138837731478213/100000000000000000:ℚ) (3219723522520,3225090835424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8083627042182,8091592754302), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8798290168588,8803506643845)⟩,⟨powerIntervalFromScaled (572766938455604567/1000000000000000000:ℚ) (4419870471603,4425177465298), powerIntervalFromScaled (72984488190538213/100000000000000000:ℚ) (6304009762029,6308286145715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11920035852554,11929777423415), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118)⟩,⟨powerIntervalFromScaled (154670224328304567/1000000000000000000:ℚ) (649212066290,651826550882), powerIntervalFromScaled (34620400086818213/100000000000000000:ℚ) (2113819669336,2118653322186)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13157814183046,13174619829418)⟩,⟨powerIntervalFromScaled (218820682769419603/1000000000000000000:ℚ) (1079326217262,1082863523666), powerIntervalFromScaled (109616991165019543/250000000000000000:ℚ) (2988115237393,2993424873772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8798290168588,8803506643845), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9545563695158,9547619243404)⟩,⟨powerIntervalFromScaled (581520741370819603/1000000000000000000:ℚ) (4519190573210,4524469045920), powerIntervalFromScaled (187934932222369543/250000000000000000:ℚ) (6583009489475,6587055868855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575)⟩,⟨powerIntervalFromScaled (127553024053719603/1000000000000000000:ℚ) (489477770353,491653011404), powerIntervalFromScaled (83672598250819543/250000000000000000:ℚ) (2011625267618,2016372080645)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13157814183046,13174619829418), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13795351572508,13816011713433)⟩,⟨powerIntervalFromScaled (12404155322243979/50000000000000000:ℚ) (1297222550604,1301122279118), powerIntervalFromScaled (183159972659147653/500000000000000000:ℚ) (2296175162165,2301145930308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9545563695158,9547619243404), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931491334740,9931807420587)⟩,⟨powerIntervalFromScaled (31825176786473979/50000000000000000:ℚ) (5158760764800,5163781615524), powerIntervalFromScaled (363772497053547653/500000000000000000:ℚ) (6274926274055,6279225603699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14630926707368,14656846547691)⟩,⟨powerIntervalFromScaled (8199981150953979/50000000000000000:ℚ) (707381141539,710140316027), powerIntervalFromScaled (137802463916347653/500000000000000000:ℚ) (1513405613863,1517611398092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13795351572508,13816011713433), powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006)⟩,⟨powerIntervalFromScaled (232892956450536771/1000000000000000000:ℚ) (1182525384472,1186241694255), powerIntervalFromScaled (355690042687405457/1000000000000000000:ℚ) (2199215818394,2204116446392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931491334740,9931807420587), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10324113385399,10325645173516)⟩,⟨powerIntervalFromScaled (647708968699536771/1000000000000000000:ℚ) (5292363146868,5297314958958), powerIntervalFromScaled (742076066464205457/1000000000000000000:ℚ) (6459395525459,6463545997991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14630926707368,14656846547691), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511)⟩,⟨powerIntervalFromScaled (156419799700036771/1000000000000000000:ℚ) (659999627972,662641505945), powerIntervalFromScaled (272132529201405457/1000000000000000000:ℚ) (1485551279686,1489720328545)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15118961120404,15148057187957)⟩,⟨powerIntervalFromScaled (54668555722325147/250000000000000000:ℚ) (1078267969125,1081803366968), powerIntervalFromScaled (21628242197892461/62500000000000000:ℚ) (2112458957521,2117291502643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10324113385399,10325645173516), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10724559109097,10728048962589)⟩,⟨powerIntervalFromScaled (165168761356525147/250000000000000000:ℚ) (5448304183376,5453169155330), powerIntervalFromScaled (47409094720904961/62500000000000000:ℚ) (6670511766218,6674482397200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15798759646591,15832402415809)⟩,⟨powerIntervalFromScaled (37559925026025147/250000000000000000:ℚ) (622148236645,624692824235), powerIntervalFromScaled (16879505371104961/62500000000000000:ℚ) (1469100990992,1473247984475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15118961120404,15148057187957), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833)⟩,⟨powerIntervalFromScaled (41087846545331293/200000000000000000:ℚ) (984013909871,987373000905), powerIntervalFromScaled (168708117613201/500000000000000:ℚ) (2035674280128,2040442201948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10724559109097,10728048962589), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11133166231895,11138726099404)⟩,⟨powerIntervalFromScaled (135089784473911293/200000000000000000:ℚ) (5627729529307,5632486482192), powerIntervalFromScaled (388428218178551/500000000000000:ℚ) (6907747819696,6911504664219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15798759646591,15832402415809), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415)⟩,⟨powerIntervalFromScaled (29094751773691293/200000000000000000:ℚ) (593447325862,595915890700), powerIntervalFromScaled (134718191303851/500000000000000:ℚ) (1464037376495,1468177526619)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16507627621148,16546157360132)⟩,⟨powerIntervalFromScaled (96599896862130087/500000000000000000:ℚ) (899325136029,902514494430), powerIntervalFromScaled (329793473164753493/1000000000000000000:ℚ) (1968650376726,1973358412438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11133166231895,11138726099404), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11549956073648,11557699639070)⟩,⟨powerIntervalFromScaled (346022782915230087/500000000000000000:ℚ) (5831479219157,5836103333613), powerIntervalFromScaled (796990541534553493/1000000000000000000:ℚ) (7171622667221,7175127680641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17014683594915,17056796843947)⟩,⟨powerIntervalFromScaled (71067922671380087/500000000000000000:ℚ) (573604138086,576018952026), powerIntervalFromScaled (270237716516553493/1000000000000000000:ℚ) (1470421211565,1474569985071)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16507627621148,16546157360132), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325)⟩,⟨powerIntervalFromScaled (7278689418642783/40000000000000000:ℚ) (823766234248,826794264116), powerIntervalFromScaled (64638706216442873/200000000000000000:ℚ) (1911198328728,1915852362764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11549956073648,11557699639070), powerIntervalFromScaled (232871063/214145600:ℚ) (11974949643991,11984992305146)⟩,⟨powerIntervalFromScaled (28419176163358783/40000000000000000:ℚ) (6060461204531,6064923566814), powerIntervalFromScaled (163792137166442873/200000000000000000:ℚ) (7463117657005,7466327924952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17014683594915,17056796843947), powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724)⟩,⟨powerIntervalFromScaled (5609572265046783/40000000000000000:ℚ) (562425484507,564809574589), powerIntervalFromScaled (54497586741102873/200000000000000000:ℚ) (1488394654188,1492567487984)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17961751237408,18010745703844)⟩,⟨powerIntervalFromScaled (171752445783127583/1000000000000000000:ℚ) (756909276653,759786064617), powerIntervalFromScaled (158812986579115527/500000000000000000:ℚ) (1863155212968,1867762141488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11974949643991,11984992305146), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12408167652002,12420626499914)⟩,⟨powerIntervalFromScaled (730764366176127583/1000000000000000000:ℚ) (6315649143522,6319916288842), powerIntervalFromScaled (421389645119415527/500000000000000000:ℚ) (7783271137395,7786138439426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923)⟩,⟨powerIntervalFromScaled (139797005875227583/1000000000000000000:ℚ) (559828519070,562205424912), powerIntervalFromScaled (138099230558415527/500000000000000000:ℚ) (1518183138153,1522395146977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17961751237408,18010745703844), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191)⟩,⟨powerIntervalFromScaled (1270046119033641/7812500000000000:ℚ) (698339198547,701076359985), powerIntervalFromScaled (313100012739107347/1000000000000000000:ℚ) (1824387460020,1828955050730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12408167652002,12420626499914), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12849630515405,12864624314162)⟩,⟨powerIntervalFromScaled (23528559894975189/31250000000000000:ℚ) (6598079872854,6602113327322), powerIntervalFromScaled (868458371279707347/1000000000000000000:ℚ) (8133176015826,8135646390009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020)⟩,⟨powerIntervalFromScaled (4400667392293939/31250000000000000:ℚ) (565848794615,568242327945), powerIntervalFromScaled (281380335449807347/1000000000000000000:ℚ) (1560095908787,1564361584576)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19095533318072,19153072463109)⟩,⟨powerIntervalFromScaled (193334594019876639/1000000000000000000:ℚ) (900244618527,903435880902), powerIntervalFromScaled (54687576105797417/200000000000000000:ℚ) (1496003065017,1500185987421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12849630515405,12864624314162), powerIntervalFromScaled (232871063/205579776:ℚ) (13073460070919,13089766399092)⟩,⟨powerIntervalFromScaled (799665200421576639/1000000000000000000:ℚ) (7206911993868,7210382236190), powerIntervalFromScaled (171964582260577417/200000000000000000:ℚ) (8014964031803,8017571024655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020), powerIntervalFromScaled (371798021/274106368:ℚ) (19259015807423,19317813507570)⟩,⟨powerIntervalFromScaled (176860489573776639/1000000000000000000:ℚ) (790117481427,793070433784), powerIntervalFromScaled (50371514602317417/200000000000000000:ℚ) (1326241038659,1330184751357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19095533318072,19153072463109), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309)⟩,⟨powerIntervalFromScaled (190073646077773383/1000000000000000000:ℚ) (878085378346,881230367208), powerIntervalFromScaled (271419287173142117/1000000000000000000:ℚ) (1479850276363,1484011712229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13073460070919,13089766399092), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13299358369347,13317007536515)⟩,⟨powerIntervalFromScaled (812597026557173383/1000000000000000000:ℚ) (7378307153221,7381604931254), powerIntervalFromScaled (873626611888442117/1000000000000000000:ℚ) (8204187073476,8206574164489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19259015807423,19317813507570), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565)⟩,⟨powerIntervalFromScaled (178980293052173383/1000000000000000000:ℚ) (804030931514,807015178669), powerIntervalFromScaled (255071038238042117/1000000000000000000:ℚ) (1351106526185,1355087183895)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19872042830154,19935617346881)⟩,⟨powerIntervalFromScaled (93538266924777731/500000000000000000:ℚ) (857874279470,860976345258), powerIntervalFromScaled (67416220642410309/250000000000000000:ℚ) (1465856825063,1469999437092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13299358369347,13317007536515), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13527327884805,13546350404256)⟩,⟨powerIntervalFromScaled (413001614056027731/500000000000000000:ℚ) (7557333757263,7560445151683), powerIntervalFromScaled (221975229607885309/250000000000000000:ℚ) (8401329073442,8403480246808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19927625904115,19991637958929)⟩,⟨powerIntervalFromScaled (90737236322377731/500000000000000000:ℚ) (820500001748,823520834034), powerIntervalFromScaled (64664307313610309/250000000000000000:ℚ) (1379028628096,1383049970023)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19872042830154,19935617346881), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (184344419148183421/1000000000000000000:ℚ) (839580899435,842643510614), powerIntervalFromScaled (134087858492412769/500000000000000000:ℚ) (1454012137983,1458138663108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13527327884805,13546350404256), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (839885322445983421/1000000000000000000:ℚ) (7744145004339,7747055273749), powerIntervalFromScaled (451323605759862769/500000000000000000:ℚ) (8606543405838,8608441789564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19927625904115,19991637958929), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (184344419148183421/1000000000000000000:ℚ) (839580899435,842643510614), powerIntervalFromScaled (131308704794362769/500000000000000000:ℚ) (1410072446464,1414138044940)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T17Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T17Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (416966512945863229/500000000000000000:ℚ) (7663867685628,7666865203448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969)⟩,⟨powerIntervalFromScaled (550239487257481199/1000000000000000000:ℚ) (4167524396865,4172888927567), powerIntervalFromScaled (37480646138501061/50000000000000000:ℚ) (6555740377744,6559810015257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442), powerIntervalFromScaled (232871063/642436800:ℚ) (1117006883237,1128399793969)⟩,⟨powerIntervalFromScaled (760767237057481199/1000000000000000000:ℚ) (6699155840290,6703101307581), powerIntervalFromScaled (46157979341326061/50000000000000000:ℚ) (8894600593585,8896132059220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994)⟩,⟨powerIntervalFromScaled (707378311854981199/1000000000000000000:ℚ) (6021744395767,6026235013472), powerIntervalFromScaled (44516935368956061/50000000000000000:ℚ) (8435145581745,8437255600460)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (576184297876706601/1000000000000000000:ℚ) (4458560219120,4463856488475), powerIntervalFromScaled (187388979743945163/250000000000000000:ℚ) (6555009991041,6559080249221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1117006883237,1128399793969), powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697)⟩,⟨powerIntervalFromScaled (823809959131006601/1000000000000000000:ℚ) (7527951682560,7531094097567), powerIntervalFromScaled (239882351508820163/250000000000000000:ℚ) (9412680270527,9413517645477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663)⟩,⟨powerIntervalFromScaled (744798359034406601/1000000000000000000:ℚ) (6494142776935,6498264337577), powerIntervalFromScaled (226595690621995163/250000000000000000:ℚ) (8658777605792,8660610492073)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559)⟩,⟨powerIntervalFromScaled (151406380822753061/250000000000000000:ℚ) (4796271769871,4801453936044), powerIntervalFromScaled (85554246689896099/125000000000000000:ℚ) (5737749528212,5742436072681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1968672570545,1983541108842)⟩,⟨powerIntervalFromScaled (218021958140678061/250000000000000000:ℚ) (8183023931375,8185435937675), powerIntervalFromScaled (116468712065508599/125000000000000000:ℚ) (9016123377539,9017495918214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405)⟩,⟨powerIntervalFromScaled (194559722401603061/250000000000000000:ℚ) (6925765459127,6929505572888), powerIntervalFromScaled (106619140353533599/125000000000000000:ℚ) (7921315890777,7924029298446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559), powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953)⟩,⟨powerIntervalFromScaled (289378007189129441/500000000000000000:ℚ) (4487746489758,4493034342364), powerIntervalFromScaled (521514929612773/800000000000000:ℚ) (5342534607574,5347459207301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1968672570545,1983541108842), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2310427825949,2326152991161)⟩,⟨powerIntervalFromScaled (432116352878729441/500000000000000000:ℚ) (8075261658528,8077799282316), powerIntervalFromScaled (734551588146293/800000000000000:ℚ) (8824528932828,8826150931083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154)⟩,⟨powerIntervalFromScaled (377086739829079441/500000000000000000:ℚ) (6614258181569,6618277704674), powerIntervalFromScaled (659616802380293/800000000000000:ℚ) (7537473183430,7540605564372)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (305590116537762769/500000000000000000:ℚ) (4860860527931,4866016813231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2310427825949,2326152991161), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (448323608702662769/500000000000000000:ℚ) (8522855833648,8524858183573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (393359093286412769/500000000000000000:ℚ) (7036602189532,7040237875628)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7614823949609,7624436260785)⟩,⟨powerIntervalFromScaled (730492747843/2000000000000:ℚ) (2286322553737,2291286473744), powerIntervalFromScaled (507956820795416693/1000000000000000000:ℚ) (3706824719261,3712235318922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (698613189/1070728000:ℚ) (3975982464751,3992996082933)⟩,⟨powerIntervalFromScaled (7283903917067/10000000000000:ℚ) (6285611880967,6289902802960), powerIntervalFromScaled (832301851113916693/1000000000000000000:ℚ) (7641914793238,7644935955868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5867735559342,5882235786319)⟩,⟨powerIntervalFromScaled (5394664213681/10000000000000:ℚ) (4048523875570,4053907828432), powerIntervalFromScaled (685620465246316693/1000000000000000000:ℚ) (5752328329996,5757005310813)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7614823949609,7624436260785), powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571)⟩,⟨powerIntervalFromScaled (189328106724427/800000000000000:ℚ) (1210655286177,1214418037696), powerIntervalFromScaled (105863915398046939/250000000000000000:ℚ) (2839423962822,2844682778803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3975982464751,3992996082933), powerIntervalFromScaled (232871063/321218400:ℚ) (4992069695119,5008151854695)⟩,⟨powerIntervalFromScaled (511606457834507/800000000000000:ℚ) (5194477375941,5199480262608), powerIntervalFromScaled (196834952519496939/250000000000000000:ℚ) (7044749666029,7048377574130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5867735559342,5882235786319), powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744)⟩,⟨powerIntervalFromScaled (322042548870587/800000000000000:ℚ) (2636453629554,2641624462651), powerIntervalFromScaled (149541125154721939/250000000000000000:ℚ) (4709949814239,4715164571585)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082)⟩,⟨powerIntervalFromScaled (31522114583204837/250000000000000000:ℚ) (481265569519,483416336699), powerIntervalFromScaled (361337887072193399/1000000000000000000:ℚ) (2250566619456,2255505160487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4992069695119,5008151854695), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6133224190180,6147121001294)⟩,⟨powerIntervalFromScaled (142359451377904837/250000000000000000:ℚ) (4382282682327,4387599618380), powerIntervalFromScaled (765368375487393399/1000000000000000000:ℚ) (6758600853838,6762493525918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9051382392449,9055559881764)⟩,⟨powerIntervalFromScaled (69648479366154837/250000000000000000:ℚ) (1537513366828,1541750335697), powerIntervalFromScaled (527848130418893399/1000000000000000000:ℚ) (3921420370616,3926819386397)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950)⟩,⟨powerIntervalFromScaled (6140823319293939/50000000000000000:ℚ) (463078924059,465174751178), powerIntervalFromScaled (65144862096925449/250000000000000000:ℚ) (1394069485290,1398112396731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6133224190180,6147121001294), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6751308836976,6763598912316)⟩,⟨powerIntervalFromScaled (29343970257463939/50000000000000000:ℚ) (4580334345209,4585593660204), powerIntervalFromScaled (176260513260275449/250000000000000000:ℚ) (5992628528554,5997140154222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9051382392449,9055559881764), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963548704258,9963717153741)⟩,⟨powerIntervalFromScaled (13343379050338939/50000000000000000:ℚ) (1443632548098,1447744859440), powerIntervalFromScaled (103306558203550449/250000000000000000:ℚ) (2739495685313,2744713949696)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (22671541810388123/250000000000000000:ℚ) (296945274268,298484072630), powerIntervalFromScaled (242043495033518801/1000000000000000000:ℚ) (1251215780807,1255043808285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6751308836976,6763598912316), powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366)⟩,⟨powerIntervalFromScaled (143906459580763123/250000000000000000:ℚ) (4452230286063,4457528343867), powerIntervalFromScaled (706641899848018801/1000000000000000000:ℚ) (6012561950353,6017059215834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963548704258,9963717153741), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930)⟩,⟨powerIntervalFromScaled (56126020991663123/250000000000000000:ℚ) (1120645059657,1124255705293), powerIntervalFromScaled (385417913119818801/1000000000000000000:ℚ) (2473671808062,2478755546780)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790)⟩,⟨powerIntervalFromScaled (32440623089736771/500000000000000000:ℚ) (181809460101,182883430705), powerIntervalFromScaled (115021712018070939/500000000000000000:ℚ) (1161387594480,1165068359302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366), powerIntervalFromScaled (232871063/256974720:ℚ) (8083627042182,8091592754302)⟩,⟨powerIntervalFromScaled (285429215064136771/500000000000000000:ℚ) (4398309869411,4403622623803), powerIntervalFromScaled (357429183118420939/500000000000000000:ℚ) (6115266034610,6119687779992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930), powerIntervalFromScaled (371798021/342632960:ℚ) (11920035852554,11929777423415)⟩,⟨powerIntervalFromScaled (93519981608486771/500000000000000000:ℚ) (857628588523,860730128246), powerIntervalFromScaled (181575544854870939/500000000000000000:ℚ) (2267132055611,2272082457594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209)⟩,⟨powerIntervalFromScaled (45593605119204567/1000000000000000000:ℚ) (108427219581,109150599404), powerIntervalFromScaled (22473798179848213/100000000000000000:ℚ) (1122356049051,1125969682678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8083627042182,8091592754302), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8798290168588,8803506643845)⟩,⟨powerIntervalFromScaled (572766938455604567/1000000000000000000:ℚ) (4419870471603,4425177465298), powerIntervalFromScaled (72984488190538213/100000000000000000:ℚ) (6304009762029,6308286145715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11920035852554,11929777423415), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118)⟩,⟨powerIntervalFromScaled (154670224328304567/1000000000000000000:ℚ) (649212066290,651826550882), powerIntervalFromScaled (34620400086818213/100000000000000000:ℚ) (2113819669336,2118653322186)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298)⟩,⟨powerIntervalFromScaled (81299731581419603/1000000000000000000:ℚ) (253019396115,254390411330), powerIntervalFromScaled (178311847766483351/1000000000000000000:ℚ) (799635233177,802609631935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8798290168588,8803506643845), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9167838138060,9171526540351)⟩,⟨powerIntervalFromScaled (619130011676119603/1000000000000000000:ℚ) (4953774215974,4958891063257), powerIntervalFromScaled (703781104485183351/1000000000000000000:ℚ) (5976932453399,5981455318125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13510927762091,13529850878848)⟩,⟨powerIntervalFromScaled (183297577826419603/1000000000000000000:ℚ) (832604826689,835652238143), powerIntervalFromScaled (286731768598983351/1000000000000000000:ℚ) (1603758542094,1608078363666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083)⟩,⟨powerIntervalFromScaled (78405670506792139/1000000000000000000:ℚ) (239933276055,241252211619), powerIntervalFromScaled (44777398253369543/250000000000000000:ℚ) (804882091070,807868241119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9167838138060,9171526540351), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9545563695158,9547619243404)⟩,⟨powerIntervalFromScaled (626931838874692139/1000000000000000000:ℚ) (5045499863568,5050575265487), powerIntervalFromScaled (178696232985569543/250000000000000000:ℚ) (6114345678296,6118768111744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13510927762091,13529850878848), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575)⟩,⟨powerIntervalFromScaled (172964121557592139/1000000000000000000:ℚ) (764745566011,767640516885), powerIntervalFromScaled (70118992384794543/250000000000000000:ℚ) (1552755015492,1557011412650)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689)⟩,⟨powerIntervalFromScaled (3862137725963979/50000000000000000:ℚ) (234737399298,236035367500), powerIntervalFromScaled (90823868419147653/500000000000000000:ℚ) (821647997711,824671361939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9545563695158,9547619243404), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931491334740,9931807420587)⟩,⟨powerIntervalFromScaled (31825176786473979/50000000000000000:ℚ) (5158760764800,5163781615524), powerIntervalFromScaled (363772497053547653/500000000000000000:ℚ) (6274926274055,6279225603699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14630926707368,14656846547691)⟩,⟨powerIntervalFromScaled (8199981150953979/50000000000000000:ℚ) (707381141539,710140316027), powerIntervalFromScaled (137802463916347653/500000000000000000:ℚ) (1513405613863,1517611398092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437)⟩,⟨powerIntervalFromScaled (77828236107436771/1000000000000000000:ℚ) (237348801190,238657328386), powerIntervalFromScaled (185941611329905457/1000000000000000000:ℚ) (850259999857,853345713913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931491334740,9931807420587), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10324113385399,10325645173516)⟩,⟨powerIntervalFromScaled (647708968699536771/1000000000000000000:ℚ) (5292363146868,5297314958958), powerIntervalFromScaled (742076066464205457/1000000000000000000:ℚ) (6459395525459,6463545997991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14630926707368,14656846547691), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511)⟩,⟨powerIntervalFromScaled (156419799700036771/1000000000000000000:ℚ) (659999627972,662641505945), powerIntervalFromScaled (272132529201405457/1000000000000000000:ℚ) (1485551279686,1489720328545)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789)⟩,⟨powerIntervalFromScaled (20044667451525147/250000000000000000:ℚ) (247924117288,249274976154), powerIntervalFromScaled (12000371686386211/62500000000000000:ℚ) (891194856043,894367318645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10324113385399,10325645173516), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10724559109097,10728048962589)⟩,⟨powerIntervalFromScaled (165168761356525147/250000000000000000:ℚ) (5448304183376,5453169155330), powerIntervalFromScaled (47409094720904961/62500000000000000:ℚ) (6670511766218,6674482397200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15798759646591,15832402415809)⟩,⟨powerIntervalFromScaled (37559925026025147/250000000000000000:ℚ) (622148236645,624692824235), powerIntervalFromScaled (16879505371104961/62500000000000000:ℚ) (1469100990992,1473247984475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789), powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002)⟩,⟨powerIntervalFromScaled (16861993681951293/200000000000000000:ℚ) (266862610237,268287631746), powerIntervalFromScaled (99927459743251/500000000000000:ℚ) (945074255391,948356695640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10724559109097,10728048962589), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11133166231895,11138726099404)⟩,⟨powerIntervalFromScaled (135089784473911293/200000000000000000:ℚ) (5627729529307,5632486482192), powerIntervalFromScaled (388428218178551/500000000000000:ℚ) (6907747819696,6911504664219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15798759646591,15832402415809), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415)⟩,⟨powerIntervalFromScaled (29094751773691293/200000000000000000:ℚ) (593447325862,595915890700), powerIntervalFromScaled (134718191303851/500000000000000:ℚ) (1464037376495,1468177526619)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523)⟩,⟨powerIntervalFromScaled (45118726292580087/500000000000000000:ℚ) (294795082233,296325903150), powerIntervalFromScaled (209502191225053493/1000000000000000000:ℚ) (1012656892570,1016070912094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11133166231895,11138726099404), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11549956073648,11557699639070)⟩,⟨powerIntervalFromScaled (346022782915230087/500000000000000000:ℚ) (5831479219157,5836103333613), powerIntervalFromScaled (796990541534553493/1000000000000000000:ℚ) (7171622667221,7175127680641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17014683594915,17056796843947)⟩,⟨powerIntervalFromScaled (71067922671380087/500000000000000000:ℚ) (573604138086,576018952026), powerIntervalFromScaled (270237716516553493/1000000000000000000:ℚ) (1470421211565,1474569985071)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17794071471559,17841830201486)⟩,⟨powerIntervalFromScaled (4991824577998783/40000000000000000:ℚ) (474053018341,476182120517), powerIntervalFromScaled (188803676980236351/1000000000000000000:ℚ) (869503073510,872629920434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11549956073648,11557699639070), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11761426091494,11770304673751)⟩,⟨powerIntervalFromScaled (29277926688938783/40000000000000000:ℚ) (6330644437417,6334899634301), powerIntervalFromScaled (786803414573236351/1000000000000000000:ℚ) (7037719076295,7041353696973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17014683594915,17056796843947), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17326208194707,17370558318792)⟩,⟨powerIntervalFromScaled (6876912108774783/40000000000000000:ℚ) (758009479999,760888825192), powerIntervalFromScaled (240330662446536351/1000000000000000000:ℚ) (1238264593280,1242071991186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17794071471559,17841830201486), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116)⟩,⟨powerIntervalFromScaled (129563435257756713/1000000000000000000:ℚ) (500822228090,503030944333), powerIntervalFromScaled (38909829208222873/200000000000000000:ℚ) (908542600628,911750983259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11761426091494,11770304673751), powerIntervalFromScaled (232871063/214145600:ℚ) (11974949643991,11984992305146)⟩,⟨powerIntervalFromScaled (742066944454756713/1000000000000000000:ℚ) (6459279191951,6463429760820), powerIntervalFromScaled (159562736809522873/200000000000000000:ℚ) (7182477313390,7185971658659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17326208194707,17370558318792), powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724)⟩,⟨powerIntervalFromScaled (171826846996956713/1000000000000000000:ℚ) (757389713998,760267618944), powerIntervalFromScaled (48267094745262873/200000000000000000:ℚ) (1245857055137,1249676570907)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18328650865849,18380374733433)⟩,⟨powerIntervalFromScaled (134789542824227583/1000000000000000000:ℚ) (530695164665,532990239486), powerIntervalFromScaled (40150091631417021/200000000000000000:ℚ) (951285226384,954580048527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11974949643991,11984992305146), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12190529310456,12201765323581)⟩,⟨powerIntervalFromScaled (752650483809427583/1000000000000000000:ℚ) (6594697831658,6598734191091), powerIntervalFromScaled (161857163016517021/200000000000000000:ℚ) (7334299474185,7337642097688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17958336616119,18007305844694)⟩,⟨powerIntervalFromScaled (172096431698127583/1000000000000000000:ℚ) (759131336813,762013287143), powerIntervalFromScaled (48540997192117021/200000000000000000:ℚ) (1256228929489,1260064889177)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18328650865849,18380374733433), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760)⟩,⟨powerIntervalFromScaled (140475645006238181/1000000000000000000:ℚ) (563814706683,566202632645), powerIntervalFromScaled (103704584026515527/500000000000000000:ℚ) (997868945833,1001254757726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12190529310456,12201765323581), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12408167652002,12420626499914)⟩,⟨powerIntervalFromScaled (763700452190838181/1000000000000000000:ℚ) (6737032638455,6740944555130), powerIntervalFromScaled (410610661796165527/500000000000000000:ℚ) (7493319877479,7496498639327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17958336616119,18007305844694), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923)⟩,⟨powerIntervalFromScaled (172733091889938181/1000000000000000000:ℚ) (763249448069,766140940422), powerIntervalFromScaled (122220296513015527/500000000000000000:ℚ) (1269412538982,1273269218592)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18871702604878,18927529259900)⟩,⟨powerIntervalFromScaled (4581981939543939/31250000000000000:ℚ) (600331257826,602818239603), powerIntervalFromScaled (21452680547248151/100000000000000000:ℚ) (1048438013918,1051918978376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12408167652002,12420626499914), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12627867211810,12641578585838)⟩,⟨powerIntervalFromScaled (24225577795987689/31250000000000000:ℚ) (6886419603539,6890196163743), powerIntervalFromScaled (83362170105148151/100000000000000000:ℚ) (7659676228933,7662678268385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18602595864219,18656380115343)⟩,⟨powerIntervalFromScaled (1357330754071141/7812500000000000:ℚ) (769766055801,772672580893), powerIntervalFromScaled (24654366522158151/100000000000000000:ℚ) (1285445823172,1289327429966)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18871702604878,18927529259900), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303)⟩,⟨powerIntervalFromScaled (76617263789636801/500000000000000000:ℚ) (640402092762,642994010021), powerIntervalFromScaled (222104875992107347/1000000000000000000:ℚ) (1103142520068,1106722378146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12627867211810,12641578585838), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12849630515405,12864624314162)⟩,⟨powerIntervalFromScaled (393603104696686801/500000000000000000:ℚ) (7042998340040,7046627921214), powerIntervalFromScaled (846488415298907347/1000000000000000000:ℚ) (7833509537660,7836321245873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18602595864219,18656380115343), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020)⟩,⟨powerIntervalFromScaled (87556824653786801/500000000000000000:ℚ) (778710107889,781637133256), powerIntervalFromScaled (249015550058007347/1000000000000000000:ℚ) (1304372305672,1308282959176)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19423243965520,19483312510231)⟩,⟨powerIntervalFromScaled (160310589307676639/1000000000000000000:ℚ) (684190740364,686893109719), powerIntervalFromScaled (46028972359797417/200000000000000000:ℚ) (1162137978619,1165820014911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12849630515405,12864624314162), powerIntervalFromScaled (232871063/205579776:ℚ) (13073460070919,13089766399092)⟩,⟨powerIntervalFromScaled (799665200421576639/1000000000000000000:ℚ) (7206911993868,7210382236190), powerIntervalFromScaled (171964582260577417/200000000000000000:ℚ) (8014964031803,8017571024655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020), powerIntervalFromScaled (371798021/274106368:ℚ) (19259015807423,19317813507570)⟩,⟨powerIntervalFromScaled (176860489573776639/1000000000000000000:ℚ) (790117481427,793070433784), powerIntervalFromScaled (50371514602317417/200000000000000000:ℚ) (1326241038659,1330184751357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19423243965520,19483312510231), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917)⟩,⟨powerIntervalFromScaled (167853210016973383/1000000000000000000:ℚ) (731866408830,734684345109), powerIntervalFromScaled (238648222428342117/1000000000000000000:ℚ) (1225584937932,1229371945615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13073460070919,13089766399092), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13299358369347,13317007536515)⟩,⟨powerIntervalFromScaled (812597026557173383/1000000000000000000:ℚ) (7378307153221,7381604931254), powerIntervalFromScaled (873626611888442117/1000000000000000000:ℚ) (8204187073476,8206574164489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19259015807423,19317813507570), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565)⟩,⟨powerIntervalFromScaled (178980293052173383/1000000000000000000:ℚ) (804030931514,807015178669), powerIntervalFromScaled (255071038238042117/1000000000000000000:ℚ) (1351106526185,1355087183895)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19983292027677,20047743002731)⟩,⟨powerIntervalFromScaled (87931984132277731/500000000000000000:ℚ) (783603455137,786541632178), powerIntervalFromScaled (61904098867135309/250000000000000000:ℚ) (1293648610284,1297542856011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13299358369347,13317007536515), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13527327884805,13546350404256)⟩,⟨powerIntervalFromScaled (413001614056027731/500000000000000000:ℚ) (7557333757263,7560445151683), powerIntervalFromScaled (221975229607885309/250000000000000000:ℚ) (8401329073442,8403480246808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19927625904115,19991637958929)⟩,⟨powerIntervalFromScaled (90737236322377731/500000000000000000:ℚ) (820500001748,823520834034), powerIntervalFromScaled (64664307313610309/250000000000000000:ℚ) (1379028628096,1383049970023)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19983292027677,20047743002731), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (184344419148183421/1000000000000000000:ℚ) (839580899435,842643510614), powerIntervalFromScaled (128525398616262769/500000000000000000:ℚ) (1366498523737,1370501712475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13527327884805,13546350404256), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (839885322445983421/1000000000000000000:ℚ) (7744145004339,7747055273749), powerIntervalFromScaled (451323605759862769/500000000000000000:ℚ) (8606543405838,8608441789564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19927625904115,19991637958929), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (184344419148183421/1000000000000000000:ℚ) (839580899435,842643510614), powerIntervalFromScaled (131308704794362769/500000000000000000:ℚ) (1410072446464,1414138044940)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T17Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T17Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T17Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T17Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T17Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T17Pack4Fast.wy smallRowParametersB5T17Pack4Fast.wz smallRowParametersB5T17Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T18Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7558334273129/8000000000000:ℚ),(5520462273129/8000000000000:ℚ),(-110579/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126)⟩,⟨powerIntervalFromScaled (770130052641781199/1000000000000000000:ℚ) (6820295223678,6824132291018), powerIntervalFromScaled (47462294894231061/50000000000000000:ℚ) (9265251396832,9266290651644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451), powerIntervalFromScaled (1776981197/6424368000:ℚ) (622875475765,630932222132)⟩,⟨powerIntervalFromScaled (810513994241181199/1000000000000000000:ℚ) (7350612846053,7353938890717), powerIntervalFromScaled (48441605695291061/50000000000000000:ℚ) (9546682770371,9547333708978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927)⟩,⟨powerIntervalFromScaled (642818956161681199/1000000000000000000:ℚ) (5233926191529,5238908817811), powerIntervalFromScaled (42529267669256061/50000000000000000:ℚ) (7889119804990,7891869423421)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1216083591857,1228003795647)⟩,⟨powerIntervalFromScaled (868004275436006601/1000000000000000000:ℚ) (8126946160400,8129423797767), powerIntervalFromScaled (912974489307519341/1000000000000000000:ℚ) (8751194036922,8752909909131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (622875475765,630932222132), powerIntervalFromScaled (310303069/1027898880:ℚ) (752393551362,761459322089)⟩,⟨powerIntervalFromScaled (914658722791806601/1000000000000000000:ℚ) (8774857008438,8776542688549), powerIntervalFromScaled (953078086402919341/1000000000000000000:ℚ) (9320104941152,9321069482267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369)⟩,⟨powerIntervalFromScaled (734491612163806601/1000000000000000000:ℚ) (6362900594860,6367129913017), powerIntervalFromScaled (786145946154019341/1000000000000000000:ℚ) (7029104612213,7032747443638)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1216083591857,1228003795647), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029)⟩,⟨powerIntervalFromScaled (870257347820631053/1000000000000000000:ℚ) (8157871517139,8160313030772), powerIntervalFromScaled (36586258836491221/40000000000000000:ℚ) (8774825356671,8776511077230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (752393551362,761459322089), powerIntervalFromScaled (1401204777/4282912000:ℚ) (895131642500,905189035922)⟩,⟨powerIntervalFromScaled (923640858231331053/1000000000000000000:ℚ) (8901395202506,8902917846305), powerIntervalFromScaled (38441018998471221/40000000000000000:ℚ) (9434190057855,9434997694068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900)⟩,⟨powerIntervalFromScaled (730884932533531053/1000000000000000000:ℚ) (6317175849936,6321441781146), powerIntervalFromScaled (31262784208907221/40000000000000000:ℚ) (6969236116674,6972935581588)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1537879733794,1551267243712)⟩,⟨powerIntervalFromScaled (110008560565970243/125000000000000000:ℚ) (8292971552605,8295253247041), powerIntervalFromScaled (451621237400405563/500000000000000000:ℚ) (8614860248745,8616748234900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (895131642500,905189035922), powerIntervalFromScaled (17464109261/51394944000:ℚ) (971512185010,982055408086)⟩,⟨powerIntervalFromScaled (117123708511295243/125000000000000000:ℚ) (9090508942860,9091783015356), powerIntervalFromScaled (478170006158505563/500000000000000000:ℚ) (9366876713472,9367777174357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2956251409953,2972977597680)⟩,⟨powerIntervalFromScaled (92237181141370243/125000000000000000:ℚ) (6406175082972,6410369305557), powerIntervalFromScaled (382117683350705563/500000000000000000:ℚ) (6743947329879,6747853087834)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1537879733794,1551267243712), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468)⟩,⟨powerIntervalFromScaled (878050183085804743/1000000000000000000:ℚ) (8265121882871,8267436788721), powerIntervalFromScaled (450542780396137381/500000000000000000:ℚ) (8584736608102,8586662198255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17464109261/51394944000:ℚ) (971512185010,982055408086), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1051261113536,1062281743294)⟩,⟨powerIntervalFromScaled (938625080303204743/1000000000000000000:ℚ) (9113764616194,9115007720240), powerIntervalFromScaled (478861157835337381/500000000000000000:ℚ) (9386719554612,9387592725915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2956251409953,2972977597680), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356)⟩,⟨powerIntervalFromScaled (733169569397004743/1000000000000000000:ℚ) (6346127855132,6350370659903), powerIntervalFromScaled (379624196588187381/500000000000000000:ℚ) (6679569569685,6683532262917)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (17/64:ℚ) (570717154093,578333349968)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1775073803956,1789337504264)⟩,⟨powerIntervalFromScaled (7000081722025487/8000000000000000:ℚ) (8223230859149,8225595461476), powerIntervalFromScaled (897911417548086483/1000000000000000000:ℚ) (8540467230645,8542447801511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1051261113536,1062281743294), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1134398173748,1145886503490)⟩,⟨powerIntervalFromScaled (7514842522644687/8000000000000000:ℚ) (9124154697965,9125383937881), powerIntervalFromScaled (958204685896486483/1000000000000000000:ℚ) (9393647072961,9394510702439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3247384463881,3264338044847)⟩,⟨powerIntervalFromScaled (5820081289559087/8000000000000000:ℚ) (6274486118878,6278785794273), powerIntervalFromScaled (753332540307186483/1000000000000000000:ℚ) (6603455439655,6607484271604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (570717154093,578333349968), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1775073803956,1789337504264), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298)⟩,⟨powerIntervalFromScaled (54434433401728663/62500000000000000:ℚ) (8167399093335,8169829443151), powerIntervalFromScaled (223430678490845163/250000000000000000:ℚ) (8482159242445,8484211715101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1134398173748,1145886503490), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904)⟩,⟨powerIntervalFromScaled (58698947929191163/62500000000000000:ℚ) (9121704960877,9122937471194), powerIntervalFromScaled (239447569246045163/250000000000000000:ℚ) (9387695476954,9388567304495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3247384463881,3264338044847), powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537)⟩,⟨powerIntervalFromScaled (45057664506484913/62500000000000000:ℚ) (6191421369820,6195785478825), powerIntervalFromScaled (186622911992720163/250000000000000000:ℚ) (6515785691831,6519889106131)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (15/64:ℚ) (435520272999,441885003489)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2030626691468,2045669672473)⟩,⟨powerIntervalFromScaled (216468744049903061/250000000000000000:ℚ) (8097753990930,8100265569013), powerIntervalFromScaled (888522446881375769/1000000000000000000:ℚ) (8409946692294,8412087396967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1310912776750,1323302408106)⟩,⟨powerIntervalFromScaled (234527925659078061/250000000000000000:ℚ) (9106462319587,9107715157138), powerIntervalFromScaled (956482561842875769/1000000000000000000:ℚ) (9368922382653,9369820033008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3553250847720,3570313105837)⟩,⟨powerIntervalFromScaled (178352658215803061/250000000000000000:ℚ) (6097129622916,6101564889713), powerIntervalFromScaled (738729839648275769/1000000000000000000:ℚ) (6416765569383,6420951137597)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (435520272999,441885003489), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2030626691468,2045669672473), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2165345536360,2180737902593)⟩,⟨powerIntervalFromScaled (859785279782248959/1000000000000000000:ℚ) (8014450092293,8017057673550), powerIntervalFromScaled (441156983986450999/500000000000000000:ℚ) (8323990936058,8326235477520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1310912776750,1323302408106), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1404327022826,1417147839751)⟩,⟨powerIntervalFromScaled (936144286066448959/1000000000000000000:ℚ) (9078494950526,9079784987277), powerIntervalFromScaled (477142679722350999/500000000000000000:ℚ) (9337407000742,9338347877018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3553250847720,3570313105837), powerIntervalFromScaled (649651937/1027898880:ℚ) (3711739980148,3728809886248)⟩,⟨powerIntervalFromScaled (704978081416748959/1000000000000000000:ℚ) (5991831905916,5996344103456), powerIntervalFromScaled (365025776173850999/500000000000000000:ℚ) (6306625326145,6310899636562)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (13/64:ℚ) (319719332193,324856277453)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2165345536360,2180737902593), powerIntervalFromScaled (52103442127/102789888000:ℚ) (2304722322635,2320435216657)⟩,⟨powerIntervalFromScaled (426342557148142959/500000000000000000:ℚ) (7917669517334,7920387035720), powerIntervalFromScaled (875101016991927583/1000000000000000000:ℚ) (8224481135736,8226844259353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1404327022826,1417147839751), powerIntervalFromScaled (21362020883/51394944000:ℚ) (1501202870920,1514440331430)⟩,⟨powerIntervalFromScaled (466642301409492959/500000000000000000:ℚ) (9037892496138,9039236312762), powerIntervalFromScaled (951202868345327583/1000000000000000000:ℚ) (9293250423613,9294251601510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3711739980148,3728809886248), powerIntervalFromScaled (649651937/1007744000:ℚ) (3873949150186,3890994443963)⟩,⟨powerIntervalFromScaled (347814595782842959/500000000000000000:ℚ) (5875774860001,5880368698571), powerIntervalFromScaled (720461572613127583/1000000000000000000:ℚ) (6185620860123,6189989407722)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (319719332193,324856277453), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (52103442127/102789888000:ℚ) (2304722322635,2320435216657), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557)⟩,⟨powerIntervalFromScaled (844578111092202643/1000000000000000000:ℚ) (7807622526910,7810462940955), powerIntervalFromScaled (108360970385596099/125000000000000000:ℚ) (8111634891625,8114130350100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21362020883/51394944000:ℚ) (1501202870920,1514440331430), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984)⟩,⟨powerIntervalFromScaled (929536693349502643/1000000000000000000:ℚ) (8984766365966,8986180146136), powerIntervalFromScaled (118404963532033599/125000000000000000:ℚ) (9236576031214,9237654153993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1007744000:ℚ) (3873949150186,3890994443963), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028)⟩,⟨powerIntervalFromScaled (685368507445102643/1000000000000000000:ℚ) (5749231462115,5753910479013), powerIntervalFromScaled (88745635041208599/125000000000000000:ℚ) (6054034479339,6058501557036)⟩⟩]))

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2751013560928,2767500272280)⟩,⟨powerIntervalFromScaled (410048988822779441/500000000000000000:ℚ) (7478307085751,7481501530902), powerIntervalFromScaled (862355182620926767/1000000000000000000:ℚ) (8049571680102,8052138939882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1812769383563,1827158223621)⟩,⟨powerIntervalFromScaled (457066091255729441/500000000000000000:ℚ) (8767457097203,8769152229099), powerIntervalFromScaled (947077298134226767/1000000000000000000:ℚ) (9234255865616,9235337127551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028), powerIntervalFromScaled (5846867433/8565824000:ℚ) (4383013988087,4399783590939)⟩,⟨powerIntervalFromScaled (328434822889829441/500000000000000000:ℚ) (5402388285407,5407279516470), powerIntervalFromScaled (703244028824126767/1000000000000000000:ℚ) (5970250995772,5974778626346)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2751013560928,2767500272280), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307)⟩,⟨powerIntervalFromScaled (797945238551970919/1000000000000000000:ℚ) (7184212584162,7187705221739), powerIntervalFromScaled (671964308915653/800000000000000:ℚ) (7745091518385,7748000751775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1812769383563,1827158223621), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035)⟩,⟨powerIntervalFromScaled (901534245579170919/1000000000000000000:ℚ) (8591000217494,8592918001406), powerIntervalFromScaled (747023843104853/800000000000000:ℚ) (9044919340156,9046253868516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/8565824000:ℚ) (4383013988087,4399783590939), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767)⟩,⟨powerIntervalFromScaled (631088590405970919/1000000000000000000:ℚ) (5094588207462,5099640420106), powerIntervalFromScaled (541404274742933/800000000000000:ℚ) (5643684323478,5648431260330)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (410234340265312769/500000000000000000:ℚ) (7483260233256,7486449508925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (461940414563562769/500000000000000000:ℚ) (8904783736541,8906301977964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (326784891886762769/500000000000000000:ℚ) (5362672208505,5367585690843)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202)⟩,⟨powerIntervalFromScaled (1406620850899/5000000000000:ℚ) (1559639685616,1563904786238), powerIntervalFromScaled (182492453109071939/250000000000000000:ℚ) (6305590807196,6309865937833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924)⟩,⟨powerIntervalFromScaled (1344904420019/2500000000000:ℚ) (4031990599860,4037376847834), powerIntervalFromScaled (219162799575971939/250000000000000000:ℚ) (8245835356594,8248173181393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016)⟩,⟨powerIntervalFromScaled (64545727499/625000000000:ℚ) (359233648913,360994185063), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (536063335624618801/1000000000000000000:ℚ) (4011161114641,4016550112244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (54314708978279837/250000000000000000:ℚ) (1068058070524,1071574975941), powerIntervalFromScaled (793491293254618801/1000000000000000000:ℚ) (7125536870668,7129086909013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (357470351016718801/1000000000000000000:ℚ) (2215361940708,2220274677775)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16764766900527,16805104937425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150246394092013229/500000000000000000:ℚ) (1717774578452,1722227658585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182)⟩,⟨powerIntervalFromScaled (92968380470136771/500000000000000000:ℚ) (850227504505,853313148562), powerIntervalFromScaled (57146792164968213/100000000000000000:ℚ) (4405191715674,4410502648168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212734611073013229/500000000000000000:ℚ) (2859227313245,2864493545787)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16764766900527,16805104937425), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18443540416336,18496126066675)⟩,⟨powerIntervalFromScaled (11226986076105457/250000000000000000:ℚ) (106046599093,106757579741), powerIntervalFromScaled (313329940956280397/1000000000000000000:ℚ) (1826350696034,1830920307768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13157814183046,13174619829418)⟩,⟨powerIntervalFromScaled (218820682769419603/1000000000000000000:ℚ) (1079326217262,1082863523666), powerIntervalFromScaled (109616991165019543/250000000000000000:ℚ) (2988115237393,2993424873772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531)⟩,⟨powerIntervalFromScaled (42246583897005457/250000000000000000:ℚ) (739116321196,741951422997), powerIntervalFromScaled (422551396241880397/1000000000000000000:ℚ) (2830544749901,2835800174672)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18443540416336,18496126066675), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056)⟩,⟨powerIntervalFromScaled (109128841695394543/1000000000000000000:ℚ) (389466014887,391328237647), powerIntervalFromScaled (19888322440871021/50000000000000000:ℚ) (2590649634902,2595797496138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13157814183046,13174619829418), powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006)⟩,⟨powerIntervalFromScaled (9115187409378979/50000000000000000:ℚ) (825999143359,829032082759), powerIntervalFromScaled (419443781633605457/1000000000000000000:ℚ) (2800097692045,2805341176488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611)⟩,⟨powerIntervalFromScaled (217521022545294543/1000000000000000000:ℚ) (1069947026768,1073467364304), powerIntervalFromScaled (24461470008646021/50000000000000000:ℚ) (3508324688515,3513729762495)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22059520395124,22140844779295)⟩,⟨powerIntervalFromScaled (85757573573799/500000000000000:ℚ) (755377594568,758250818483), powerIntervalFromScaled (120151134061124853/250000000000000000:ℚ) (3418079988898,3423477146336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833)⟩,⟨powerIntervalFromScaled (37399410525425147/250000000000000000:ℚ) (618256680008,620791076057), powerIntervalFromScaled (202203684179351/500000000000000:ℚ) (2654264533547,2659443982163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487)⟩,⟨powerIntervalFromScaled (131123958558349/500000000000000:ℚ) (1407166728614,1411228227670), powerIntervalFromScaled (138071282665924853/250000000000000000:ℚ) (4190244144186,4195604394683)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22059520395124,22140844779295), powerIntervalFromScaled (25246459837/17131648000:ℚ) (23017751294658,23107177832713)⟩,⟨powerIntervalFromScaled (295644874788346507/1000000000000000000:ℚ) (1677324270470,1681731387637), powerIntervalFromScaled (231451126766919913/500000000000000000:ℚ) (3235213310073,3240583586272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16507627621148,16546157360132)⟩,⟨powerIntervalFromScaled (96599896862130087/500000000000000000:ℚ) (899325136029,902514494430), powerIntervalFromScaled (329793473164753493/1000000000000000000:ℚ) (1968650376726,1973358412438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059)⟩,⟨powerIntervalFromScaled (366726276742446507/1000000000000000000:ℚ) (2299907740639,2304881086886), powerIntervalFromScaled (261963308534219913/500000000000000000:ℚ) (3878810696475,3884213416437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (23017751294658,23107177832713), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581)⟩,⟨powerIntervalFromScaled (65563767253757127/200000000000000000:ℚ) (1951404706368,1956096794525), powerIntervalFromScaled (20023712018381217/40000000000000000:ℚ) (3628356856786,3633767187318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16507627621148,16546157360132), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325)⟩,⟨powerIntervalFromScaled (7278689418642783/40000000000000000:ℚ) (823766234248,826794264116), powerIntervalFromScaled (64638706216442873/200000000000000000:ℚ) (1911198328728,1915852362764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059), powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514)⟩,⟨powerIntervalFromScaled (77664387478957127/200000000000000000:ℚ) (2501027130352,2506126579044), powerIntervalFromScaled (22017909798113217/40000000000000000:ℚ) (4169835598156,4175199701746)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24999752756643,25106523341222)⟩,⟨powerIntervalFromScaled (179753250314784473/500000000000000000:ℚ) (2233874257303,2238800665095), powerIntervalFromScaled (537825317954672417/1000000000000000000:ℚ) (4030492336077,4035878787120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17961751237408,18010745703844)⟩,⟨powerIntervalFromScaled (171752445783127583/1000000000000000000:ℚ) (756909276653,759786064617), powerIntervalFromScaled (158812986579115527/500000000000000000:ℚ) (1863155212968,1867762141488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313)⟩,⟨powerIntervalFromScaled (204463324667784473/500000000000000000:ℚ) (2697834934030,2703034720171), powerIntervalFromScaled (575995351563772417/1000000000000000000:ℚ) (4456418262800,4461715138819)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24999752756643,25106523341222), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302)⟩,⟨powerIntervalFromScaled (390700139184392653/1000000000000000000:ℚ) (2523500319470,2528612344928), powerIntervalFromScaled (17955966336712311/31250000000000000:ℚ) (4440507450756,4445808785774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17961751237408,18010745703844), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191)⟩,⟨powerIntervalFromScaled (1270046119033641/7812500000000000:ℚ) (698339198547,701076359985), powerIntervalFromScaled (313100012739107347/1000000000000000000:ℚ) (1824387460020,1828955050730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706)⟩,⟨powerIntervalFromScaled (428530560697892653/1000000000000000000:ℚ) (2889419123967,2894696276029), powerIntervalFromScaled (18767446766099811/31250000000000000:ℚ) (4737591120805,4742795693029)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27069559238422,27195229288843)⟩,⟨powerIntervalFromScaled (421392327432457883/1000000000000000000:ℚ) (2819176475937,2824427499057), powerIntervalFromScaled (610881088553523361/1000000000000000000:ℚ) (4857375168537,4862532882763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309)⟩,⟨powerIntervalFromScaled (154417706199876639/1000000000000000000:ℚ) (647659752372,650270273463), powerIntervalFromScaled (309624536665942117/1000000000000000000:ℚ) (1794794009933,1799330757638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881)⟩,⟨powerIntervalFromScaled (447124167200957883/1000000000000000000:ℚ) (3074939557147,3080273801979), powerIntervalFromScaled (624125840957323361/1000000000000000000:ℚ) (5012448402132,5017539022711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27069559238422,27195229288843), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (225787961920987231/500000000000000000:ℚ) (3119898345406,3125243909933), powerIntervalFromScaled (323343810193672269/500000000000000000:ℚ) (5280140750598,5285099086379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (73658799502377731/500000000000000000:ℚ) (604500022560,606998100612), powerIntervalFromScaled (153604063601812769/500000000000000000:ℚ) (1774309205668,1778824183850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (232349144582687231/500000000000000000:ℚ) (3253620694834,3258994350770), powerIntervalFromScaled (323343810193672269/500000000000000000:ℚ) (5280140750598,5285099086379)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T18Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T18Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (120138137/321218400:ℚ) (1195148397449,1206960420655)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (214437714625794543/1000000000000000000:ℚ) (1047800155304,1051279942283), powerIntervalFromScaled (367603766632613229/500000000000000000:ℚ) (6371989340972,6376211323921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1195148397449,1206960420655), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (276031169896794543/1000000000000000000:ℚ) (1516836078072,1521046334066), powerIntervalFromScaled (377923727348313229/500000000000000000:ℚ) (6635778812033,6639779713393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (377312384616094543/1000000000000000000:ℚ) (2397826925643,2402864765048), powerIntervalFromScaled (421844198797913229/500000000000000000:ℚ) (7795575085303,7798428815685)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388)⟩,⟨powerIntervalFromScaled (516229151015581199/1000000000000000000:ℚ) (3795604116014,3801012079114), powerIntervalFromScaled (158637177117886877/250000000000000000:ℚ) (5135564685766,5140597008800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (713423611/1284873600:ℚ) (2806028492873,2822586148063)⟩,⟨powerIntervalFromScaled (591348601648081199/1000000000000000000:ℚ) (4631528132497,4636770484257), powerIntervalFromScaled (174014378672811877/250000000000000000:ℚ) (5881076291354,5885666473482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740)⟩,⟨powerIntervalFromScaled (689599892780381199/1000000000000000000:ℚ) (5801310474829,5805954926820), powerIntervalFromScaled (199257486326586877/250000000000000000:ℚ) (7172142159559,7175646662962)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476)⟩,⟨powerIntervalFromScaled (138046021898324551/250000000000000000:ℚ) (4189120998414,4194481464764), powerIntervalFromScaled (122177122153427413/200000000000000000:ℚ) (4857427851341,4862585543995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2806028492873,2822586148063), powerIntervalFromScaled (2455702391/4282912000:ℚ) (3007620366119,3024395973328)⟩,⟨powerIntervalFromScaled (158643982652024551/250000000000000000:ℚ) (5135887477105,5140919641548), powerIntervalFromScaled (137190909976047413/200000000000000000:ℚ) (5756435452870,5761109729622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2051799426791,2066899997727)⟩,⟨powerIntervalFromScaled (182581382042049551/250000000000000000:ℚ) (6310093219477,6314364778558), powerIntervalFromScaled (156798629852247413/200000000000000000:ℚ) (7000921095747,7004590681449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040)⟩,⟨powerIntervalFromScaled (275862551859887971/500000000000000000:ℚ) (4184020359666,4189381800714), powerIntervalFromScaled (30450737535436061/50000000000000000:ℚ) (4835648232834,4840814771719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (3007620366119,3024395973328), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969)⟩,⟨powerIntervalFromScaled (320865826113437971/500000000000000000:ℚ) (5220960638326,5225949971891), powerIntervalFromScaled (34568933350361061/50000000000000000:ℚ) (5823247723932,5827877410243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2051799426791,2066899997727), powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927)⟩,⟨powerIntervalFromScaled (367155560565537971/500000000000000000:ℚ) (6360609879115,6364841043021), powerIntervalFromScaled (39348038047001061/50000000000000000:ℚ) (7039781199935,7043413852833)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4263699533380,4280559547362)⟩,⟨powerIntervalFromScaled (562748700264506601/1000000000000000000:ℚ) (4307067819002,4312403223652), powerIntervalFromScaled (592366710382462821/1000000000000000000:ℚ) (4643215610000,4648453972175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969), powerIntervalFromScaled (1028855169/1713164800:ℚ) (3324137800411,3341130723145)⟩,⟨powerIntervalFromScaled (656691582686206601/1000000000000000000:ℚ) (5400242801660,5405135245737), powerIntervalFromScaled (682371806167762821/1000000000000000000:ℚ) (5712438985755,5717142004563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2417772680439,2433716710018)⟩,⟨powerIntervalFromScaled (747432983998906601/1000000000000000000:ℚ) (6527827339804,6531920612143), powerIntervalFromScaled (774826293725562821/1000000000000000000:ℚ) (6881315808477,6885097072229)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4263699533380,4280559547362), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545)⟩,⟨powerIntervalFromScaled (559762095259966599/1000000000000000000:ℚ) (4273619042680,4278962042483), powerIntervalFromScaled (588995680641419341/1000000000000000000:ℚ) (4604553357127,4609804751279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1028855169/1713164800:ℚ) (3324137800411,3341130723145), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3433430245901,3450465067559)⟩,⟨powerIntervalFromScaled (657727618758566599/1000000000000000000:ℚ) (5412729800615,5417615167251), powerIntervalFromScaled (682951853938319341/1000000000000000000:ℚ) (5719554760434,5724253164280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2417772680439,2433716710018), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369)⟩,⟨powerIntervalFromScaled (746461082677566599/1000000000000000000:ℚ) (6515394816407,6519498559371), powerIntervalFromScaled (773588365935519341/1000000000000000000:ℚ) (6865214057496,6869010123827)⟩⟩])

private theorem secondLRLRLLChecked : secondLRLRLL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4565829563988,4582431625359)⟩,⟨powerIntervalFromScaled (555916599287631053/1000000000000000000:ℚ) (4230673161613,4236025348607), powerIntervalFromScaled (146191550066028721/250000000000000000:ℚ) (4556190971656,4561457995484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3433430245901,3450465067559), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3544623640158,3561684555554)⟩,⟨powerIntervalFromScaled (657991306268131053/1000000000000000000:ℚ) (5415909400026,5420792957750), powerIntervalFromScaled (170690196954178721/250000000000000000:ℚ) (5717210533466,5721910459106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2679749505861,2696136721442)⟩,⟨powerIntervalFromScaled (744546089679331053/1000000000000000000:ℚ) (6490920332038,6495044585464), powerIntervalFromScaled (192852146882878721/250000000000000000:ℚ) (6836890763057,6840712732769)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (41/128:ℚ) (855144675719,864935768379)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4565829563988,4582431625359), powerIntervalFromScaled (144120195097/205579776000:ℚ) (4643099795056,4659620782590)⟩,⟨powerIntervalFromScaled (279501683336055499/500000000000000000:ℚ) (4265134783873,4270479649137), powerIntervalFromScaled (574673233665044089/1000000000000000000:ℚ) (4441439454598,4446740530729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3544623640158,3561684555554), powerIntervalFromScaled (6406002077/10278988800:ℚ) (3600934599422,3618002535811)⟩,⟨powerIntervalFromScaled (331582595675005499/500000000000000000:ℚ) (5478416945025,5483264386697), powerIntervalFromScaled (676793826048044089/1000000000000000000:ℚ) (5644154513580,5648901154252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2679749505861,2696136721442), powerIntervalFromScaled (18839906173/34263296000:ℚ) (2747509042814,2763991063235)⟩,⟨powerIntervalFromScaled (374283169303805499/500000000000000000:ℚ) (6542334666375,6546415676743), powerIntervalFromScaled (763281239477744089/1000000000000000000:ℚ) (6731615166239,6735531900823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/128:ℚ) (855144675719,864935768379), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (144120195097/205579776000:ℚ) (4643099795056,4659620782590), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495)⟩,⟨powerIntervalFromScaled (556402057286168549/1000000000000000000:ℚ) (4236087080734,4241438144710), powerIntervalFromScaled (22878194023695221/40000000000000000:ℚ) (4410692146106,4416001611058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6406002077/10278988800:ℚ) (3600934599422,3618002535811), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351)⟩,⟨powerIntervalFromScaled (662672721900568549/1000000000000000000:ℚ) (5472457446334,5477308376695), powerIntervalFromScaled (27046854806231221/40000000000000000:ℚ) (5636550720895,5641302144249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/34263296000:ℚ) (2747509042814,2763991063235), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900)⟩,⟨powerIntervalFromScaled (746877229045668549/1000000000000000000:ℚ) (6520717223227,6524816487941), powerIntervalFromScaled (30460557032663221/40000000000000000:ℚ) (6708791447499,6712728409488)⟩⟩]))

private theorem secondLRLRLRChecked : secondLRLRLR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) true)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split secondLRLRLL secondLRLRLR

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLRLLChecked secondLRLRLRChecked

private def secondLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (39/128:ℚ) (767584182548,776761104075)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495), powerIntervalFromScaled (146350983223/205579776000:ℚ) (4799731605369,4816070107562)⟩,⟨powerIntervalFromScaled (69198524767845243/125000000000000000:ℚ) (4204736971220,4210094396768), powerIntervalFromScaled (142255903442461147/250000000000000000:ℚ) (4377613356911,4382931495053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351), powerIntervalFromScaled (32495752511/51394944000:ℚ) (3714987824704,3732057555259)⟩,⟨powerIntervalFromScaled (82748681671632743/125000000000000000:ℚ) (5464192450467,5469048203373), powerIntervalFromScaled (168839512915286147/250000000000000000:ℚ) (5626620295435,5631377942202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900), powerIntervalFromScaled (57819022393/102789888000:ℚ) (2885758338078,2902409959619)⟩,⟨powerIntervalFromScaled (93119276617132743/125000000000000000:ℚ) (6496133881327,6500253776961), powerIntervalFromScaled (189878122363161147/250000000000000000:ℚ) (6682973918838,6686933624025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (767584182548,776761104075), powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553)⟩ ![
    ⟨⟨powerIntervalFromScaled (146350983223/205579776000:ℚ) (4799731605369,4816070107562), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4879094899272,4895331867082)⟩,⟨powerIntervalFromScaled (22022489613854653/40000000000000000:ℚ) (4171106417891,4176470285831), powerIntervalFromScaled (282940008015055563/500000000000000000:ℚ) (4342226068087,4347553078015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/51394944000:ℚ) (3714987824704,3732057555259), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3772731193577,3789795619480)⟩,⟨powerIntervalFromScaled (26444634604262653/40000000000000000:ℚ) (5453631075334,5458492963973), powerIntervalFromScaled (337177197048305563/500000000000000000:ℚ) (5614373540669,5619138827041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57819022393/102789888000:ℚ) (2885758338078,2902409959619), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2956251409953,2972977597680)⟩,⟨powerIntervalFromScaled (29711906691462653/40000000000000000:ℚ) (6468600249029,6472743089320), powerIntervalFromScaled (378638671379605563/500000000000000000:ℚ) (6654179024616,6658163923032)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553), powerIntervalFromScaled (37/128:ℚ) (685081420484,693637033173)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4879094899272,4895331867082), powerIntervalFromScaled (8740104197/12092928000:ℚ) (4959157586306,4975286077224)⟩,⟨powerIntervalFromScaled (547324646910204743/1000000000000000000:ℚ) (4135218827795,4140589130951), powerIntervalFromScaled (140631140841559951/250000000000000000:ℚ) (4304554703613,4309890692210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3772731193577,3789795619480), powerIntervalFromScaled (10987164879/17131648000:ℚ) (3830953129646,3848008064853)⟩,⟨powerIntervalFromScaled (660052448147304743/1000000000000000000:ℚ) (5440783495736,5445652807793), powerIntervalFromScaled (168290233483934951/250000000000000000:ℚ) (5599821821872,5604596134683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2956251409953,2972977597680), powerIntervalFromScaled (59118326267/102789888000:ℚ) (3027658947667,3044452726787)⟩,⟨powerIntervalFromScaled (740407981953904743/1000000000000000000:ℚ) (6438133412787,6442301441453), powerIntervalFromScaled (188702228074534951/250000000000000000:ℚ) (6622424693027,6626437161759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/128:ℚ) (685081420484,693637033173), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (8740104197/12092928000:ℚ) (4959157586306,4975286077224), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105)⟩,⟨powerIntervalFromScaled (543875893295613963/1000000000000000000:ℚ) (4097099067167,4102475704453), powerIntervalFromScaled (279478887770537381/500000000000000000:ℚ) (4264625144985,4269970121516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/17131648000:ℚ) (3830953129646,3848008064853), powerIntervalFromScaled (331943657/513949440:ℚ) (3889654176110,3906695396154)⟩,⟨powerIntervalFromScaled (658799705790713963/1000000000000000000:ℚ) (5425660944778,5430538937641), powerIntervalFromScaled (335889110603537381/500000000000000000:ℚ) (5582977568094,5587762260038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59118326267/102789888000:ℚ) (3027658947667,3044452726787), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356)⟩,⟨powerIntervalFromScaled (737785560170513963/1000000000000000000:ℚ) (6404751945636,6408947329228), powerIntervalFromScaled (376053819702487381/500000000000000000:ℚ) (6587730344849,6591772680895)⟩⟩]))

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (17/64:ℚ) (570717154093,578333349968)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5203550417059,5219311217721)⟩,⟨powerIntervalFromScaled (4256102751259887/8000000000000000:ℚ) (3966834047825,3972228366788), powerIntervalFromScaled (559338746229986483/1000000000000000000:ℚ) (4268884406858,4274228450736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3889654176110,3906695396154), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4008495756997,4025496720583)⟩,⟨powerIntervalFromScaled (5211154348970287/8000000000000000:ℚ) (5336539646794,5341467534648), powerIntervalFromScaled (674365379639086483/1000000000000000000:ℚ) (5614507541768,5619272744761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3247384463881,3264338044847)⟩,⟨powerIntervalFromScaled (5820081289559087/8000000000000000:ℚ) (6274486118878,6278785794273), powerIntervalFromScaled (753332540307186483/1000000000000000000:ℚ) (6603455439655,6607484271604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (570717154093,578333349968), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5203550417059,5219311217721), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467)⟩,⟨powerIntervalFromScaled (32745300881922413/62500000000000000:ℚ) (3878791140233,3884193861738), powerIntervalFromScaled (137718763163270163/250000000000000000:ℚ) (4174579044967,4179942266070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4008495756997,4025496720583), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (40490723083341163/62500000000000000:ℚ) (5294070351225,5299021248794), powerIntervalFromScaled (167595129664820163/250000000000000000:ℚ) (5565967088959,5570762186707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3247384463881,3264338044847), powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537)⟩,⟨powerIntervalFromScaled (45057664506484913/62500000000000000:ℚ) (6191421369820,6195785478825), powerIntervalFromScaled (186622911992720163/250000000000000000:ℚ) (6515785691831,6519889106131)⟩⟩])

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (15/64:ℚ) (435520272999,441885003489)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5539249617399,5554419328390)⟩,⟨powerIntervalFromScaled (128750002651978061/250000000000000000:ℚ) (3782370719445,3787779270853), powerIntervalFromScaled (541577687841975769/1000000000000000000:ℚ) (4071758852633,4077139412463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4251951792559,4268819880077)⟩,⟨powerIntervalFromScaled (160889988859803061/250000000000000000:ℚ) (5242768083049,5247746108217), powerIntervalFromScaled (665650792505075769/1000000000000000000:ℚ) (5508527241383,5513356911114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3553250847720,3570313105837)⟩,⟨powerIntervalFromScaled (178352658215803061/250000000000000000:ℚ) (6097129622916,6101564889713), powerIntervalFromScaled (738729839648275769/1000000000000000000:ℚ) (6416765569383,6420951137597)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (435520272999,441885003489), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5539249617399,5554419328390), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5711331958791,5726161848077)⟩,⟨powerIntervalFromScaled (505242885233848959/1000000000000000000:ℚ) (3677844183645,3683254971006), powerIntervalFromScaled (265725837689900999/500000000000000000:ℚ) (3960705173045,3966100170667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4251951792559,4268819880077), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689)⟩,⟨powerIntervalFromScaled (638524116672648959/1000000000000000000:ℚ) (5182771929975,5187780743886), powerIntervalFromScaled (330090728931900999/500000000000000000:ℚ) (5442341602642,5447210016786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3553250847720,3570313105837), powerIntervalFromScaled (649651937/1027898880:ℚ) (3711739980148,3728809886248)⟩,⟨powerIntervalFromScaled (704978081416748959/1000000000000000000:ℚ) (5991831905916,5996344103456), powerIntervalFromScaled (365025776173850999/500000000000000000:ℚ) (6306625326145,6310899636562)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5711331958791,5726161848077), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6063994161309,6078053533449)⟩,⟨powerIntervalFromScaled (238461641308542959/500000000000000000:ℚ) (3379789860228,3385182605792), powerIntervalFromScaled (65778349933646099/125000000000000000:ℚ) (3903785686996,3909186318763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559)⟩,⟨powerIntervalFromScaled (309956107903042959/500000000000000000:ℚ) (4962946428392,4968059242818), powerIntervalFromScaled (82462816117058599/125000000000000000:ℚ) (5436558081155,5441429824951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3711739980148,3728809886248), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028)⟩,⟨powerIntervalFromScaled (339520430479592959/500000000000000000:ℚ) (5671630887632,5676360120769), powerIntervalFromScaled (90773249666683599/125000000000000000:ℚ) (6257761008417,6262073788077)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6063994161309,6078053533449), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848)⟩,⟨powerIntervalFromScaled (207642725244379441/500000000000000000:ℚ) (2759520091879,2764746905535), powerIntervalFromScaled (406925860885173/800000000000000:ℚ) (3714316723381,3719727220242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559), powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953)⟩,⟨powerIntervalFromScaled (289378007189129441/500000000000000000:ℚ) (4487746489758,4493034342364), powerIntervalFromScaled (521514929612773/800000000000000:ℚ) (5342534607574,5347459207301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767)⟩,⟨powerIntervalFromScaled (310543419298429441/500000000000000000:ℚ) (4976730298678,4981837005765), powerIntervalFromScaled (568854180684373/800000000000000:ℚ) (6067815224583,6072272178799)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (223670829652562769/500000000000000000:ℚ) (3077131216985,3082466035923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (305590116537762769/500000000000000000:ℚ) (4860860527931,4866016813231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (326784891886762769/500000000000000000:ℚ) (5362672208505,5367585690843)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571)⟩,⟨powerIntervalFromScaled (2240268756429/10000000000000:ℚ) (1117156797464,1120761339445), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016)⟩,⟨powerIntervalFromScaled (64545727499/625000000000:ℚ) (359233648913,360994185063), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753), powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63974787785820163/250000000000000000:ℚ) (1357538106205,1361528209777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082)⟩,⟨powerIntervalFromScaled (31522114583204837/250000000000000000:ℚ) (481265569519,483416336699), powerIntervalFromScaled (361337887072193399/1000000000000000000:ℚ) (2250566619456,2255505160487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12572524111408,12585918272605)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (240272912470393399/1000000000000000000:ℚ) (1237828676182,1241635376272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557)⟩,⟨powerIntervalFromScaled (29813842980399551/250000000000000000:ℚ) (443540020477,445575647726), powerIntervalFromScaled (14663821778741061/50000000000000000:ℚ) (1657673934187,1662058207123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950)⟩,⟨powerIntervalFromScaled (6140823319293939/50000000000000000:ℚ) (463078924059,465174751178), powerIntervalFromScaled (65144862096925449/250000000000000000:ℚ) (1394069485290,1398112396731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12572524111408,12585918272605), powerIntervalFromScaled (14941994551/12848736000:ℚ) (13833388083152,13854282612292)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6109448242416061/50000000000000000:ℚ) (459616593742,461701843434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (171557877831181199/1000000000000000000:ℚ) (755653333896,758527199763), powerIntervalFromScaled (90266350715436877/250000000000000000:ℚ) (2248080536433,2253017281969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (22671541810388123/250000000000000000:ℚ) (296945274268,298484072630), powerIntervalFromScaled (242043495033518801/1000000000000000000:ℚ) (1251215780807,1255043808285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/12848736000:ℚ) (13833388083152,13854282612292), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (1566024769581199/1000000000000000000:ℚ) (776343286,787216681), powerIntervalFromScaled (50507977614611877/250000000000000000:ℚ) (960195114355,963507594638)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349)⟩,⟨powerIntervalFromScaled (256698962993720279/1000000000000000000:ℚ) (1363759081737,1367758279189), powerIntervalFromScaled (180176129388213229/500000000000000000:ℚ) (2241578105204,2246510135433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12687979022121,12702036227343)⟩,⟨powerIntervalFromScaled (54907041412086771/500000000000000000:ℚ) (393054230714,394928287244), powerIntervalFromScaled (192193964283679721/1000000000000000000:ℚ) (892473727139,895648854620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (31832944913/25697472000:ℚ) (15846041711832,15880005882016)⟩,⟨powerIntervalFromScaled (98744747164920279/1000000000000000000:ℚ) (336392338647,338073574396), powerIntervalFromScaled (103991441321563229/500000000000000000:ℚ) (1001915568329,1005309130922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653)⟩,⟨powerIntervalFromScaled (140457889165579061/500000000000000000:ℚ) (1556323646005,1560584560150), powerIntervalFromScaled (97197137167071557/250000000000000000:ℚ) (2505431412331,2510533349122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12687979022121,12702036227343), powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790)⟩,⟨powerIntervalFromScaled (25046094604503443/250000000000000000:ℚ) (343602112833,345308619411), powerIntervalFromScaled (93098745629720939/500000000000000000:ℚ) (851974835120,855064240530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/25697472000:ℚ) (15846041711832,15880005882016), powerIntervalFromScaled (649651937/513949440:ℚ) (16549494467694,16588317358757)⟩,⟨powerIntervalFromScaled (64804388855829061/500000000000000000:ℚ) (501079039075,503288508699), powerIntervalFromScaled (60877724519671557/250000000000000000:ℚ) (1262345175072,1266190772508)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564)⟩,⟨powerIntervalFromScaled (151922582670712349/500000000000000000:ℚ) (1745924693093,1750408930612), powerIntervalFromScaled (415964051416295433/1000000000000000000:ℚ) (2766129131354,2771358719720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13589690717556,13609092072638)⟩,⟨powerIntervalFromScaled (92208395576304567/1000000000000000000:ℚ) (304276460899,305842287091), powerIntervalFromScaled (90936445487487651/500000000000000000:ℚ) (823140561762,826167214357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16549494467694,16588317358757), powerIntervalFromScaled (649651937/503872000:ℚ) (17269314604019,17313254236201)⟩,⟨powerIntervalFromScaled (79803475734662349/500000000000000000:ℚ) (679795401311,682486874862), powerIntervalFromScaled (278207820779995433/1000000000000000000:ℚ) (1534392498777,1538625462172)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18963781543517,19020311180478)⟩,⟨powerIntervalFromScaled (347218333848896311/1000000000000000000:ℚ) (2122899633844,2127740645570), powerIntervalFromScaled (408600197077719423/1000000000000000000:ℚ) (2694680066831,2699878415311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13589690717556,13609092072638), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13820298338300,13841112150639)⟩,⟨powerIntervalFromScaled (109319705906180577/1000000000000000000:ℚ) (390464411662,392329931965), powerIntervalFromScaled (157489984480203689/1000000000000000000:ℚ) (666625948637,669284524069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17269314604019,17313254236201), powerIntervalFromScaled (66914149511/51394944000:ℚ) (17635377688064,17681973722568)⟩,⟨powerIntervalFromScaled (210472404166096311/1000000000000000000:ℚ) (1019535174970,1022962206007), powerIntervalFromScaled (274766451286719423/1000000000000000000:ℚ) (1506664621588,1510861585268)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18963781543517,19020311180478), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508)⟩,⟨powerIntervalFromScaled (35817056822811787/100000000000000000:ℚ) (2221722675122,2226640134941), powerIntervalFromScaled (420751842061836969/1000000000000000000:ℚ) (2812900758694,2818149323079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13820298338300,13841112150639), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209)⟩,⟨powerIntervalFromScaled (107014163268063031/1000000000000000000:ℚ) (378458784693,380284400017), powerIntervalFromScaled (15617775229358213/100000000000000000:ℚ) (658503846554,661141941827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66914149511/51394944000:ℚ) (17635377688064,17681973722568), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045)⟩,⟨powerIntervalFromScaled (22533018268281787/100000000000000000:ℚ) (1126691769304,1130312957446), powerIntervalFromScaled (290948766715536969/1000000000000000000:ℚ) (1638433638374,1642795211683)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409)⟩,⟨powerIntervalFromScaled (92198213758410821/250000000000000000:ℚ) (2318921174076,2323907514993), powerIntervalFromScaled (432576041129680397/1000000000000000000:ℚ) (2929470898759,2934761821432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14287746330553,14311478172901)⟩,⟨powerIntervalFromScaled (105134848421119603/1000000000000000000:ℚ) (368761144928,370554117425), powerIntervalFromScaled (38823054044489179/250000000000000000:ℚ) (653040686892,655664923696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045), powerIntervalFromScaled (4547563559/3426329600:ℚ) (18379839940942,18431947360518)⟩,⟨powerIntervalFromScaled (59991147895210821/250000000000000000:ℚ) (1235502186562,1239305158579), powerIntervalFromScaled (306912070340580397/1000000000000000000:ℚ) (1771804558980,1776316851641)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327)⟩,⟨powerIntervalFromScaled (379083206748216649/1000000000000000000:ℚ) (2414332747966,2419380872816), powerIntervalFromScaled (111017650566069163/250000000000000000:ℚ) (3044221301786,3049547257533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14287746330553,14311478172901), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298)⟩,⟨powerIntervalFromScaled (25921021984655837/250000000000000000:ℚ) (361329809100,363097513259), powerIntervalFromScaled (154835488288683351/1000000000000000000:ℚ) (650228637953,652845715180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3426329600:ℚ) (18379839940942,18431947360518), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18758250983301,18813214381895)⟩,⟨powerIntervalFromScaled (254373872750216649/1000000000000000000:ℚ) (1345699479227,1349672160917), powerIntervalFromScaled (80663604030269163/250000000000000000:ℚ) (1906529284175,1911178818956)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20132305857138,20197935359097)⟩,⟨powerIntervalFromScaled (200474517965395381/500000000000000000:ℚ) (2621075233764,2626238485708), powerIntervalFromScaled (438099772694607861/1000000000000000000:ℚ) (2984439698329,2989748211877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14643795473690,14669798099296)⟩,⟨powerIntervalFromScaled (114713953285492139/1000000000000000000:ℚ) (419013923537,420972181564), powerIntervalFromScaled (71450139903704619/500000000000000000:ℚ) (578129604480,580556764739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18758250983301,18813214381895), powerIntervalFromScaled (46125287527/34263296000:ℚ) (18949004057122,19005420733093)⟩,⟨powerIntervalFromScaled (140232832893945381/500000000000000000:ℚ) (1552671441522,1556927732752), powerIntervalFromScaled (318848310094207861/1000000000000000000:ℚ) (1873669608135,1878287000030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20132305857138,20197935359097), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193)⟩,⟨powerIntervalFromScaled (202980899466179051/500000000000000000:ℚ) (2669225386010,2674411935655), powerIntervalFromScaled (88695668447439481/200000000000000000:ℚ) (3038274630161,3043598928740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14643795473690,14669798099296), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14763520715228,14790296069243)⟩,⟨powerIntervalFromScaled (22883839731560519/200000000000000000:ℚ) (417437455305,419390669144), powerIntervalFromScaled (71444619706220949/500000000000000000:ℚ) (578064164821,580491146921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46125287527/34263296000:ℚ) (18949004057122,19005420733093), powerIntervalFromScaled (69512757259/51394944000:ℚ) (19140789805270,19198676699015)⟩,⟨powerIntervalFromScaled (143815809465379051/500000000000000000:ℚ) (1611137961869,1615466760493), powerIntervalFromScaled (65283772863879481/200000000000000000:ℚ) (1939207145151,1943887818627)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20473041392666,20541385086944)⟩,⟨powerIntervalFromScaled (82178132520603431/200000000000000000:ℚ) (2716840065049,2722048397204), powerIntervalFromScaled (224386568888011727/500000000000000000:ℚ) (3091568533397,3096907076929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14763520715228,14790296069243), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14883767548188,14911323571918)⟩,⟨powerIntervalFromScaled (57116506863288273/500000000000000000:ℚ) (416442634843,418392661063), powerIntervalFromScaled (28597278714236569/200000000000000000:ℚ) (578640106715,581068656435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (19140789805270,19198676699015), powerIntervalFromScaled (27935033291/20557977600:ℚ) (19333608953537,19392983066557)⟩,⟨powerIntervalFromScaled (58948103086603431/200000000000000000:ℚ) (1669812356969,1674210781475), powerIntervalFromScaled (166966467868661727/500000000000000000:ℚ) (2004958653206,2009699540021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20473041392666,20541385086944), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093)⟩,⟨powerIntervalFromScaled (103933848379580457/250000000000000000:ℚ) (2763901622582,2769130278357), powerIntervalFromScaled (90796781045525001/200000000000000000:ℚ) (3144302996610,3149654306022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14883767548188,14911323571918), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083)⟩,⟨powerIntervalFromScaled (22831133814674999/200000000000000000:ℚ) (416029589678,417978291383), powerIntervalFromScaled (35797997732369543/250000000000000000:ℚ) (579859513498,582291379457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/20557977600:ℚ) (19333608953537,19392983066557), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531)⟩,⟨powerIntervalFromScaled (75448037401355457/250000000000000000:ℚ) (1728668151588,1733133368957), powerIntervalFromScaled (68278060034285001/200000000000000000:ℚ) (2070897967500,2075696053596)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20816837498005,20887946710796)⟩,⟨powerIntervalFromScaled (42049576081185649/100000000000000000:ℚ) (2810392820800,2815640396858), powerIntervalFromScaled (22955519664571021/50000000000000000:ℚ) (3196460008511,3201822664984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083), powerIntervalFromScaled (48865293/40309760:ℚ) (15125827168534,15154968453490)⟩,⟨powerIntervalFromScaled (5709371621958979/50000000000000000:ℚ) (416199200456,418148446126), powerIntervalFromScaled (14350627752194351/100000000000000000:ℚ) (581725135017,584162067318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531), powerIntervalFromScaled (140974470329/102789888000:ℚ) (19722350339227,19784750138693)⟩,⟨powerIntervalFromScaled (30878631817695649/100000000000000000:ℚ) (1787679664822,1792208891189), powerIntervalFromScaled (17439536804056021/50000000000000000:ℚ) (2136999640889,2141851966854)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20816837498005,20887946710796), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644)⟩,⟨powerIntervalFromScaled (106292884029499561/250000000000000000:ℚ) (2856296822191,2861561969980), powerIntervalFromScaled (464152353389095093/1000000000000000000:ℚ) (3248021948368,3253394592571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15125827168534,15154968453490), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15247640543647,15277586468889)⟩,⟨powerIntervalFromScaled (114328568786404907/1000000000000000000:ℚ) (416953109044,418904771370), powerIntervalFromScaled (35982374207275439/250000000000000000:ℚ) (584240390451,586684139310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140974470329/102789888000:ℚ) (19722350339227,19784750138693), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19918274013945,19982212401768)⟩,⟨powerIntervalFromScaled (78930705060049561/250000000000000000:ℚ) (1846821964424,1851412465640), powerIntervalFromScaled (356134024501495093/1000000000000000000:ℚ) (2203238905550,2208142566993)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21163697731175,21237624089669)⟩,⟨powerIntervalFromScaled (85952498703882669/200000000000000000:ℚ) (2901597179988,2906878604957), powerIntervalFromScaled (469109539605772187/1000000000000000000:ℚ) (3298971576990,3304352908295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15247640543647,15277586468889), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15369976685650,15400735290034)⟩,⟨powerIntervalFromScaled (114579340357727813/1000000000000000000:ℚ) (418293724541,420249679250), powerIntervalFromScaled (28892377966117331/200000000000000000:ℚ) (587409369652,589861684004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19918274013945,19982212401768), powerIntervalFromScaled (47424591401/34263296000:ℚ) (20115233963418,20180728183479)⟩,⟨powerIntervalFromScaled (64520291439842669/200000000000000000:ℚ) (1906070825159,1910719917247), powerIntervalFromScaled (363419948986772187/1000000000000000000:ℚ) (2269591637828,2274543785677)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21163697731175,21237624089669), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355)⟩,⟨powerIntervalFromScaled (217134204747302347/500000000000000000:ℚ) (2946277829165,2951574289961), powerIntervalFromScaled (473981708633036599/1000000000000000000:ℚ) (3349292028223,3354680803907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15369976685650,15400735290034), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689)⟩,⟨powerIntervalFromScaled (114940006733563401/1000000000000000000:ℚ) (420224227203,422186351873), powerIntervalFromScaled (72551847528947653/500000000000000000:ℚ) (591236833043,593699459140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47424591401/34263296000:ℚ) (20115233963418,20180728183479), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20313230899297,20380298255566)⟩,⟨powerIntervalFromScaled (164711016359452347/500000000000000000:ℚ) (1965402690729,1970107740258), powerIntervalFromScaled (370648295554136599/1000000000000000000:ℚ) (2336034325903,2341032166641)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21513625626939,21590421057650)⟩,⟨powerIntervalFromScaled (219344531433694587/500000000000000000:ℚ) (2990323077966,2995633385617), powerIntervalFromScaled (478768619713863229/1000000000000000000:ℚ) (3398966800936,3404361835365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15616218435568,15648626611634)⟩,⟨powerIntervalFromScaled (115410824887736771/1000000000000000000:ℚ) (422748570269,424718743118), powerIntervalFromScaled (72927574322655413/500000000000000000:ℚ) (595728210094,598202890069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20313230899297,20380298255566), powerIntervalFromScaled (8445475181/6046464000:ℚ) (20512265530472,20580923386815)⟩,⟨powerIntervalFromScaled (168092176338044587/500000000000000000:ℚ) (2024794638873,2029553063256), powerIntervalFromScaled (377818852630363229/1000000000000000000:ℚ) (2402544040017,2407584835849)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754), powerIntervalFromScaled (187/256:ℚ) (5074339787457,5090301759609)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21513625626939,21590421057650), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21601587335202,21679108182405)⟩,⟨powerIntervalFromScaled (449644323564552679/1000000000000000000:ℚ) (3100365457678,3105706222048), powerIntervalFromScaled (29661362183246049/62500000000000000:ℚ) (3355506512029,3360896129643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15616218435568,15648626611634), powerIntervalFromScaled (42234112239/34263296000:ℚ) (15678106056775,15710931687819)⟩,⟨powerIntervalFromScaled (7639740907916451/62500000000000000:ℚ) (459875029031,461961069567), powerIntervalFromScaled (140096395572547321/1000000000000000000:ℚ) (561585966151,563967735728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6046464000:ℚ) (20512265530472,20580923386815), powerIntervalFromScaled (287795808091/205579776000:ℚ) (20612172202577,20681631839070)⟩,⟨powerIntervalFromScaled (349508313917852679/1000000000000000000:ℚ) (2143444126822,2148301578402), powerIntervalFromScaled (23427135037402299/62500000000000000:ℚ) (2374787864818,2379811068003)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5074339787457,5090301759609), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21601587335202,21679108182405), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977)⟩,⟨powerIntervalFromScaled (225910202792064107/500000000000000000:ℚ) (3122373389052,3127719548958), powerIntervalFromScaled (476880834405961567/1000000000000000000:ℚ) (3379349139302,3384741830388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42234112239/34263296000:ℚ) (15678106056775,15710931687819), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15740124623816,15773369740677)⟩,⟨powerIntervalFromScaled (122581249424038433/1000000000000000000:ℚ) (461780114110,463871977850), powerIntervalFromScaled (70263861129285893/500000000000000000:ℚ) (564120968574,566509739498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (287795808091/205579776000:ℚ) (20612172202577,20681631839070), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20712338563103,20782604343085)⟩,⟨powerIntervalFromScaled (176439446160814107/500000000000000000:ℚ) (2173797183795,2178678394837), powerIntervalFromScaled (378342210816761567/1000000000000000000:ℚ) (2407421555935,2412465394403)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (189/256:ℚ) (5192292764599,5208071687755)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977), powerIntervalFromScaled (590512181267/411159552000:ℚ) (21778086815777,21857068306558)⟩,⟨powerIntervalFromScaled (90795013701251281/200000000000000000:ℚ) (3144213327012,3149564615827), powerIntervalFromScaled (29947400354843839/62500000000000000:ℚ) (3403021902562,3408417400588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15740124623816,15773369740677), powerIntervalFromScaled (127168078843/102789888000:ℚ) (15802274172763,15835940809284)⟩,⟨powerIntervalFromScaled (7684646503118661/62500000000000000:ℚ) (463840788625,465938938110), powerIntervalFromScaled (28197314754968719/200000000000000000:ℚ) (566821715966,569217927535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20712338563103,20782604343085), powerIntervalFromScaled (57819022393/41115955200:ℚ) (20812764699897,20883840994138)⟩,⟨powerIntervalFromScaled (71246964030771281/200000000000000000:ℚ) (2204152578151,2209056927005), powerIntervalFromScaled (23864729652218839/62500000000000000:ℚ) (2440059720087,2445123545954)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5192292764599,5208071687755), powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841)⟩ ![
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (21778086815777,21857068306558), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21866624697126,21946341424245)⟩,⟨powerIntervalFromScaled (456108285450839271/1000000000000000000:ℚ) (3165883433958,3171239591375), powerIntervalFromScaled (481414479653435369/1000000000000000000:ℚ) (3426522881215,3431920926377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127168078843/102789888000:ℚ) (15802274172763,15835940809284), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15864554739632,15898644932654)⟩,⟨powerIntervalFromScaled (123355169505664631/1000000000000000000:ℚ) (466057868723,468162765972), powerIntervalFromScaled (141472978850560729/1000000000000000000:ℚ) (569689107569,572093198139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57819022393/41115955200:ℚ) (20812764699897,20883840994138), powerIntervalFromScaled (144872381951/102789888000:ℚ) (20913450700638,20985341887327)⟩,⟨powerIntervalFromScaled (359576073862839271/1000000000000000000:ℚ) (2234507668594,2239434540136), powerIntervalFromScaled (385314525961635369/1000000000000000000:ℚ) (2472699683802,2477782856080)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841), powerIntervalFromScaled (191/256:ℚ) (5311702564611,5327283562311)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21866624697126,21946341424245), powerIntervalFromScaled (592742969393/411159552000:ℚ) (21955354745062,22035809991041)⟩,⟨powerIntervalFromScaled (458220029674350841/1000000000000000000:ℚ) (3187381893748,3192742665730), powerIntervalFromScaled (96729805477395281/200000000000000000:ℚ) (3449850175963,3455250515131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15864554739632,15898644932654), powerIntervalFromScaled (127633820969/102789888000:ℚ) (15926966360384,15961482149740)⟩,⟨powerIntervalFromScaled (24756751348624719/200000000000000000:ℚ) (468432216720,470544323144), powerIntervalFromScaled (141986966075049159/1000000000000000000:ℚ) (572724084425,575136491316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (20913450700638,20985341887327), powerIntervalFromScaled (96798138613/68526592000:ℚ) (21014396652835,21087107117571)⟩,⟨powerIntervalFromScaled (362902630025550841/1000000000000000000:ℚ) (2264859846098,2269808631729), powerIntervalFromScaled (77755748007995281/200000000000000000:ℚ) (2505338804678,2510440689270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5311702564611,5327283562311), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (21955354745062,22035809991041), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856)⟩,⟨powerIntervalFromScaled (460310274567994543/1000000000000000000:ℚ) (3208706911497,3214072050222), powerIntervalFromScaled (485862020076982141/1000000000000000000:ℚ) (3473001908614,3478404295281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127633820969/102789888000:ℚ) (15926966360384,15961482149740), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437)⟩,⟨powerIntervalFromScaled (124240136564917859/1000000000000000000:ℚ) (470964740868,473084517182), powerIntervalFromScaled (142528563899805457/1000000000000000000:ℚ) (575927629151,578348788556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96798138613/68526592000:ℚ) (21014396652835,21087107117571), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611)⟩,⟨powerIntervalFromScaled (366214465345294543/1000000000000000000:ℚ) (2295206533162,2300176630812), powerIntervalFromScaled (392228291452482141/1000000000000000000:ℚ) (2537974470702,2543094440405)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (193/256:ℚ) (5432571643218,5447939661890)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856), powerIntervalFromScaled (594973757519/411159552000:ℚ) (22133391557808,22215333707508)⟩,⟨powerIntervalFromScaled (46237899365682659/100000000000000000:ℚ) (3229856713386,3235225977192), powerIntervalFromScaled (122013357266449853/250000000000000000:ℚ) (3495976221893,3501380416116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437), powerIntervalFromScaled (8539970873/6852659200:ℚ) (16052182907096,16087556020581)⟩,⟨powerIntervalFromScaled (31181084906725147/250000000000000000:ℚ) (473656395116,475784301249), powerIntervalFromScaled (14309780063947341/100000000000000000:ℚ) (579300765682,581731112567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611), powerIntervalFromScaled (291693719713/205579776000:ℚ) (21217068760815,21291430968008)⟩,⟨powerIntervalFromScaled (36951155665182659/100000000000000000:ℚ) (2325545183126,2330535997251), powerIntervalFromScaled (98915788778949853/250000000000000000:ℚ) (2570604099595,2575741534098)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5432571643218,5447939661890), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (22133391557808,22215333707508), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22222698430958,22305388974721)⟩,⟨powerIntervalFromScaled (232213080298913069/500000000000000000:ℚ) (3250829546469,3256202699796), powerIntervalFromScaled (245111612919024679/500000000000000000:ℚ) (3518771279250,3524177047596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8539970873/6852659200:ℚ) (16052182907096,16087556020581), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16114987904699,16150792751946)⟩,⟨powerIntervalFromScaled (62618198219725321/500000000000000000:ℚ) (476508178834,478644673840), powerIntervalFromScaled (71847352236686931/500000000000000000:ℚ) (582844559001,585284527013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291693719713/205579776000:ℚ) (21217068760815,21291430968008), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21318795090788,21393989777149)⟩,⟨powerIntervalFromScaled (186396940449263069/500000000000000000:ℚ) (2355873279478,2360884221060), powerIntervalFromScaled (199541653040424679/500000000000000000:ℚ) (2603225138189,2608379424066)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (195/256:ℚ) (5554902434637,5570042244912)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22222698430958,22305388974721), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22312197687376,22395639926127)⟩,⟨powerIntervalFromScaled (29153234323707417/62500000000000000:ℚ) (3271623678493,3277000491831), powerIntervalFromScaled (123092845504868549/250000000000000000:ℚ) (3541385264691,3546792380184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16114987904699,16150792751946), powerIntervalFromScaled (7562665013/6046464000:ℚ) (16177924099469,16214162732249)⟩,⟨powerIntervalFromScaled (31444084342081451/250000000000000000:ℚ) (479521136510,481666678476), powerIntervalFromScaled (9019956465411333/62500000000000000:ℚ) (586560114852,589010136214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21318795090788,21393989777149), powerIntervalFromScaled (292993023587/205579776000:ℚ) (21420781720604,21496813301243)⟩,⟨powerIntervalFromScaled (23503838447644917/62500000000000000:ℚ) (2386188335217,2391218821762), powerIntervalFromScaled (100622179882768549/250000000000000000:ℚ) (2635835061816,2641005592526)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5554902434637,5570042244912), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22312197687376,22395639926127), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266)⟩,⟨powerIntervalFromScaled (93691146663766679/200000000000000000:ℚ) (3292237397714,3297617647544), powerIntervalFromScaled (494497869375020147/1000000000000000000:ℚ) (3563816382594,3569224624657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562665013/6046464000:ℚ) (16177924099469,16214162732249), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16240991527088,16277666000148)⟩,⟨powerIntervalFromScaled (126344192636779853/1000000000000000000:ℚ) (482696357438,484851403390), powerIntervalFromScaled (28994325094373321/200000000000000000:ℚ) (590448579431,592909084851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (292993023587/205579776000:ℚ) (21420781720604,21496813301243), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21523028736948,21599901634321)⟩,⟨powerIntervalFromScaled (75862827328326679/200000000000000000:ℚ) (2416487892215,2421537347749), powerIntervalFromScaled (405879370780520147/1000000000000000000:ℚ) (2668431373717,2673617549596)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (197/256:ℚ) (5678697351988,5693593549992)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266), powerIntervalFromScaled (599435333771/411159552000:ℚ) (22491773565751,22576729115585)⟩,⟨powerIntervalFromScaled (58804760882831519/125000000000000000:ℚ) (3312669012733,3318052481471), powerIntervalFromScaled (124150664951958821/250000000000000000:ℚ) (3586062857548,3591472011946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16240991527088,16277666000148), powerIntervalFromScaled (129031047347/102789888000:ℚ) (16304190223185,16341302594240)⟩,⟨powerIntervalFromScaled (31734998081666179/250000000000000000:ℚ) (486034975371,488199981181), powerIntervalFromScaled (18206462291280981/125000000000000000:ℚ) (594511139068,596982557634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21523028736948,21599901634321), powerIntervalFromScaled (98097442487/68526592000:ℚ) (21625536226340,21703254870244)⟩,⟨powerIntervalFromScaled (47819002831969019/125000000000000000:ℚ) (2446769520619,2451837375680), powerIntervalFromScaled (102313808818433821/250000000000000000:ℚ) (2701011604489,2706212832744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5678697351988,5693593549992), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (599435333771/411159552000:ℚ) (22491773565751,22576729115585), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22581850295360,22667567470442)⟩,⟨powerIntervalFromScaled (236199392292052563/500000000000000000:ℚ) (3332916852318,3338303328262), powerIntervalFromScaled (124671431339466307/250000000000000000:ℚ) (3608122934184,3613532792968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129031047347/102789888000:ℚ) (16304190223185,16341302594240), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16367520223333,16405072553066)⟩,⟨powerIntervalFromScaled (31890941594933693/250000000000000000:ℚ) (489538168156,491713588447), powerIntervalFromScaled (73179774836247437/500000000000000000:ℚ) (598749019883,601231778962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98097442487/68526592000:ℚ) (21625536226340,21703254870244), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21728304275140,21806873102694)⟩,⟨powerIntervalFromScaled (192887525321502563/500000000000000000:ℚ) (2477030818261,2482116509897), powerIntervalFromScaled (103154072145766307/250000000000000000:ℚ) (2733573311524,2738789006225)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (199/256:ℚ) (5803958787689,5818595796310)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22581850295360,22667567470442), powerIntervalFromScaled (601666121897/411159552000:ℚ) (22672119623545,22758601743103)⟩,⟨powerIntervalFromScaled (47433780018191761/100000000000000000:ℚ) (3352979265242,3358368542510), powerIntervalFromScaled (125186759550162749/250000000000000000:ℚ) (3629994877016,3635405238469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16367520223333,16405072553066), powerIntervalFromScaled (43165596491/34263296000:ℚ) (16430981563051,16468975915108)⟩,⟨powerIntervalFromScaled (32053886149712251/250000000000000000:ℚ) (493207157353,495393445397), powerIntervalFromScaled (14709520702078239/100000000000000000:ℚ) (603163487438,605658012574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21728304275140,21806873102694), powerIntervalFromScaled (59118326267/41115955200:ℚ) (21831332969546,21910756425181)⟩,⟨powerIntervalFromScaled (38898319815991761/100000000000000000:ℚ) (2507269410097,2512372381855), powerIntervalFromScaled (103990626602112749/250000000000000000:ℚ) (2766114078493,2771343660565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5803958787689,5818595796310), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (601666121897/411159552000:ℚ) (22672119623545,22758601743103), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741)⟩,⟨powerIntervalFromScaled (29765944267507539/62500000000000000:ℚ) (3372854620132,3378246498609), powerIntervalFromScaled (502786570645199159/1000000000000000000:ℚ) (3651676970280,3657087638857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43165596491/34263296000:ℚ) (16430981563051,16468975915108), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789)⟩,⟨powerIntervalFromScaled (128895356650000841/1000000000000000000:ℚ) (497043207830,499240815454), powerIntervalFromScaled (9241168610579961/62500000000000000:ℚ) (607755846363,610262561174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59118326267/41115955200:ℚ) (21831332969546,21910756425181), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045)⟩,⟨powerIntervalFromScaled (24511027680013789/62500000000000000:ℚ) (2537482947665,2542602649587), powerIntervalFromScaled (419293864575599159/1000000000000000000:ℚ) (2798631514832,2803874412046)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (201/256:ℚ) (5930689113841,5945051183980)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741), powerIntervalFromScaled (603896910023/411159552000:ℚ) (22853236290013,22941258274441)⟩,⟨powerIntervalFromScaled (23907534171287969/50000000000000000:ℚ) (3392541305307,3397935590582), powerIntervalFromScaled (100960859026828707/200000000000000000:ℚ) (3673167517799,3678578304068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789), powerIntervalFromScaled (129962531599/102789888000:ℚ) (16558298402999,16597183002474)⟩,⟨powerIntervalFromScaled (25920646412511293/200000000000000000:ℚ) (501047627336,503257004821), powerIntervalFromScaled (7432502459297031/50000000000000000:ℚ) (612527439983,615046766055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045), powerIntervalFromScaled (296890935209/205579776000:ℚ) (22038172639155,22119318713449)⟩,⟨powerIntervalFromScaled (19767738129647969/50000000000000000:ℚ) (2567669108554,2572804997165), powerIntervalFromScaled (84522067806988707/200000000000000000:ℚ) (2831123255249,2836378902211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5930689113841,5945051183980), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (603896910023/411159552000:ℚ) (22853236290013,22941258274441), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22944083735272,23032880649198)⟩,⟨powerIntervalFromScaled (48002450028809113/100000000000000000:ℚ) (3412037728625,3417434231939), powerIntervalFromScaled (506800184241064271/1000000000000000000:ℚ) (3694464842816,3699875563406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129962531599/102789888000:ℚ) (16558298402999,16597183002474), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16622153973997,16661486804472)⟩,⟨powerIntervalFromScaled (130339200231535729/1000000000000000000:ℚ) (505221766073,507443362048), powerIntervalFromScaled (14946928841330887/100000000000000000:ℚ) (617479649916,620012006696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296890935209/205579776000:ℚ) (22038172639155,22119318713449), powerIntervalFromScaled (148770293573/102789888000:ℚ) (22141983785950,22223997865389)⟩,⟨powerIntervalFromScaled (39851813520229113/100000000000000000:ℚ) (2597825595904,2602977134203), powerIntervalFromScaled (425911905860164271/1000000000000000000:ℚ) (2863586959246,2868854797387)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (203/256:ℚ) (6058890682602,6072961894399)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22944083735272,23032880649198), powerIntervalFromScaled (606127698149/411159552000:ℚ) (23035123993058,23124699173914)⟩,⟨powerIntervalFromScaled (481876533657719169/1000000000000000000:ℚ) (3431342317349,3436740855533), powerIntervalFromScaled (254387105335037537/500000000000000000:ℚ) (3715567287865,3720977765402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16622153973997,16661486804472), powerIntervalFromScaled (5217130949/4111595520:ℚ) (16686141026097,16725924163031)⟩,⟨powerIntervalFromScaled (65551645209112463/500000000000000000:ℚ) (509567016228,511801277572), powerIntervalFromScaled (150316442469780831/1000000000000000000:ℚ) (622613895671,625159700361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (22141983785950,22223997865389), powerIntervalFromScaled (5846867433/4030976000:ℚ) (22246055921533,22328942479686)⟩,⟨powerIntervalFromScaled (401666538725519169/1000000000000000000:ℚ) (2627950137909,2633116795356), powerIntervalFromScaled (214599270623637537/500000000000000000:ℚ) (2896020310664,2901299788227)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6058890682602,6072961894399), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (606127698149/411159552000:ℚ) (23035123993058,23124699173914), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405)⟩,⟨powerIntervalFromScaled (120926689611275863/250000000000000000:ℚ) (3450453517996,3455853913414), powerIntervalFromScaled (255363173627077531/500000000000000000:ℚ) (3736473214626,3741883277678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5217130949/4111595520:ℚ) (16686141026097,16725924163031), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16750259594550,16790495116345)⟩,⟨powerIntervalFromScaled (65947765875922469/500000000000000000:ℚ) (514084811510,516332183244), powerIntervalFromScaled (37797884562749137/250000000000000000:ℚ) (627931634229,630491301678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4030976000:ℚ) (22246055921533,22328942479686), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22350389131302,22434152648995)⟩,⟨powerIntervalFromScaled (101199987823150863/250000000000000000:ℚ) (2658040487347,2663221739855), powerIntervalFromScaled (216235110756577531/500000000000000000:ℚ) (2928421017231,2933711589256)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (205/256:ℚ) (6188565826552,6202330090589)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405), powerIntervalFromScaled (24334339451/16446382080:ℚ) (23217783159242,23308924904396)⟩,⟨powerIntervalFromScaled (485515149679369059/1000000000000000000:ℚ) (3469369796200,3474771876691), powerIntervalFromScaled (512656566954310457/1000000000000000000:ℚ) (3757181003796,3762590486812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16750259594550,16790495116345), powerIntervalFromScaled (43631338617/34263296000:ℚ) (16814509714550,16855199702550)⟩,⟨powerIntervalFromScaled (132715953230289543/1000000000000000000:ℚ) (518776626659,521037551840), powerIntervalFromScaled (152094602530630941/1000000000000000000:ℚ) (633434359617,636008302207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22350389131302,22434152648995), powerIntervalFromScaled (299489542957/205579776000:ℚ) (22454983500495,22539628465798)⟩,⟨powerIntervalFromScaled (407918351144569059/1000000000000000000:ℚ) (2688094421119,2693289751038), powerIntervalFromScaled (435726923094510457/1000000000000000000:ℚ) (2960786810132,2966087938449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6188565826552,6202330090589), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (24334339451/16446382080:ℚ) (23217783159242,23308924904396), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23309402173946,23401332225523)⟩,⟨powerIntervalFromScaled (487301682507104043/1000000000000000000:ℚ) (3488089636579,3493493235395), powerIntervalFromScaled (64320605357232189/125000000000000000:ℚ) (3777689054947,3783097798202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43631338617/34263296000:ℚ) (16814509714550,16855199702550), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16878891421239,16920037959722)⟩,⟨powerIntervalFromScaled (16695572965280311/125000000000000000:ℚ) (523643976956,525918896568), powerIntervalFromScaled (153025661962095957/1000000000000000000:ℚ) (639123602469,641712230009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (299489542957/205579776000:ℚ) (22454983500495,22539628465798), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22559839114196,22645370022411)⟩,⟨powerIntervalFromScaled (411021716632404043/1000000000000000000:ℚ) (2718109739802,2723318635909), powerIntervalFromScaled (54871077818332189/125000000000000000:ℚ) (2993115443594,2998426596803)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (207/256:ℚ) (6319716859045,6333157917537)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23309402173946,23401332225523), powerIntervalFromScaled (610589274401/411159552000:ℚ) (23401214213792,23493935927333)⟩,⟨powerIntervalFromScaled (489066332191870047/1000000000000000000:ℚ) (3506611542612,3512016498362), powerIntervalFromScaled (516451148177745897/1000000000000000000:ℚ) (3797995786411,3803403635944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16878891421239,16920037959722), powerIntervalFromScaled (131359757977/102789888000:ℚ) (16943404749708,16985009925885)⟩,⟨powerIntervalFromScaled (134441451967054103/1000000000000000000:ℚ) (528688417699,530977770545), powerIntervalFromScaled (153984743078829953/1000000000000000000:ℚ) (645000929579,647604649190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22559839114196,22645370022411), powerIntervalFromScaled (300788846831/205579776000:ℚ) (22664956057330,22751377410981)⟩,⟨powerIntervalFromScaled (414110026216870047/1000000000000000000:ℚ) (2748084267233,2753306224713), powerIntervalFromScaled (442195296542545897/1000000000000000000:ℚ) (3025404694481,3030725347940)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6319716859045,6333157917537), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (610589274401/411159552000:ℚ) (23401214213792,23493935927333), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285)⟩,⟨powerIntervalFromScaled (245404537056199/500000000000000:ℚ) (3524934036502,3530340193090), powerIntervalFromScaled (103663091250170879/200000000000000000:ℚ) (3818099635148,3823506442700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131359757977/102789888000:ℚ) (16943404749708,16985009925885), powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002)⟩,⟨powerIntervalFromScaled (27069317315489121/200000000000000000:ℚ) (533911543696,536215766285), powerIntervalFromScaled (77485936148001/500000000000000:ℚ) (651067943447,653687159448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300788846831/205579776000:ℚ) (22664956057330,22751377410981), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487)⟩,⟨powerIntervalFromScaled (208591629233099/500000000000000:ℚ) (2778015850076,2783250370514), powerIntervalFromScaled (89081384374210879/200000000000000000:ℚ) (3057652361895,3062981997705)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23677809013243,23772925891014)⟩,⟨powerIntervalFromScaled (60626113982295373/125000000000000000:ℚ) (3464071098444,3469472722244), powerIntervalFromScaled (264738529681969913/500000000000000000:ℚ) (3939163084300,3944560356581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17137734815880,17180728457678)⟩,⟨powerIntervalFromScaled (64871341984830087/500000000000000000:ℚ) (501837702426,504049396528), powerIntervalFromScaled (20438505976929627/125000000000000000:ℚ) (704276798639,707028434759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22981875710243,23070995487392)⟩,⟨powerIntervalFromScaled (51590052519007873/125000000000000000:ℚ) (2734584109469,2739800244083), powerIntervalFromScaled (229642009500869913/500000000000000000:ℚ) (3198231244678,3203594264413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23677809013243,23772925891014), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624)⟩,⟨powerIntervalFromScaled (488302008804378061/1000000000000000000:ℚ) (3498585319679,3503989705119), powerIntervalFromScaled (6664184734207941/12500000000000000:ℚ) (3979096420137,3984489339517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17137734815880,17180728457678), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17267946943146,17311876718340)⟩,⟨powerIntervalFromScaled (1645847061147059/12500000000000000:ℚ) (512784663434,515028268231), powerIntervalFromScaled (165705410931921939/1000000000000000000:ℚ) (718186895008,720972153464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22981875710243,23070995487392), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23194463675986,23285405046640)⟩,⟨powerIntervalFromScaled (418708678504378061/1000000000000000000:ℚ) (2792910774036,2798151369192), powerIntervalFromScaled (5821063349227941/12500000000000000:ℚ) (3263748190725,3269123640808)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24049307633922,24147665314636)⟩,⟨powerIntervalFromScaled (491506968110480233/1000000000000000000:ℚ) (3532279911278,3537686509955), powerIntervalFromScaled (134176027580295571/250000000000000000:ℚ) (4018187826326,4023575914083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17267946943146,17311876718340), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17398686395189,17443560722686)⟩,⟨powerIntervalFromScaled (33426587218454429/250000000000000000:ℚ) (524458481561,526735736478), powerIntervalFromScaled (168015501617819767/1000000000000000000:ℚ) (732903382970,735723780938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23194463675986,23285405046640), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23408098984491,23500880131109)⟩,⟨powerIntervalFromScaled (424636171666180233/1000000000000000000:ℚ) (2851028970288,2856292157007), powerIntervalFromScaled (118006397992120571/250000000000000000:ℚ) (3329059928717,3334445845806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24049307633922,24147665314636), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185)⟩,⟨powerIntervalFromScaled (494623598668146507/1000000000000000000:ℚ) (3565144037305,3570552339530), powerIntervalFromScaled (540184846046190079/1000000000000000000:ℚ) (4056425567139,4061808388040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17398686395189,17443560722686), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523)⟩,⟨powerIntervalFromScaled (135858659420009921/1000000000000000000:ℚ) (536873697035,539186319079), powerIntervalFromScaled (170438525205153493/1000000000000000000:ℚ) (748440752892,751297778150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23408098984491,23500880131109), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059)⟩,⟨powerIntervalFromScaled (430502733725046507/1000000000000000000:ℚ) (2908922510922,2914206469909), powerIntervalFromScaled (478305410233590079/1000000000000000000:ℚ) (3394149841000,3399544315493)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24423901395922,24525554143026)⟩,⟨powerIntervalFromScaled (19906068443404743/40000000000000000:ℚ) (3597167149967,3602576683783), powerIntervalFromScaled (21743071188161217/40000000000000000:ℚ) (4093798190163,4099175351486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17661748383060,17708537164774)⟩,⟨powerIntervalFromScaled (5524996724846783/40000000000000000:ℚ) (550045430120,552395111932), powerIntervalFromScaled (6918987410547257/40000000000000000:ℚ) (764813997425,767709106386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23838514308006,23935029782157)⟩,⟨powerIntervalFromScaled (17452328014812743/40000000000000000:ℚ) (2966575534414,2971878495756), powerIntervalFromScaled (19380973744685217/40000000000000000:ℚ) (3459001621146,3464402796861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24423901395922,24525554143026), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24612359999274,24715680717550)⟩,⟨powerIntervalFromScaled (500591117654163649/1000000000000000000:ℚ) (3628338986519,3633749316708), powerIntervalFromScaled (34179981682377691/62500000000000000:ℚ) (4130294523269,4135665673812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17661748383060,17708537164774), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17794071471559,17841830201486)⟩,⟨powerIntervalFromScaled (8781584043022309/62500000000000000:ℚ) (563989361518,566377769375), powerIntervalFromScaled (175624183632036351/1000000000000000000:ℚ) (782038596360,784973212081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23838514308006,23935029782157), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497)⟩,⟨powerIntervalFromScaled (442052408862563649/1000000000000000000:ℚ) (3023972494719,3029292737569), powerIntervalFromScaled (30667638419546441/62500000000000000:ℚ) (3523599264620,3529005338465)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24612359999274,24715680717550), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24801593638641,24906596000786)⟩,⟨powerIntervalFromScaled (1258604080808349/2500000000000000:ℚ) (3658649566364,3664060293444), powerIntervalFromScaled (550093425109243287/1000000000000000000:ℚ) (4165903671749,4171268500838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17794071471559,17841830201486), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17926922990187,17975660179831)⟩,⟨powerIntervalFromScaled (143000156986256713/1000000000000000000:ℚ) (578721712668,581150484438), powerIntervalFromScaled (445968051120401/2500000000000000:ℚ) (800130501406,803106011569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24273127013139,24373450227615)⟩,⟨powerIntervalFromScaled (1119337995013349/2500000000000000:ℚ) (3081098151587,3086434003832), powerIntervalFromScaled (496778847792143287/1000000000000000000:ℚ) (3587927059965,3593336281586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24801593638641,24906596000786), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414)⟩,⟨powerIntervalFromScaled (101240614133417127/200000000000000000:ℚ) (3688089188328,3693499947551), powerIntervalFromScaled (553217733465257311/1000000000000000000:ℚ) (4200615015633,4205973252115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17926922990187,17975660179831), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116)⟩,⟨powerIntervalFromScaled (145609571064542689/1000000000000000000:ℚ) (594259226060,596729969111), powerIntervalFromScaled (36252798835662873/200000000000000000:ℚ) (819106120976,822123875833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24273127013139,24373450227615), powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514)⟩,⟨powerIntervalFromScaled (90671281623377127/200000000000000000:ℚ) (3137937561429,3143287399340), powerIntervalFromScaled (502814068775257311/1000000000000000000:ℚ) (3651969580481,3657380251906)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414), powerIntervalFromScaled (315890880799/205579776000:ℚ) (25182387681204,25290794490773)⟩,⟨powerIntervalFromScaled (508875249857753433/1000000000000000000:ℚ) (3716648428119,3722058888452), powerIntervalFromScaled (556252432909772417/1000000000000000000:ℚ) (4234418207162,4239769618400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18194212414234,18244932149787)⟩,⟨powerIntervalFromScaled (148333801188827583/1000000000000000000:ℚ) (610619145639,613133434710), powerIntervalFromScaled (184254701645746567/1000000000000000000:ℚ) (838982305016,842043615315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24711942394128,24816147213679)⟩,⟨powerIntervalFromScaled (458915881003153433/1000000000000000000:ℚ) (3194476068701,3199838316576), powerIntervalFromScaled (508787705200372417/1000000000000000000:ℚ) (3715711676359,3721122151625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (25182387681204,25290794490773), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25373948909177,25484078592869)⟩,⟨powerIntervalFromScaled (102291597727742979/200000000000000000:ℚ) (3744318135945,3749727999052), powerIntervalFromScaled (139799331517884033/250000000000000000:ℚ) (4267303168409,4272647559261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18194212414234,18244932149787), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18328650865849,18380374733433)⟩,⟨powerIntervalFromScaled (37793264968015967/250000000000000000:ℚ) (627819197424,630378572451), powerIntervalFromScaled (37471907611657021/200000000000000000:ℚ) (859776329957,862882464843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24711942394128,24816147213679), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102)⟩,⟨powerIntervalFromScaled (92882691986222979/200000000000000000:ℚ) (3250699297776,3256072427563), powerIntervalFromScaled (128674896548709033/250000000000000000:ℚ) (3779138467224,3784547151996)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25373948909177,25484078592869), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687)⟩,⟨powerIntervalFromScaled (248560318139884473/500000000000000000:ℚ) (3591544318149,3596953666148), powerIntervalFromScaled (581538771786461819/1000000000000000000:ℚ) (4519395867283,4524674277694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18328650865849,18380374733433), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760)⟩,⟨powerIntervalFromScaled (140475645006238181/1000000000000000000:ℚ) (563814706683,566202632645), powerIntervalFromScaled (103704584026515527/500000000000000000:ℚ) (997868945833,1001254757726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313)⟩,⟨powerIntervalFromScaled (226509259293084473/500000000000000000:ℚ) (3134511650425,3139860688512), powerIntervalFromScaled (543059265549061819/1000000000000000000:ℚ) (4088089142392,4093467200832)⟩⟩])

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26147964763885,26265124432594)⟩,⟨powerIntervalFromScaled (50150171686611849/100000000000000000:ℚ) (3638013022606,3643423519755), powerIntervalFromScaled (18348002975124811/31250000000000000:ℚ) (4583269787974,4588528152932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18871702604878,18927529259900)⟩,⟨powerIntervalFromScaled (4581981939543939/31250000000000000:ℚ) (600331257826,602818239603), powerIntervalFromScaled (21452680547248151/100000000000000000:ℚ) (1048438013918,1051918978376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859)⟩,⟨powerIntervalFromScaled (46336723092611849/100000000000000000:ℚ) (3239975634507,3245346799833), powerIntervalFromScaled (135446128205687/244140625000000:ℚ) (4218087968683,4223442726885)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26147964763885,26265124432594), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541)⟩,⟨powerIntervalFromScaled (505521339908592653/1000000000000000000:ℚ) (3680814313115,3686225096631), powerIntervalFromScaled (296185639622263199/500000000000000000:ℚ) (4643268079766,4648506423932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18871702604878,18927529259900), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303)⟩,⟨powerIntervalFromScaled (76617263789636801/500000000000000000:ℚ) (640402092762,642994010021), powerIntervalFromScaled (222104875992107347/1000000000000000000:ℚ) (1103142520068,1106722378146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706)⟩,⟨powerIntervalFromScaled (473465059504292653/1000000000000000000:ℚ) (3343944549036,3349332586685), powerIntervalFromScaled (283133001880513199/500000000000000000:ℚ) (4346566196155,4351892140719)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26934433643245,27058846551967)⟩,⟨powerIntervalFromScaled (101835626581982583/200000000000000000:ℚ) (3719889937806,3725300343786), powerIntervalFromScaled (597242814865923361/1000000000000000000:ℚ) (4699320752801,4704539363319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19423243965520,19483312510231)⟩,⟨powerIntervalFromScaled (160310589307676639/1000000000000000000:ℚ) (684190740364,686893109719), powerIntervalFromScaled (46028972359797417/200000000000000000:ℚ) (1162137978619,1165820014911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706), powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649)⟩,⟨powerIntervalFromScaled (96662164667582583/200000000000000000:ℚ) (3446316309195,3451716315783), powerIntervalFromScaled (577493950534123361/1000000000000000000:ℚ) (4473415841603,4478707861852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26934433643245,27058846551967), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27332346033269,27460469975058)⟩,⟨powerIntervalFromScaled (512470745344157883/1000000000000000000:ℚ) (3755185891739,3760595437957), powerIntervalFromScaled (601749217297126617/1000000000000000000:ℚ) (4751361869053,4756561278594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19423243965520,19483312510231), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917)⟩,⟨powerIntervalFromScaled (167853210016973383/1000000000000000000:ℚ) (731866408830,734684345109), powerIntervalFromScaled (238648222428342117/1000000000000000000:ℚ) (1225584937932,1229371945615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881)⟩,⟨powerIntervalFromScaled (492903361769357883/1000000000000000000:ℚ) (3546992601677,3552400018316), powerIntervalFromScaled (588469901079426617/1000000000000000000:ℚ) (4598532462706,4603785843515)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27332346033269,27460469975058), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (238927301663337231/500000000000000000:ℚ) (3389463939508,3394857859657), powerIntervalFromScaled (323343810193672269/500000000000000000:ℚ) (5280140750598,5285099086379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (73658799502377731/500000000000000000:ℚ) (604500022560,606998100612), powerIntervalFromScaled (142579820051262769/500000000000000000:ℚ) (1590891798754,1595195848306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (232349144582687231/500000000000000000:ℚ) (3253620694834,3258994350770), powerIntervalFromScaled (323343810193672269/500000000000000000:ℚ) (5280140750598,5285099086379)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T18Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T18Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T18Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T18Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T18Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T18Pack4Fast.wy smallRowParametersB5T18Pack4Fast.wz smallRowParametersB5T18Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T19Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7876444273129/8000000000000:ℚ),(4924164273129/8000000000000:ℚ),(-196247/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (379754819/3212184000:ℚ) (99320344878,101463815596)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487947205714563229/500000000000000000:ℚ) (9648813567826,9649320556977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (99320344878,101463815596), powerIntervalFromScaled (3002232961/12848736000:ℚ) (432654677110,438990945889)⟩,⟨powerIntervalFromScaled (829708121865481199/1000000000000000000:ℚ) (7607048720738,7610107246179), powerIntervalFromScaled (49110433456566061/50000000000000000:ℚ) (9740418260755,9740794786361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451), powerIntervalFromScaled (1776981197/6424368000:ℚ) (622875475765,630932222132)⟩,⟨powerIntervalFromScaled (810513994241181199/1000000000000000000:ℚ) (7350612846053,7353938890717), powerIntervalFromScaled (48441605695291061/50000000000000000:ℚ) (9546682770371,9547333708978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126)⟩,⟨powerIntervalFromScaled (770130052641781199/1000000000000000000:ℚ) (6820295223678,6824132291018), powerIntervalFromScaled (47462294894231061/50000000000000000:ℚ) (9265251396832,9266290651644)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (432654677110,438990945889), powerIntervalFromScaled (7487679607/25697472000:ℚ) (696990404314,705638439001)⟩,⟨powerIntervalFromScaled (920240811100606601/1000000000000000000:ℚ) (8853428508767,8855013267344), powerIntervalFromScaled (39719974495479221/40000000000000000:ℚ) (9897599713208,9897749441264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (622875475765,630932222132), powerIntervalFromScaled (1401204777/4282912000:ℚ) (895131642500,905189035922)⟩,⟨powerIntervalFromScaled (900285751408506601/1000000000000000000:ℚ) (8573574920505,8575514404669), powerIntervalFromScaled (38959091300859221/40000000000000000:ℚ) (9621055069466,9621601340878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029)⟩,⟨powerIntervalFromScaled (846902240997806601/1000000000000000000:ℚ) (7839120977060,7841926446230), powerIntervalFromScaled (37354947417043221/40000000000000000:ℚ) (9046251703567,9047584469871)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (696990404314,705638439001), powerIntervalFromScaled (968151347/3023232000:ℚ) (854710503389,864498657492)⟩,⟨powerIntervalFromScaled (118593167893720243/125000000000000000:ℚ) (9258094102462,9259143070828), powerIntervalFromScaled (492587246870137381/500000000000000000:ℚ) (9783539983304,9783854656475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (895131642500,905189035922), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1051261113536,1062281743294)⟩,⟨powerIntervalFromScaled (116120879321195243/125000000000000000:ℚ) (8976700235687,8978124598159), powerIntervalFromScaled (482680184960837381/500000000000000000:ℚ) (9496603101759,9497324040868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468)⟩,⟨powerIntervalFromScaled (108549017169020243/125000000000000000:ℚ) (8132267241467,8134738675596), powerIntervalFromScaled (456131416202737381/500000000000000000:ℚ) (8741201570796,8742930164419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (854710503389,864498657492), powerIntervalFromScaled (747574441/2141456000:ℚ) (1029821192526,1040716336682)⟩,⟨powerIntervalFromScaled (7598978656091087/8000000000000000:ℚ) (9274211079342,9275238163043), powerIntervalFromScaled (246439761005020163/250000000000000000:ℚ) (9792046205994,9792348645131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1051261113536,1062281743294), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904)⟩,⟨powerIntervalFromScaled (7445241648713487/8000000000000000:ℚ) (9000610728394,9002003690730), powerIntervalFromScaled (241525995751345163/250000000000000000:ℚ) (9507322631142,9508028619211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298)⟩,⟨powerIntervalFromScaled (6899383789198287/8000000000000000:ℚ) (8050498806299,8053064998636), powerIntervalFromScaled (226452678664245163/250000000000000000:ℚ) (8650772158004,8652615112548)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1029821192526,1040716336682), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1222564481753,1234517833596)⟩,⟨powerIntervalFromScaled (236747540021828061/250000000000000000:ℚ) (9233011101386,9234094047118), powerIntervalFromScaled (491197258933550999/500000000000000000:ℚ) (9743118639356,9743491299834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1404327022826,1417147839751)⟩,⟨powerIntervalFromScaled (232181789867953061/250000000000000000:ℚ) (8973304392736,8974733207179), powerIntervalFromScaled (481641192314200999/500000000000000000:ℚ) (9466668337507,9467430933960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2165345536360,2180737902593)⟩,⟨powerIntervalFromScaled (213092038296903061/250000000000000000:ℚ) (7913357810614,7916080186596), powerIntervalFromScaled (447661134833450999/500000000000000000:ℚ) (8504410561318,8506435664234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1222564481753,1234517833596), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1433166087125,1446114089805)⟩,⟨powerIntervalFromScaled (470058613490742959/500000000000000000:ℚ) (9134999493092,9136214243603), powerIntervalFromScaled (121887943396621099/125000000000000000:ℚ) (9637359407523,9637882620178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1404327022826,1417147839751), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984)⟩,⟨powerIntervalFromScaled (461604523431792959/500000000000000000:ℚ) (8895298796423,8896829355891), powerIntervalFromScaled (119615911633208599/125000000000000000:ℚ) (9375305447454,9376194323949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2165345536360,2180737902593), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557)⟩,⟨powerIntervalFromScaled (419125232303142959/500000000000000000:ℚ) (7722069590022,7725003974150), powerIntervalFromScaled (110103180214033599/125000000000000000:ℚ) (8303424143767,8305693337773)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1433166087125,1446114089805), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1908778570145,1923469862076)⟩,⟨powerIntervalFromScaled (452250509332979441/500000000000000000:ℚ) (8632452645282,8634318598915), powerIntervalFromScaled (777392106819893/800000000000000:ℚ) (9588695053039,9589286970113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035)⟩,⟨powerIntervalFromScaled (445766246885029441/500000000000000000:ℚ) (8451721264009,8453811037407), powerIntervalFromScaled (763920796132453/800000000000000:ℚ) (9346233918450,9347162703604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307)⟩,⟨powerIntervalFromScaled (393971743371429441/500000000000000000:ℚ) (7052664781548,7056285120228), powerIntervalFromScaled (696143103721813/800000000000000:ℚ) (8156793847459,8159236622809)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1908778570145,1923469862076), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (468406071492862769/500000000000000000:ℚ) (9087985658878,9089263086260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (461940414563562769/500000000000000000:ℚ) (8904783736541,8906301977964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (410234340265312769/500000000000000000:ℚ) (7483260233256,7486449508925)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (306420629/377904000:ℚ) (6357741465668,6371086455143)⟩,⟨powerIntervalFromScaled (4905813544857/10000000000000:ℚ) (3522538161803,3527944169339), powerIntervalFromScaled (219162799575971939/250000000000000000:ℚ) (8245835356594,8248173181393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924)⟩,⟨powerIntervalFromScaled (1344904420019/2500000000000:ℚ) (4031990599860,4037376847834), powerIntervalFromScaled (219162799575971939/250000000000000000:ℚ) (8245835356594,8248173181393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202)⟩,⟨powerIntervalFromScaled (1406620850899/5000000000000:ℚ) (1559639685616,1563904786238), powerIntervalFromScaled (182492453109071939/250000000000000000:ℚ) (6305590807196,6309865937833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6357741465668,6371086455143), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930)⟩,⟨powerIntervalFromScaled (22964821287004837/250000000000000000:ℚ) (302590102081,304149734492), powerIntervalFromScaled (745998636978818801/1000000000000000000:ℚ) (6509481871617,6513590582220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (54314708978279837/250000000000000000:ℚ) (1068058070524,1071574975941), powerIntervalFromScaled (793491293254618801/1000000000000000000:ℚ) (7125536870668,7129086909013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (536063335624618801/1000000000000000000:ℚ) (4011161114641,4016550112244)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13686408563495,13706400097467)⟩,⟨powerIntervalFromScaled (4688847905886771/500000000000000000:ℚ) (10687719424,10795723733), powerIntervalFromScaled (44636328236178213/100000000000000000:ℚ) (3067276051090,3072608270395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182)⟩,⟨powerIntervalFromScaled (92968380470136771/500000000000000000:ℚ) (850227504505,853313148562), powerIntervalFromScaled (57146792164968213/100000000000000000:ℚ) (4405191715674,4410502648168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16764766900527,16805104937425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150246394092013229/500000000000000000:ℚ) (1717774578452,1722227658585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13686408563495,13706400097467), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (366584343588705457/1000000000000000000:ℚ) (2298603717677,2303576164245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182), powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006)⟩,⟨powerIntervalFromScaled (88902136110619603/1000000000000000000:ℚ) (288425827886,289932881757), powerIntervalFromScaled (542124418850005457/1000000000000000000:ℚ) (4077782631417,4083162279738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16764766900527,16805104937425), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (491168060894380397/1000000000000000000:ℚ) (3528712044032,3534118430795)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863), powerIntervalFromScaled (34185525937/25697472000:ℚ) (18471259437609,18524053510392)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85100826076701/500000000000000:ℚ) (746917272095,749770727122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833)⟩,⟨powerIntervalFromScaled (37399410525425147/250000000000000000:ℚ) (618256680008,620791076057), powerIntervalFromScaled (202203684179351/500000000000000:ℚ) (2654264533547,2659443982163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22059520395124,22140844779295)⟩,⟨powerIntervalFromScaled (85757573573799/500000000000000:ℚ) (755377594568,758250818483), powerIntervalFromScaled (120151134061124853/250000000000000000:ℚ) (3418079988898,3423477146336)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (34185525937/25697472000:ℚ) (18471259437609,18524053510392), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20237381945579,20303845588595)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (91284514561019913/500000000000000000:ℚ) (827760750401,830797556799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325)⟩,⟨powerIntervalFromScaled (60402065302480087/500000000000000000:ℚ) (452004833715,454066693863), powerIntervalFromScaled (78688520327542873/200000000000000000:ℚ) (2549494735578,2554620941475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22059520395124,22140844779295), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581)⟩,⟨powerIntervalFromScaled (46399149263077127/200000000000000000:ℚ) (1175856843139,1179561999750), powerIntervalFromScaled (280877952660319913/500000000000000000:ℚ) (4295939730097,4301277704098)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20237381945579,20303845588595), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22090024066479,22171603404601)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (244333324292572417/1000000000000000000:ℚ) (1268596463417,1272451866321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191)⟩,⟨powerIntervalFromScaled (96016571348427583/1000000000000000000:ℚ) (322863419353,324496616105), powerIntervalFromScaled (386626855000207347/1000000000000000000:ℚ) (2485048191236,2490138517087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302)⟩,⟨powerIntervalFromScaled (290505618787592653/1000000000000000000:ℚ) (1634778706802,1639135930579), powerIntervalFromScaled (641140254662672417/1000000000000000000:ℚ) (5213912807327,5218905767008)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22090024066479,22171603404601), powerIntervalFromScaled (25262373433/17131648000:ℚ) (23048956466272,23138650043309)⟩,⟨powerIntervalFromScaled (28029787667557883/1000000000000000000:ℚ) (53159698510,53570447531), powerIntervalFromScaled (205223164000123361/1000000000000000000:ℚ) (982497992247,985854142316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309)⟩,⟨powerIntervalFromScaled (154417706199876639/1000000000000000000:ℚ) (647659752372,650270273463), powerIntervalFromScaled (309624536665942117/1000000000000000000:ℚ) (1794794009933,1799330757638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27069559238422,27195229288843)⟩,⟨powerIntervalFromScaled (421392327432457883/1000000000000000000:ℚ) (2819176475937,2824427499057), powerIntervalFromScaled (610881088553523361/1000000000000000000:ℚ) (4857375168537,4862532882763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/17131648000:ℚ) (23048956466272,23138650043309), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (24757823313487231/500000000000000000:ℚ) (122361818382,123156277745), powerIntervalFromScaled (116075984994972269/500000000000000000:ℚ) (1177017119301,1180724220471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (73658799502377731/500000000000000000:ℚ) (604500022560,606998100612), powerIntervalFromScaled (153604063601812769/500000000000000000:ℚ) (1774309205668,1778824183850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27069559238422,27195229288843), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (225787961920987231/500000000000000000:ℚ) (3119898345406,3125243909933), powerIntervalFromScaled (323343810193672269/500000000000000000:ℚ) (5280140750598,5285099086379)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T19Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T19Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (49037531/100380750:ℚ) (2128025483747,2143325065214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105609102487024853/250000000000000000:ℚ) (2829416302897,2834671293753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (120138137/321218400:ℚ) (1195148397449,1206960420655)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2128025483747,2143325065214), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (145383350958194543/1000000000000000000:ℚ) (592907052865,595374167320), powerIntervalFromScaled (331279873033413229/500000000000000000:ℚ) (5471090587296,5475942316472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1195148397449,1206960420655), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (276031169896794543/1000000000000000000:ℚ) (1516836078072,1521046334066), powerIntervalFromScaled (377923727348313229/500000000000000000:ℚ) (6635778812033,6639779713393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (214437714625794543/1000000000000000000:ℚ) (1047800155304,1051279942283), powerIntervalFromScaled (367603766632613229/500000000000000000:ℚ) (6371989340972,6376211323921)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4207067789443,4223965336603)⟩,⟨powerIntervalFromScaled (451210682794081199/1000000000000000000:ℚ) (3116201939716,3121546609687), powerIntervalFromScaled (141380179109436877/250000000000000000:ℚ) (4338187264332,4343515259933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (713423611/1284873600:ℚ) (2806028492873,2822586148063)⟩,⟨powerIntervalFromScaled (591348601648081199/1000000000000000000:ℚ) (4631528132497,4636770484257), powerIntervalFromScaled (174014378672811877/250000000000000000:ℚ) (5881076291354,5885666473482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388)⟩,⟨powerIntervalFromScaled (516229151015581199/1000000000000000000:ℚ) (3795604116014,3801012079114), powerIntervalFromScaled (158637177117886877/250000000000000000:ℚ) (5135564685766,5140597008800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4207067789443,4223965336603), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4714365312547,4730806252386)⟩,⟨powerIntervalFromScaled (115983725675574551/250000000000000000:ℚ) (3245792774452,3251165011880), powerIntervalFromScaled (28571696233741061/50000000000000000:ℚ) (4404807761568,4410118796126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2806028492873,2822586148063), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969)⟩,⟨powerIntervalFromScaled (153411949685999551/250000000000000000:ℚ) (4889640605448,4894784951415), powerIntervalFromScaled (35576892716591061/50000000000000000:ℚ) (6073693863629,6078146485343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040)⟩,⟨powerIntervalFromScaled (130910312559224551/250000000000000000:ℚ) (3875715781735,3881118744040), powerIntervalFromScaled (31823445760936061/50000000000000000:ℚ) (5158349667487,5163370722867)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4714365312547,4730806252386), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4979674584637,4995774311289)⟩,⟨powerIntervalFromScaled (491227223871806601/1000000000000000000:ℚ) (3529334803563,3534741227697), powerIntervalFromScaled (543929102724719341/1000000000000000000:ℚ) (4097686349897,4103062893538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3433430245901,3450465067559)⟩,⟨powerIntervalFromScaled (645758148244806601/1000000000000000000:ℚ) (5269025629492,5273989861877), powerIntervalFromScaled (693691458596219341/1000000000000000000:ℚ) (5851810170899,5856420450365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545)⟩,⟨powerIntervalFromScaled (547792624746206601/1000000000000000000:ℚ) (4140400109491,4145769511735), powerIntervalFromScaled (603686362810919341/1000000000000000000:ℚ) (4773788381378,4778979257743)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4979674584637,4995774311289), powerIntervalFromScaled (190739977/256974720:ℚ) (5252799943536,5268480142357)⟩,⟨powerIntervalFromScaled (487311747587831053/1000000000000000000:ℚ) (3488195192153,3493598799111), powerIntervalFromScaled (21531894865371221/40000000000000000:ℚ) (4035676383463,4041062128400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3433430245901,3450465067559), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351)⟩,⟨powerIntervalFromScaled (646680425388431053/1000000000000000000:ℚ) (5280054680429,5285013062003), powerIntervalFromScaled (27716872220315221/40000000000000000:ℚ) (5842300206360,5846916970188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495)⟩,⟨powerIntervalFromScaled (540409760774031053/1000000000000000000:ℚ) (4058900327497,4064282789222), powerIntervalFromScaled (23797088718211221/40000000000000000:ℚ) (4672650497321,4677878620470)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5252799943536,5268480142357), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5533772368183,5548952493819)⟩,⟨powerIntervalFromScaled (60037494939632743/125000000000000000:ℚ) (3414906776463,3420303592334), powerIntervalFromScaled (264796769909037381/500000000000000000:ℚ) (3940432793247,3945829936249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351), powerIntervalFromScaled (331943657/513949440:ℚ) (3889654176110,3906695396154)⟩,⟨powerIntervalFromScaled (80565708660445243/125000000000000000:ℚ) (5254298464501,5259270456627), powerIntervalFromScaled (344550643257287381/500000000000000000:ℚ) (5795165986726,5799814552669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105)⟩,⟨powerIntervalFromScaled (66200232098557743/125000000000000000:ℚ) (3940523458333,3945920592081), powerIntervalFromScaled (291383424311637381/500000000000000000:ℚ) (4533385699206,4538659832003)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5533772368183,5548952493819), powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193)⟩,⟨powerIntervalFromScaled (3761776106882287/8000000000000000:ℚ) (3310440048077,3315823174675), powerIntervalFromScaled (129463214385170163/250000000000000000:ℚ) (3813108038970,3818515119786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3889654176110,3906695396154), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (5114588868444687/8000000000000000:ℚ) (5192282298781,5197286299915), powerIntervalFromScaled (170566169186995163/250000000000000000:ℚ) (5711125076144,5715828945670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467)⟩,⟨powerIntervalFromScaled (4123174826663087/8000000000000000:ℚ) (3786641676265,3792050045227), powerIntervalFromScaled (141809510834720163/250000000000000000:ℚ) (4357502111394,4362825343314)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6119379212140,6133308823086)⟩,⟨powerIntervalFromScaled (114277765284578061/250000000000000000:ℚ) (3176086360394,3181444734499), powerIntervalFromScaled (251557208140650999/500000000000000000:ℚ) (3655166091264,3660576791560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689)⟩,⟨powerIntervalFromScaled (157776747519503061/250000000000000000:ℚ) (5094805830004,5099857938292), powerIntervalFromScaled (336225307645300999/500000000000000000:ℚ) (5591166683690,5595946338955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5711331958791,5726161848077)⟩,⟨powerIntervalFromScaled (124456439659803061/250000000000000000:ℚ) (3599010511221,3604420103142), powerIntervalFromScaled (274188755313750999/500000000000000000:ℚ) (4146878649815,4152246912180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6119379212140,6133308823086), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6424072551192,6437247445293)⟩,⟨powerIntervalFromScaled (220501945716342959/500000000000000000:ℚ) (3013469525472,3018786726641), powerIntervalFromScaled (60677759266783599/125000000000000000:ℚ) (3468395398777,3473797396178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559)⟩,⟨powerIntervalFromScaled (309956107903042959/500000000000000000:ℚ) (4962946428392,4968059242818), powerIntervalFromScaled (82462816117058599/125000000000000000:ℚ) (5436558081155,5441429824951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5711331958791,5726161848077), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6063994161309,6078053533449)⟩,⟨powerIntervalFromScaled (238461641308542959/500000000000000000:ℚ) (3379789860228,3385182605792), powerIntervalFromScaled (65778349933646099/125000000000000000:ℚ) (3903785686996,3909186318763)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6424072551192,6437247445293), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7057382182755,7068778293676)⟩,⟨powerIntervalFromScaled (194985087752979441/500000000000000000:ℚ) (2516595627029,2521703819828), powerIntervalFromScaled (378119589694533/800000000000000:ℚ) (3335508644151,3340895491951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559), powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953)⟩,⟨powerIntervalFromScaled (289378007189129441/500000000000000000:ℚ) (4487746489758,4493034342364), powerIntervalFromScaled (521514929612773/800000000000000:ℚ) (5342534607574,5347459207301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6063994161309,6078053533449), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848)⟩,⟨powerIntervalFromScaled (207642725244379441/500000000000000000:ℚ) (2759520091879,2764746905535), powerIntervalFromScaled (406925860885173/800000000000000:ℚ) (3714316723381,3719727220242)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7057382182755,7068778293676), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (210975890862362769/500000000000000000:ℚ) (2824661851657,2829915007042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (305590116537762769/500000000000000000:ℚ) (4860860527931,4866016813231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (223670829652562769/500000000000000000:ℚ) (3077131216985,3082466035923)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571)⟩,⟨powerIntervalFromScaled (2240268756429/10000000000000:ℚ) (1117156797464,1120761339445), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13278484064803,13296008388385)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36362733299370163/250000000000000000:ℚ) (593310906091,595779104774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082)⟩,⟨powerIntervalFromScaled (31522114583204837/250000000000000000:ℚ) (481265569519,483416336699), powerIntervalFromScaled (361337887072193399/1000000000000000000:ℚ) (2250566619456,2255505160487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753), powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63974787785820163/250000000000000000:ℚ) (1357538106205,1361528209777)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13278484064803,13296008388385), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14202049766016,14225241221575)⟩,⟨powerIntervalFromScaled (2370983605299551/250000000000000000:ℚ) (10865581671,10975117128), powerIntervalFromScaled (7964241288831061/50000000000000000:ℚ) (677786216354,680472695318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950)⟩,⟨powerIntervalFromScaled (6140823319293939/50000000000000000:ℚ) (463078924059,465174751178), powerIntervalFromScaled (65144862096925449/250000000000000000:ℚ) (1394069485290,1398112396731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557)⟩,⟨powerIntervalFromScaled (29813842980399551/250000000000000000:ℚ) (443540020477,445575647726), powerIntervalFromScaled (14663821778741061/50000000000000000:ℚ) (1657673934187,1662058207123)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14202049766016,14225241221575), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (38432193055981199/1000000000000000000:ℚ) (84413877500,85008322953), powerIntervalFromScaled (50507977614611877/250000000000000000:ℚ) (960195114355,963507594638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (22671541810388123/250000000000000000:ℚ) (296945274268,298484072630), powerIntervalFromScaled (242043495033518801/1000000000000000000:ℚ) (1251215780807,1255043808285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (171557877831181199/1000000000000000000:ℚ) (755653333896,758527199763), powerIntervalFromScaled (90266350715436877/250000000000000000:ℚ) (2248080536433,2253017281969)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15649867174003,15682502181131)⟩,⟨powerIntervalFromScaled (98744747164920279/1000000000000000000:ℚ) (336392338647,338073574396), powerIntervalFromScaled (94116256277313229/500000000000000000:ℚ) (865651944159,868770609789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12687979022121,12702036227343)⟩,⟨powerIntervalFromScaled (54907041412086771/500000000000000000:ℚ) (393054230714,394928287244), powerIntervalFromScaled (192193964283679721/1000000000000000000:ℚ) (892473727139,895648854620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349)⟩,⟨powerIntervalFromScaled (256698962993720279/1000000000000000000:ℚ) (1363759081737,1367758279189), powerIntervalFromScaled (180176129388213229/500000000000000000:ℚ) (2241578105204,2246510135433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15649867174003,15682502181131), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16149206999537,16185247558203)⟩,⟨powerIntervalFromScaled (54995661964379061/500000000000000000:ℚ) (393984040075,395861155175), powerIntervalFromScaled (50800979505821557/250000000000000000:ℚ) (968367087580,971695656488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12687979022121,12702036227343), powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790)⟩,⟨powerIntervalFromScaled (25046094604503443/250000000000000000:ℚ) (343602112833,345308619411), powerIntervalFromScaled (93098745629720939/500000000000000000:ℚ) (851974835120,855064240530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653)⟩,⟨powerIntervalFromScaled (140457889165579061/500000000000000000:ℚ) (1556323646005,1560584560150), powerIntervalFromScaled (97197137167071557/250000000000000000:ℚ) (2505431412331,2510533349122)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16149206999537,16185247558203), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16656944667974,16696522193811)⟩,⟨powerIntervalFromScaled (59789102326812349/500000000000000000:ℚ) (445300284080,447341385943), powerIntervalFromScaled (216534616540995433/1000000000000000000:ℚ) (1062845851644,1066353261239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13589690717556,13609092072638)⟩,⟨powerIntervalFromScaled (92208395576304567/1000000000000000000:ℚ) (304276460899,305842287091), powerIntervalFromScaled (90936445487487651/500000000000000000:ℚ) (823140561762,826167214357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564)⟩,⟨powerIntervalFromScaled (151922582670712349/500000000000000000:ℚ) (1745924693093,1750408930612), powerIntervalFromScaled (415964051416295433/1000000000000000000:ℚ) (2766129131354,2771358719720)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16656944667974,16696522193811), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16913968376071,16955364140397)⟩,⟨powerIntervalFromScaled (149235410561596311/1000000000000000000:ℚ) (616064593469,618593232816), powerIntervalFromScaled (202105493069619423/1000000000000000000:ℚ) (960707531428,964021023536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13589690717556,13609092072638), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13820298338300,13841112150639)⟩,⟨powerIntervalFromScaled (109319705906180577/1000000000000000000:ℚ) (390464411662,392329931965), powerIntervalFromScaled (157489984480203689/1000000000000000000:ℚ) (666625948637,669284524069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18963781543517,19020311180478)⟩,⟨powerIntervalFromScaled (347218333848896311/1000000000000000000:ℚ) (2122899633844,2127740645570), powerIntervalFromScaled (408600197077719423/1000000000000000000:ℚ) (2694680066831,2699878415311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16913968376071,16955364140397), powerIntervalFromScaled (826156537/642436800:ℚ) (17173098336609,17216345760228)⟩,⟨powerIntervalFromScaled (15318925148351787/100000000000000000:ℚ) (640124883761,642716088046), powerIntervalFromScaled (207096415033836969/1000000000000000000:ℚ) (995665173133,999046753872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13820298338300,13841112150639), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209)⟩,⟨powerIntervalFromScaled (107014163268063031/1000000000000000000:ℚ) (378458784693,380284400017), powerIntervalFromScaled (15617775229358213/100000000000000000:ℚ) (658503846554,661141941827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18963781543517,19020311180478), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508)⟩,⟨powerIntervalFromScaled (35817056822811787/100000000000000000:ℚ) (2221722675122,2226640134941), powerIntervalFromScaled (420751842061836969/1000000000000000000:ℚ) (2812900758694,2818149323079)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17173098336609,17216345760228), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17434336785030,17479469475695)⟩,⟨powerIntervalFromScaled (39179835976360821/250000000000000000:ℚ) (661852213579,664498769654), powerIntervalFromScaled (211664281858280397/1000000000000000000:ℚ) (1028005144111,1031448103794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14287746330553,14311478172901)⟩,⟨powerIntervalFromScaled (105134848421119603/1000000000000000000:ℚ) (368761144928,370554117425), powerIntervalFromScaled (38823054044489179/250000000000000000:ℚ) (653040686892,655664923696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409)⟩,⟨powerIntervalFromScaled (92198213758410821/250000000000000000:ℚ) (2318921174076,2323907514993), powerIntervalFromScaled (432576041129680397/1000000000000000000:ℚ) (2929470898759,2934761821432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17434336785030,17479469475695), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17697685943422,17744737694892)⟩,⟨powerIntervalFromScaled (159823557159016649/1000000000000000000:ℚ) (681147490644,683842320397), powerIntervalFromScaled (53951686855194163/250000000000000000:ℚ) (1057615528796,1061113371752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14287746330553,14311478172901), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298)⟩,⟨powerIntervalFromScaled (25921021984655837/250000000000000000:ℚ) (361329809100,363097513259), powerIntervalFromScaled (154835488288683351/1000000000000000000:ℚ) (650228637953,652845715180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327)⟩,⟨powerIntervalFromScaled (379083206748216649/1000000000000000000:ℚ) (2414332747966,2419380872816), powerIntervalFromScaled (111017650566069163/250000000000000000:ℚ) (3044221301786,3049547257533)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17697685943422,17744737694892), powerIntervalFromScaled (33744874669/25697472000:ℚ) (17963148020698,18012152811797)⟩,⟨powerIntervalFromScaled (81249903780379051/500000000000000000:ℚ) (697923248641,700659393297), powerIntervalFromScaled (219521517964607861/1000000000000000000:ℚ) (1084394671471,1087941097728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14763520715228,14790296069243)⟩,⟨powerIntervalFromScaled (102664156290792139/1000000000000000000:ℚ) (356134176484,357884080623), powerIntervalFromScaled (77404817023320949/500000000000000000:ℚ) (650069570025,652686241724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193)⟩,⟨powerIntervalFromScaled (194519840845779051/500000000000000000:ℚ) (2507802841724,2512906113484), powerIntervalFromScaled (455233384604207861/1000000000000000000:ℚ) (3156990111375,3162344297204)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005)⟩ ![
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (17963148020698,18012152811797), powerIntervalFromScaled (3983683553/3023232000:ℚ) (18096672090641,18146666201194)⟩,⟨powerIntervalFromScaled (35395267395163431/200000000000000000:ℚ) (790875858830,793830526209), powerIntervalFromScaled (104650624600511727/500000000000000000:ℚ) (1011234171640,1014645491260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14763520715228,14790296069243), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14883767548188,14911323571918)⟩,⟨powerIntervalFromScaled (57116506863288273/500000000000000000:ℚ) (416442634843,418392661063), powerIntervalFromScaled (28597278714236569/200000000000000000:ℚ) (578640106715,581068656435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20473041392666,20541385086944)⟩,⟨powerIntervalFromScaled (82178132520603431/200000000000000000:ℚ) (2716840065049,2722048397204), powerIntervalFromScaled (224386568888011727/500000000000000000:ℚ) (3091568533397,3096907076929)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983683553/3023232000:ℚ) (18096672090641,18146666201194), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18230725212761,18281717206457)⟩,⟨powerIntervalFromScaled (44524615828955457/250000000000000000:ℚ) (798233628051,801204879090), powerIntervalFromScaled (42145591772805001/200000000000000000:ℚ) (1021349376811,1024779828332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14883767548188,14911323571918), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083)⟩,⟨powerIntervalFromScaled (22831133814674999/200000000000000000:ℚ) (416029589678,417978291383), powerIntervalFromScaled (35797997732369543/250000000000000000:ℚ) (579859513498,582291379457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20473041392666,20541385086944), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093)⟩,⟨powerIntervalFromScaled (103933848379580457/250000000000000000:ℚ) (2763901622582,2769130278357), powerIntervalFromScaled (90796781045525001/200000000000000000:ℚ) (3144302996610,3149654306022)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18230725212761,18281717206457), powerIntervalFromScaled (68188362527/51394944000:ℚ) (18365307659541,18417306122944)⟩,⟨powerIntervalFromScaled (17911261696955649/100000000000000000:ℚ) (804902000677,807888195222), powerIntervalFromScaled (10602316725311021/50000000000000000:ℚ) (1030724870553,1034172923124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083), powerIntervalFromScaled (48865293/40309760:ℚ) (15125827168534,15154968453490)⟩,⟨powerIntervalFromScaled (5709371621958979/50000000000000000:ℚ) (416199200456,418148446126), powerIntervalFromScaled (14350627752194351/100000000000000000:ℚ) (581725135017,584162067318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20816837498005,20887946710796)⟩,⟨powerIntervalFromScaled (42049576081185649/100000000000000000:ℚ) (2810392820800,2815640396858), powerIntervalFromScaled (22955519664571021/50000000000000000:ℚ) (3196460008511,3201822664984)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (68188362527/51394944000:ℚ) (18365307659541,18417306122944), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18500419702671,18553433245162)⟩,⟨powerIntervalFromScaled (45004638067899561/250000000000000000:ℚ) (810873676005,813873183701), powerIntervalFromScaled (213256108840895093/1000000000000000000:ℚ) (1039351948101,1042816085722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15125827168534,15154968453490), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15247640543647,15277586468889)⟩,⟨powerIntervalFromScaled (114328568786404907/1000000000000000000:ℚ) (416953109044,418904771370), powerIntervalFromScaled (35982374207275439/250000000000000000:ℚ) (584240390451,586684139310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20816837498005,20887946710796), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644)⟩,⟨powerIntervalFromScaled (106292884029499561/250000000000000000:ℚ) (2856296822191,2861561969980), powerIntervalFromScaled (464152353389095093/1000000000000000000:ℚ) (3248021948368,3253394592571)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495)⟩ ![
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18500419702671,18553433245162), powerIntervalFromScaled (22884701551/17131648000:ℚ) (18636061613052,18690098866778)⟩,⟨powerIntervalFromScaled (36163205214362669/200000000000000000:ℚ) (816141985638,819153184613), powerIntervalFromScaled (214357017316672187/1000000000000000000:ℚ) (1047222497794,1050701217931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15247640543647,15277586468889), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15369976685650,15400735290034)⟩,⟨powerIntervalFromScaled (114579340357727813/1000000000000000000:ℚ) (418293724541,420249679250), powerIntervalFromScaled (28892377966117331/200000000000000000:ℚ) (587409369652,589861684004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21163697731175,21237624089669)⟩,⟨powerIntervalFromScaled (85952498703882669/200000000000000000:ℚ) (2901597179988,2906878604957), powerIntervalFromScaled (469109539605772187/1000000000000000000:ℚ) (3298971576990,3304352908295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (22884701551/17131648000:ℚ) (18636061613052,18690098866778), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18772233660806,18827303280617)⟩,⟨powerIntervalFromScaled (90752398841152347/500000000000000000:ℚ) (820700889454,823722164975), powerIntervalFromScaled (215348798059236599/1000000000000000000:ℚ) (1054328996574,1057820808753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15369976685650,15400735290034), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689)⟩,⟨powerIntervalFromScaled (114940006733563401/1000000000000000000:ℚ) (420224227203,422186351873), powerIntervalFromScaled (72551847528947653/500000000000000000:ℚ) (591236833043,593699459140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21163697731175,21237624089669), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355)⟩,⟨powerIntervalFromScaled (217134204747302347/500000000000000000:ℚ) (2946277829165,2951574289961), powerIntervalFromScaled (473981708633036599/1000000000000000000:ℚ) (3349292028223,3354680803907)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754)⟩ ![
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18772233660806,18827303280617), powerIntervalFromScaled (69119846779/51394944000:ℚ) (18908936115273,18965046778673)⟩,⟨powerIntervalFromScaled (91042314413494587/500000000000000000:ℚ) (824544972602,827574715705), powerIntervalFromScaled (216231191816163229/1000000000000000000:ℚ) (1060664506328,1064167930702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15616218435568,15648626611634)⟩,⟨powerIntervalFromScaled (115410824887736771/1000000000000000000:ℚ) (422748570269,424718743118), powerIntervalFromScaled (72927574322655413/500000000000000000:ℚ) (595728210094,598202890069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21513625626939,21590421057650)⟩,⟨powerIntervalFromScaled (219344531433694587/500000000000000000:ℚ) (2990323077966,2995633385617), powerIntervalFromScaled (478768619713863229/1000000000000000000:ℚ) (3398966800936,3404361835365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (69119846779/51394944000:ℚ) (18908936115273,18965046778673), powerIntervalFromScaled (11558786307/8565824000:ℚ) (19046169245023,19103329652113)⟩,⟨powerIntervalFromScaled (91277641795614107/500000000000000000:ℚ) (827669443474,830706049575), powerIntervalFromScaled (13562746368921049/62500000000000000:ℚ) (1066222671034,1069736236931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15616218435568,15648626611634), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15740124623816,15773369740677)⟩,⟨powerIntervalFromScaled (7249503077553951/62500000000000000:ℚ) (425871479700,427851578352), powerIntervalFromScaled (73358242189635893/500000000000000000:ℚ) (600889596406,603378066817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21513625626939,21590421057650), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977)⟩,⟨powerIntervalFromScaled (221512117378914107/500000000000000000:ℚ) (3033717599926,3039040617011), powerIntervalFromScaled (30216877161821049/62500000000000000:ℚ) (3447979751458,3453379915259)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841)⟩ ![
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (19046169245023,19103329652113), powerIntervalFromScaled (13917117781/10278988800:ℚ) (19183933317857,19242152191277)⟩,⟨powerIntervalFromScaled (182916528375439271/1000000000000000000:ℚ) (830070132661,833112000144), powerIntervalFromScaled (13604174634337589/62500000000000000:ℚ) (1070997714684,1074519959130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15740124623816,15773369740677), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15864554739632,15898644932654)⟩,⟨powerIntervalFromScaled (7292745732056161/62500000000000000:ℚ) (429598451876,431590352104), powerIntervalFromScaled (147687933745260729/1000000000000000000:ℚ) (606727749443,609231739794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21866624697126,21946341424245)⟩,⟨powerIntervalFromScaled (447273708535839271/1000000000000000000:ℚ) (3076446426368,3081781066171), powerIntervalFromScaled (30505357340387589/62500000000000000:ℚ) (3496315086443,3501719305663)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (13917117781/10278988800:ℚ) (19183933317857,19242152191277), powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692)⟩,⟨powerIntervalFromScaled (183168131847494543/1000000000000000000:ℚ) (831743492839,834789021630), powerIntervalFromScaled (43643899370415281/200000000000000000:ℚ) (1074984439974,1078513906200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15864554739632,15898644932654), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437)⟩,⟨powerIntervalFromScaled (23497344354684719/200000000000000000:ℚ) (433935749306,435941323731), powerIntervalFromScaled (148769725975005457/1000000000000000000:ℚ) (613250082996,615771314218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21866624697126,21946341424245), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856)⟩,⟨powerIntervalFromScaled (451437269774394543/1000000000000000000:ℚ) (3118494939308,3123840164960), powerIntervalFromScaled (98523086973695281/200000000000000000:ℚ) (3543957356128,3549364611376)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692), powerIntervalFromScaled (23350443677/17131648000:ℚ) (19461055360172,19521417424069)⟩,⟨powerIntervalFromScaled (91654932449213069/500000000000000000:ℚ) (832686599601,835734189723), powerIntervalFromScaled (54665450180474853/250000000000000000:ℚ) (1078178227724,1081713463647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16114987904699,16150792751946)⟩,⟨powerIntervalFromScaled (29600166622600147/250000000000000000:ℚ) (438890394425,440911511185), powerIntervalFromScaled (74981044045386931/500000000000000000:ℚ) (620464660398,623004843310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22222698430958,22305388974721)⟩,⟨powerIntervalFromScaled (227757353102763069/500000000000000000:ℚ) (3159848864785,3165203688391), powerIntervalFromScaled (124264738946774853/250000000000000000:ℚ) (3590891447967,3596300773552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (23350443677/17131648000:ℚ) (19461055360172,19521417424069), powerIntervalFromScaled (35142101047/25697472000:ℚ) (19600413861458,19661860694312)⟩,⟨powerIntervalFromScaled (36668300119686679/200000000000000000:ℚ) (832897153220,835945203330), powerIntervalFromScaled (54748364709493549/250000000000000000:ℚ) (1080575037036,1084114593734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16114987904699,16150792751946), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16240991527088,16277666000148)⟩,⟨powerIntervalFromScaled (29856502644606451/250000000000000000:ℚ) (444470161574,446508682946), powerIntervalFromScaled (30253048989773321/200000000000000000:ℚ) (628380186600,630941020332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22222698430958,22305388974721), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266)⟩,⟨powerIntervalFromScaled (91901161535406679/200000000000000000:ℚ) (3200494266563,3205857748321), powerIntervalFromScaled (125354012858343549/250000000000000000:ℚ) (3637102580617,3642513063666)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (35142101047/25697472000:ℚ) (19600413861458,19661860694312), powerIntervalFromScaled (70517073157/51394944000:ℚ) (19740304369447,19802844783524)⟩,⟨powerIntervalFromScaled (91631407077402563/500000000000000000:ℚ) (832373481339,835420387259), powerIntervalFromScaled (54803556650433821/250000000000000000:ℚ) (1082171406187,1085713836346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16240991527088,16277666000148), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16367520223333,16405072553066)⟩,⟨powerIntervalFromScaled (30140749111016179/250000000000000000:ℚ) (450683567259,452741348238), powerIntervalFromScaled (76339709641097437/500000000000000000:ℚ) (637005999160,639589169543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22581850295360,22667567470442)⟩,⟨powerIntervalFromScaled (231705183055352563/500000000000000000:ℚ) (3240417540187,3245788787495), powerIntervalFromScaled (126421623823383821/250000000000000000:ℚ) (3682576298255,3687987077825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (70517073157/51394944000:ℚ) (19740304369447,19802844783524), powerIntervalFromScaled (1179165737/856582400:ℚ) (19880727148172,19944369978008)⟩,⟨powerIntervalFromScaled (11442098929395039/62500000000000000:ℚ) (831114542605,834158695837), powerIntervalFromScaled (54830965422787749/250000000000000000:ℚ) (1082964454221,1086508310576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16367520223333,16405072553066), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789)⟩,⟨powerIntervalFromScaled (30452966057687251/250000000000000000:ℚ) (457539858825,459618745657), powerIntervalFromScaled (9637801983817461/62500000000000000:ℚ) (646352058244,648959236163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22581850295360,22667567470442), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741)⟩,⟨powerIntervalFromScaled (29201760966351289/62500000000000000:ℚ) (3279605407384,3284983573932), powerIntervalFromScaled (127467515766112749/250000000000000000:ℚ) (3727298465208,3732708731385)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19880727148172,19944369978008), powerIntervalFromScaled (70982815283/51394944000:ℚ) (20021682460924,20086436563275)⟩,⟨powerIntervalFromScaled (18277358610399113/100000000000000000:ℚ) (829119931262,832159717496), powerIntervalFromScaled (43864424803508707/200000000000000000:ℚ) (1082951883279,1086495717034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16622153973997,16661486804472)⟩,⟨powerIntervalFromScaled (24634570372551293/200000000000000000:ℚ) (465049001665,467150830322), powerIntervalFromScaled (15584170093290887/100000000000000000:ℚ) (656428935708,659061775423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22944083735272,23032880649198)⟩,⟨powerIntervalFromScaled (47095903167879113/100000000000000000:ℚ) (3318044910774,3323429195633), powerIntervalFromScaled (102793306521968707/200000000000000000:ℚ) (3771255260867,3776664253857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (70982815283/51394944000:ℚ) (20021682460924,20086436563275), powerIntervalFromScaled (35607843173/25697472000:ℚ) (20163170570259,20229044824046)⟩,⟨powerIntervalFromScaled (45590651307925863/250000000000000000:ℚ) (826389882704,829423680315), powerIntervalFromScaled (109604387841637537/500000000000000000:ℚ) (1082131981652,1085674340888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16622153973997,16661486804472), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16750259594550,16790495116345)⟩,⟨powerIntervalFromScaled (62323097543412463/500000000000000000:ℚ) (473221665093,475348259706), powerIntervalFromScaled (39397560865249137/250000000000000000:ℚ) (667247803361,669907940789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22944083735272,23032880649198), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405)⟩,⟨powerIntervalFromScaled (118650683166625863/250000000000000000:ℚ) (3355723408883,3361113055575), powerIntervalFromScaled (258987841959587537/500000000000000000:ℚ) (3814433174895,3819840184102)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (35607843173/25697472000:ℚ) (20163170570259,20229044824046), powerIntervalFromScaled (527069327/377904000:ℚ) (20447746225250,20515887507077)⟩,⟨powerIntervalFromScaled (83502354879549/500000000000000:ℚ) (726452450310,729257499082), powerIntervalFromScaled (233352827222410457/1000000000000000000:ℚ) (1185948025376,1189670038025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16750259594550,16790495116345), powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002)⟩,⟨powerIntervalFromScaled (113224359585089543/1000000000000000000:ℚ) (411066331132,412999069666), powerIntervalFromScaled (87143193905901/500000000000000:ℚ) (773326258271,776240961791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285)⟩,⟨powerIntervalFromScaled (231661682199099/500000000000000:ℚ) (3239526256080,3244897337947), powerIntervalFromScaled (540437683243210457/1000000000000000000:ℚ) (4059207594791,4064590011765)⟩⟩])

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20447746225250,20515887507077), powerIntervalFromScaled (12024528433/8565824000:ℚ) (20734456199051,20804900289294)⟩,⟨powerIntervalFromScaled (165295730005078061/1000000000000000000:ℚ) (715586922596,718365927009), powerIntervalFromScaled (116337249595969913/500000000000000000:ℚ) (1180900591893,1184614189314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17267946943146,17311876718340)⟩,⟨powerIntervalFromScaled (58313928951730087/500000000000000000:ℚ) (429296014636,431286958970), powerIntervalFromScaled (178673919020921939/1000000000000000000:ℚ) (802015265319,804995000856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624)⟩,⟨powerIntervalFromScaled (469843040652878061/1000000000000000000:ℚ) (3306531806684,3311914328049), powerIntervalFromScaled (274087342862469913/500000000000000000:ℚ) (4144631677605,4150000337004)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (12024528433/8565824000:ℚ) (20734456199051,20804900289294), powerIntervalFromScaled (18153228181/12848736000:ℚ) (21023302566078,21096085420575)⟩,⟨powerIntervalFromScaled (163138455181046507/1000000000000000000:ℚ) (701945643374,704691605432), powerIntervalFromScaled (57886530228770571/250000000000000000:ℚ) (1172519495060,1176219049052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17267946943146,17311876718340), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523)⟩,⟨powerIntervalFromScaled (30121085997529429/250000000000000000:ℚ) (450252865983,452309316017), powerIntervalFromScaled (183512470409453493/1000000000000000000:ℚ) (834035347187,837085882506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185)⟩,⟨powerIntervalFromScaled (476009999318846507/1000000000000000000:ℚ) (3370311673354,3375703228645), powerIntervalFromScaled (138889790369020571/250000000000000000:ℚ) (4226688352992,4232041360059)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (21023302566078,21096085420575), powerIntervalFromScaled (1461573097/1027898880:ℚ) (21314287389395,21389445138628)⟩,⟨powerIntervalFromScaled (160531234669763649/1000000000000000000:ℚ) (685570873023,688276655056), powerIntervalFromScaled (9198635170569217/40000000000000000:ℚ) (1160814062119,1164493854653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17794071471559,17841830201486)⟩,⟨powerIntervalFromScaled (4991824577998783/40000000000000000:ℚ) (474053018341,476182120517), powerIntervalFromScaled (188803676980236351/1000000000000000000:ℚ) (869503073510,872629920434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24612359999274,24715680717550)⟩,⟨powerIntervalFromScaled (481822719368563649/1000000000000000000:ℚ) (3430780898886,3436179380150), powerIntervalFromScaled (22503577486257217/40000000000000000:ℚ) (4305282047433,4310617867246)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (1461573097/1027898880:ℚ) (21314287389395,21389445138628), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21607412720850,21684981669142)⟩,⟨powerIntervalFromScaled (31494489148497127/200000000000000000:ℚ) (666517183815,669175485960), powerIntervalFromScaled (227931991944843287/1000000000000000000:ℚ) (1145803303524,1149457499896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17794071471559,17841830201486), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116)⟩,⟨powerIntervalFromScaled (129563435257756713/1000000000000000000:ℚ) (500822228090,503030944333), powerIntervalFromScaled (38909829208222873/200000000000000000:ℚ) (908542600628,911750983259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24612359999274,24715680717550), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414)⟩,⟨powerIntervalFromScaled (97455941346077127/200000000000000000:ℚ) (3487859173427,3493262754450), powerIntervalFromScaled (569263869272043287/1000000000000000000:ℚ) (4380321647037,4385639088838)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21607412720850,21684981669142), powerIntervalFromScaled (37005069551/25697472000:ℚ) (21902680601204,21982697225918)⟩,⟨powerIntervalFromScaled (30792098520662979/200000000000000000:ℚ) (644852110335,647455448778), powerIntervalFromScaled (225442706424272417/1000000000000000000:ℚ) (1127516196747,1131138818580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18328650865849,18380374733433)⟩,⟨powerIntervalFromScaled (134789542824227583/1000000000000000000:ℚ) (530695164665,532990239486), powerIntervalFromScaled (40150091631417021/200000000000000000:ℚ) (951285226384,954580048527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25373948909177,25484078592869)⟩,⟨powerIntervalFromScaled (98475898669282979/200000000000000000:ℚ) (3541470741054,3546877861236), powerIntervalFromScaled (575580843119372417/1000000000000000000:ℚ) (4451720406318,4457018607606)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (37005069551/25697472000:ℚ) (21902680601204,21982697225918), powerIntervalFromScaled (18618970307/12848736000:ℚ) (22200093060262,22282594011014)⟩,⟨powerIntervalFromScaled (74996902741234473/500000000000000000:ℚ) (620656937024,623197623322), powerIntervalFromScaled (222496298919161819/1000000000000000000:ℚ) (1105992027453,1109576925605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18328650865849,18380374733433), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760)⟩,⟨powerIntervalFromScaled (140475645006238181/1000000000000000000:ℚ) (563814706683,566202632645), powerIntervalFromScaled (103704584026515527/500000000000000000:ℚ) (997868945833,1001254757726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25373948909177,25484078592869), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687)⟩,⟨powerIntervalFromScaled (248560318139884473/500000000000000000:ℚ) (3591544318149,3596953666148), powerIntervalFromScaled (581538771786461819/1000000000000000000:ℚ) (4519395867283,4524674277694)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (18618970307/12848736000:ℚ) (22200093060262,22282594011014), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22801359779698,22888940016479)⟩,⟨powerIntervalFromScaled (110734169546292653/1000000000000000000:ℚ) (397888595739,399778519483), powerIntervalFromScaled (1949356668691359/7812500000000000:ℚ) (1308227479830,1312144000170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303)⟩,⟨powerIntervalFromScaled (929236209571141/7812500000000000:ℚ) (441834739016,443865052831), powerIntervalFromScaled (249363475700707347/1000000000000000000:ℚ) (1307043310612,1310958030655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541)⟩,⟨powerIntervalFromScaled (466665046637892653/1000000000000000000:ℚ) (3273815779541,3279192967372), powerIntervalFromScaled (9791618312479593/15625000000000000:ℚ) (5042337004833,5047413876897)⟩⟩])

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22801359779698,22888940016479), powerIntervalFromScaled (6361570811/4282912000:ℚ) (23411228903265,23504037072181)⟩,⟨powerIntervalFromScaled (99163358989457883/1000000000000000000:ℚ) (338483768549,340172358179), powerIntervalFromScaled (241761866887323361/1000000000000000000:ℚ) (1249083377284,1252908021744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917)⟩,⟨powerIntervalFromScaled (132197270139076639/1000000000000000000:ℚ) (515808815428,518061174670), powerIntervalFromScaled (266331517935942117/1000000000000000000:ℚ) (1439385904333,1443492368716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27332346033269,27460469975058)⟩,⟨powerIntervalFromScaled (472991476772957883/1000000000000000000:ℚ) (3339045203944,3344432554374), powerIntervalFromScaled (637405157175023361/1000000000000000000:ℚ) (5169470627467,5174486129567)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (6361570811/4282912000:ℚ) (23411228903265,23504037072181), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (42871445163137231/500000000000000000:ℚ) (273533925323,274984591669), powerIntervalFromScaled (116075984994972269/500000000000000000:ℚ) (1177017119301,1180724220471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (73658799502377731/500000000000000000:ℚ) (604500022560,606998100612), powerIntervalFromScaled (142579820051262769/500000000000000000:ℚ) (1590891798754,1595195848306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27332346033269,27460469975058), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (238927301663337231/500000000000000000:ℚ) (3389463939508,3394857859657), powerIntervalFromScaled (323343810193672269/500000000000000000:ℚ) (5280140750598,5285099086379)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T19Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T19Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T19Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T19Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T19Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T19Pack4Fast.wy smallRowParametersB5T19Pack4Fast.wz smallRowParametersB5T19Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7914151273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6830207273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-2259/5000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8122183273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7821463273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-613349/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7558334273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5520462273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-110579/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7876444273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4924164273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-196247/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB5T16Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB5T17Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB5T18Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB5T19Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
