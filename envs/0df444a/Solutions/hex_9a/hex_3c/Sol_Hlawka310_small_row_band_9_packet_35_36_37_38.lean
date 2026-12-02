-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_35_36_37_38
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:18:57.880658+00:00
-- url     : https://prove2.me/submissions/c0e94887-d1a6-4dcf-a7d2-9d043b90d671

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

def smallRowParametersB9T35Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9017676273129/8000000000000:ℚ),(7537428273129/8000000000000:ℚ),(-657123/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563)⟩,⟨powerIntervalFromScaled (798051002737231/500000000000000000:ℚ) (843178228,854524606), powerIntervalFromScaled (1063129023650696209/1000000000000000000:ℚ) (10931267159789,10932656151261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563), powerIntervalFromScaled (477677323/3212184000:ℚ) (151055054356,153961424053)⟩,⟨powerIntervalFromScaled (216289745281691113/250000000000000000:ℚ) (8097903489123,8100338301963), powerIntervalFromScaled (1075919190791215623/1000000000000000000:ℚ) (11123077192888,11124766684303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627)⟩,⟨powerIntervalFromScaled (179757383792341113/250000000000000000:ℚ) (6184922726252,6189158535446), powerIntervalFromScaled (1008627111352815623/1000000000000000000:ℚ) (10125730911226,10125911446561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490)⟩,⟨powerIntervalFromScaled (190493850120766113/250000000000000000:ℚ) (6730273439751,6734071863461), powerIntervalFromScaled (1052534409410615623/1000000000000000000:ℚ) (10773174959806,10774319888028)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (151055054356,153961424053), powerIntervalFromScaled (853453743/4282912000:ℚ) (287587390293,292264072415)⟩,⟨powerIntervalFromScaled (522151815548123787/500000000000000000:ℚ) (10650853693850,10651812054747), powerIntervalFromScaled (1084218858416773797/1000000000000000000:ℚ) (11248101070825,11249988981416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1910304633294,1924732343632)⟩,⟨powerIntervalFromScaled (440528401987273787/500000000000000000:ℚ) (8315560722504,8317746617654), powerIntervalFromScaled (939137833273173797/1000000000000000000:ℚ) (9125926753976,9127116214077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608)⟩,⟨powerIntervalFromScaled (458698554638473787/500000000000000000:ℚ) (8819831228587,8821409618888), powerIntervalFromScaled (981893523487073797/1000000000000000000:ℚ) (9737351146578,9737720445450)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (287587390293,292264072415), powerIntervalFromScaled (1154074879/5139494400:ℚ) (374015757124,379644194736)⟩,⟨powerIntervalFromScaled (132610139217448919/125000000000000000:ℚ) (10897663861891,10899000701415), powerIntervalFromScaled (1079938251425739909/1000000000000000000:ℚ) (11183564667063,11185349905734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1910304633294,1924732343632), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2075685467211,2090573089906)⟩,⟨powerIntervalFromScaled (111223528027823919/125000000000000000:ℚ) (8435869928098,8437914741418), powerIntervalFromScaled (917666527125639909/1000000000000000000:ℚ) (8823604386281,8825178073312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1756338253846,1770279172340)⟩,⟨powerIntervalFromScaled (115227201997398919/125000000000000000:ℚ) (8881803673098,8883304524018), powerIntervalFromScaled (953882419443439909/1000000000000000000:ℚ) (9335374823066,9336289704890)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (374015757124,379644194736), powerIntervalFromScaled (1605006583/6424368000:ℚ) (472957478721,479562961121)⟩,⟨powerIntervalFromScaled (530192417399968773/500000000000000000:ℚ) (10890249502158,10891574854604), powerIntervalFromScaled (134832932063407871/125000000000000000:ℚ) (11164367709846,11166122510366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2075685467211,2090573089906), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2248583049255,2263887288386)⟩,⟨powerIntervalFromScaled (440976201036718773/500000000000000000:ℚ) (8327876111138,8330047677736), powerIntervalFromScaled (113562060687320371/125000000000000000:ℚ) (8695464229210,8697196352283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1756338253846,1770279172340), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318)⟩,⟨powerIntervalFromScaled (454492497490118773/500000000000000000:ℚ) (8702275723468,8703999491903), powerIntervalFromScaled (117553900854382871/125000000000000000:ℚ) (9144239551275,9145405274668)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (3/32:ℚ) (54744035431,56055353453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (472957478721,479562961121), powerIntervalFromScaled (2356559423/8565824000:ℚ) (584682838798,592277527097)⟩,⟨powerIntervalFromScaled (528296507112667907/500000000000000000:ℚ) (10833652155386,10834890059554), powerIntervalFromScaled (1074220821996381561/1000000000000000000:ℚ) (11097547316162,11099196536580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2248583049255,2263887288386), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2429052261748,2444726767642)⟩,⟨powerIntervalFromScaled (435674045085417907/500000000000000000:ℚ) (8182423434044,8184762564748), powerIntervalFromScaled (896658264942981561/1000000000000000000:ℚ) (8530911350465,8532842984185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318), powerIntervalFromScaled (12954792221/25697472000:ℚ) (2216093656893,2231324377387)⟩,⟨powerIntervalFromScaled (446344164598167907/500000000000000000:ℚ) (8475949804292,8477947073528), powerIntervalFromScaled (923623051963581561/1000000000000000000:ℚ) (8907153728640,8908622684203)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (54744035431,56055353453), powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920)⟩ ![
    ⟨⟨powerIntervalFromScaled (2356559423/8565824000:ℚ) (584682838798,592277527097), powerIntervalFromScaled (3859665103/12848736000:ℚ) (709440991329,718024703173)⟩,⟨powerIntervalFromScaled (1049566223529158643/1000000000000000000:ℚ) (10729013113328,10730090454716), powerIntervalFromScaled (213338337111584219/200000000000000000:ℚ) (10984590442795,10986062494237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2429052261748,2444726767642), powerIntervalFromScaled (232871063/428291200:ℚ) (2617146440095,2633141877398)⟩,⟨powerIntervalFromScaled (858054506106658643/1000000000000000000:ℚ) (8001222958359,8003765679565), powerIntervalFromScaled (176450948652584219/200000000000000000:ℚ) (8332034901046,8334201623172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/25697472000:ℚ) (2216093656893,2231324377387), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2467964348985,2483710525594)⟩,⟨powerIntervalFromScaled (872997641287058643/1000000000000000000:ℚ) (8204996482638,8207309848385), powerIntervalFromScaled (180710120749684219/200000000000000000:ℚ) (8626595962750,8628412128666)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (709440991329,718024703173), powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826)⟩,⟨powerIntervalFromScaled (25603517645354363/25000000000000000:ℚ) (10353055685642,10353568278275), powerIntervalFromScaled (528372950433662769/500000000000000000:ℚ) (10835932383380,10837173802563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2617146440095,2633141877398), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (20544987186624363/25000000000000000:ℚ) (7513567116844,7516628354685), powerIntervalFromScaled (432987677995362769/500000000000000000:ℚ) (8109036340352,8111458621591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2467964348985,2483710525594), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (20544987186624363/25000000000000000:ℚ) (7513567116844,7516628354685), powerIntervalFromScaled (440446782550862769/500000000000000000:ℚ) (8313316636932,8315505140208)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1743683999342,1757582242296)⟩,⟨powerIntervalFromScaled (1189914719713/1250000000000:ℚ) (9307580343966,9308532051387), powerIntervalFromScaled (519831305564482093/500000000000000000:ℚ) (10582074174249,10582928511317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (698613189/1070728000:ℚ) (3908649837135,3925375332412)⟩,⟨powerIntervalFromScaled (1837881166897/2500000000000:ℚ) (6387965200291,6392045856141), powerIntervalFromScaled (418958823461832093/500000000000000000:ℚ) (7729180584803,7732017953085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (51477517/75580800:ℚ) (4295892782762,4312423188224)⟩,⟨powerIntervalFromScaled (13602493773/19531250000:ℚ) (5904023592947,5908458331468), powerIntervalFromScaled (418958823461832093/500000000000000000:ℚ) (7729180584803,7732017953085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1743683999342,1757582242296), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2718575002752,2734717659259)⟩,⟨powerIntervalFromScaled (108230400231804629/125000000000000000:ℚ) (8107233837709,8109658149397), powerIntervalFromScaled (503740780864026213/500000000000000000:ℚ) (10109007502307,10109163895482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3908649837135,3925375332412), powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437)⟩,⟨powerIntervalFromScaled (80612715829579629/125000000000000000:ℚ) (5278424189179,5283232146537), powerIntervalFromScaled (395492488974376213/500000000000000000:ℚ) (7106728316624,7110187770605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4295892782762,4312423188224), powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622)⟩,⟨powerIntervalFromScaled (69419055277267129/125000000000000000:ℚ) (4245544358852,4250730227600), powerIntervalFromScaled (376130341693026213/500000000000000000:ℚ) (6605650053818,6609554166820)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2718575002752,2734717659259), powerIntervalFromScaled (310303069/513949440:ℚ) (3295372265039,3312041924054)⟩,⟨powerIntervalFromScaled (849900133059684377/1000000000000000000:ℚ) (7890704786626,7893368822858), powerIntervalFromScaled (236030612729655489/250000000000000000:ℚ) (9196566887759,9197664498163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5486680894751,5501671535310)⟩,⟨powerIntervalFromScaled (630937171934084377/1000000000000000000:ℚ) (5112761963629,5117651550864), powerIntervalFromScaled (180788592026680489/250000000000000000:ℚ) (6236672485304,6240869639346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622), powerIntervalFromScaled (10700133701/12848736000:ℚ) (6685953574859,6698199348890)⟩,⟨powerIntervalFromScaled (511284390576084377/1000000000000000000:ℚ) (3763844976446,3769089177545), powerIntervalFromScaled (158362505675630489/250000000000000000:ℚ) (5142449705448,5147325219280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3295372265039,3312041924054), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3933176161566,3949894298106)⟩,⟨powerIntervalFromScaled (81996952547276097/100000000000000000:ℚ) (7489208759179,7492294739023), powerIntervalFromScaled (929771657951521379/1000000000000000000:ℚ) (8993655737959,8995015085810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5486680894751,5501671535310), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6077950401843,6091721972240)⟩,⟨powerIntervalFromScaled (60578675805936097/100000000000000000:ℚ) (4818617052244,4823632574999), powerIntervalFromScaled (710640794980321379/1000000000000000000:ℚ) (6080096476367,6084408692126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/12848736000:ℚ) (6685953574859,6698199348890), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7611670101752,7621117977136)⟩,⟨powerIntervalFromScaled (45284715756976097/100000000000000000:ℚ) (3153929208406,3159119328564), powerIntervalFromScaled (590713526969521379/1000000000000000000:ℚ) (4644968934465,4650046892024)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3933176161566,3949894298106), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4632976743190,4649207585947)⟩,⟨powerIntervalFromScaled (99137934966322429/125000000000000000:ℚ) (7134470601976,7137903934092), powerIntervalFromScaled (183768980289841381/200000000000000000:ℚ) (8840113290640,8841666372209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6077950401843,6091721972240), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6702371452063,6714572441841)⟩,⟨powerIntervalFromScaled (73320874267647429/125000000000000000:ℚ) (4597551275124,4602644688608), powerIntervalFromScaled (140873495484301381/200000000000000000:ℚ) (6002072768547,6006440186681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7611670101752,7621117977136), powerIntervalFromScaled (159992501/171316480:ℚ) (8603220752238,8609106133752)⟩,⟨powerIntervalFromScaled (49639203118759929/125000000000000000:ℚ) (2604778841666,2609776570648), powerIntervalFromScaled (110199101486121381/200000000000000000:ℚ) (4197114565200,4202309974924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4632976743190,4649207585947), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5395704526147,5410857819675)⟩,⟨powerIntervalFromScaled (192389506732562313/250000000000000000:ℚ) (6828051588317,6831764786182), powerIntervalFromScaled (227881800537233887/250000000000000000:ℚ) (8737749768502,8739429903723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6702371452063,6714572441841), powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534)⟩,⟨powerIntervalFromScaled (143398421836087313/250000000000000000:ℚ) (4450184787967,4455321756351), powerIntervalFromScaled (176146932815408887/250000000000000000:ℚ) (6004806796943,6009172305039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8603220752238,8609106133752), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (86089554487037313/250000000000000000:ℚ) (2116409484042,2121097621611), powerIntervalFromScaled (128625700311033887/250000000000000000:ℚ) (3798405492143,3803648307195)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5395704526147,5410857819675), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6222237993702,6235671449788)⟩,⟨powerIntervalFromScaled (749550646201903791/1000000000000000000:ℚ) (6571015353748,6574948247640), powerIntervalFromScaled (907978170132305197/1000000000000000000:ℚ) (8688238967293,8689979944211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534), powerIntervalFromScaled (232871063/256974720:ℚ) (8051842534450,8059776925700)⟩,⟨powerIntervalFromScaled (567140098610703791/1000000000000000000:ℚ) (4377439944326,4382595864066), powerIntervalFromScaled (711524606070305197/1000000000000000000:ℚ) (6091114142841,6095418448218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10783029654558,10786742239577)⟩,⟨powerIntervalFromScaled (294443567223003791/1000000000000000000:ℚ) (1684756973602,1689037825041), powerIntervalFromScaled (481414342239505197/1000000000000000000:ℚ) (3447867300923,3453102662212)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6222237993702,6235671449788), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7113409722031,7124431212989)⟩,⟨powerIntervalFromScaled (183317608460264683/250000000000000000:ℚ) (6364158189210,6368257518267), powerIntervalFromScaled (454169045910070487/500000000000000000:ℚ) (8693256038157,8694990868056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8051842534450,8059776925700), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8777455159237,8782659281489)⟩,⟨powerIntervalFromScaled (141861906747764683/250000000000000000:ℚ) (4380897867725,4386052925373), powerIntervalFromScaled (362688818872670487/500000000000000000:ℚ) (6264621415741,6268797438374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10783029654558,10786742239577), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549)⟩,⟨powerIntervalFromScaled (61925974371264683/250000000000000000:ℚ) (1309754335182,1313553504099), powerIntervalFromScaled (226129462867270487/500000000000000000:ℚ) (3147963437919,3153152247390)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7113409722031,7124431212989), powerIntervalFromScaled (7553774919/8565824000:ℚ) (7583483827142,7593024758453)⟩,⟨powerIntervalFromScaled (384685172830252573/500000000000000000:ℚ) (6825626102504,6829341438711), powerIntervalFromScaled (432325955616638719/500000000000000000:ℚ) (8090991024116,8093433606956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8777455159237,8782659281489), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9153099356146,9156781828734)⟩,⟨powerIntervalFromScaled (306497319316202573/500000000000000000:ℚ) (4902356951865,4907339160180), powerIntervalFromScaled (349123683756338719/500000000000000000:ℚ) (5926259712626,5930679385787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549), powerIntervalFromScaled (1679202277/1511616000:ℚ) (12589218178566,12602461388919)⟩,⟨powerIntervalFromScaled (134213341306952573/500000000000000000:ℚ) (1472365030783,1476389660625), powerIntervalFromScaled (189483307101388719/500000000000000000:ℚ) (2433219536879,2438124786687)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/8565824000:ℚ) (7583483827142,7593024758453), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8070011452052,8077880987045)⟩,⟨powerIntervalFromScaled (76632044395671673/100000000000000000:ℚ) (6786248802002,6789998681822), powerIntervalFromScaled (865724672457417303/1000000000000000000:ℚ) (8105617275145,8108043407342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9153099356146,9156781828734), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9537345926709,9539399705336)⟩,⟨powerIntervalFromScaled (62016857212761673/100000000000000000:ℚ) (4986150115406,4991096948691), powerIntervalFromScaled (708763119557017303/1000000000000000000:ℚ) (6056709976209,6061038888555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679202277/1511616000:ℚ) (12589218178566,12602461388919), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13225165666976,13242057337152)⟩,⟨powerIntervalFromScaled (24990280894601673/100000000000000000:ℚ) (1326724623657,1330548610387), powerIntervalFromScaled (365151237315017303/1000000000000000000:ℚ) (2305094085015,2309919078864)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8070011452052,8077880987045), powerIntervalFromScaled (1409448743/1511616000:ℚ) (8573085880666,8579087478344)⟩,⟨powerIntervalFromScaled (764307872686430427/1000000000000000000:ℚ) (6760303627565,6764076090050), powerIntervalFromScaled (4339123937327481/5000000000000000:ℚ) (8134274643495,8136668434934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9537345926709,9539399705336), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930227091961,9930543137571)⟩,⟨powerIntervalFromScaled (629162306763730427/1000000000000000000:ℚ) (5091825552607,5096724917158), powerIntervalFromScaled (3605456699998981/5000000000000000:ℚ) (6210773035971,6214989612686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13225165666976,13242057337152), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13878177967378,13898962150448)⟩,⟨powerIntervalFromScaled (232320405476030427/1000000000000000000:ℚ) (1192970018385,1196589662403), powerIntervalFromScaled (1761546829865481/5000000000000000:ℚ) (2187964427305,2192707178066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409448743/1511616000:ℚ) (8573085880666,8579087478344), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9092798339282,9096729856262)⟩,⟨powerIntervalFromScaled (763349056349534571/1000000000000000000:ℚ) (6747953955410,6751737117278), powerIntervalFromScaled (217741400693059229/250000000000000000:ℚ) (8177192124291,8179537213390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930227091961,9930543137571), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10330241901618,10331774599023)⟩,⟨powerIntervalFromScaled (639844582073434571/1000000000000000000:ℚ) (5218239871646,5223078353600), powerIntervalFromScaled (183812870410684229/250000000000000000:ℚ) (6389218472842,6393298142174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13878177967378,13898962150448), powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227)⟩,⟨powerIntervalFromScaled (215696823353034571/1000000000000000000:ℚ) (1070687697810,1074101822020), powerIntervalFromScaled (85114098525259229/250000000000000000:ℚ) (2081569639268,2086229944119)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9092798339282,9096729856262), powerIntervalFromScaled (5051986501/5139494400:ℚ) (9629238095986,9630891884033)⟩,⟨powerIntervalFromScaled (95432464031665951/125000000000000000:ℚ) (6749378855678,6753160784697), powerIntervalFromScaled (109394985652150347/125000000000000000:ℚ) (8234614909597,8236894334732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10330241901618,10331774599023), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10738525338281,10742019736491)⟩,⟨powerIntervalFromScaled (81543365875940951/125000000000000000:ℚ) (5367421017223,5372182048817), powerIntervalFromScaled (93926941122950347/125000000000000000:ℚ) (6594842724399,6598755845936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15235681789833,15265002483433)⟩,⟨powerIntervalFromScaled (25006081539165951/125000000000000000:ℚ) (959443664176,962653528960), powerIntervalFromScaled (41200882534350347/125000000000000000:ℚ) (1985654050923,1990233391805)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (5051986501/5139494400:ℚ) (9629238095986,9630891884033), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10181655552215,10182492552776)⟩,⟨powerIntervalFromScaled (764571210466395899/1000000000000000000:ℚ) (6763696689340,6767466206552), powerIntervalFromScaled (880419870353258589/1000000000000000000:ℚ) (8306805711897,8309001777431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10738525338281,10742019736491), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11155422366945,11160993349096)⟩,⟨powerIntervalFromScaled (666721130834395899/1000000000000000000:ℚ) (5540557323007,5545221073987), powerIntervalFromScaled (769491146123758589/1000000000000000000:ℚ) (6827187227894,6830901187932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15235681789833,15265002483433), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680)⟩,⟨powerIntervalFromScaled (185391784475995899/1000000000000000000:ℚ) (858786535312,861795736969), powerIntervalFromScaled (319775500968558589/1000000000000000000:ℚ) (1899971560461,1904472995200)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10181655552215,10182492552776), powerIntervalFromScaled (8853078793/8565824000:ℚ) (10749101160413,10752647331104)⟩,⟨powerIntervalFromScaled (383297254878629471/500000000000000000:ℚ) (6789784345927,6793531137466), powerIntervalFromScaled (886841005156004049/1000000000000000000:ℚ) (8395199994738,8397292775050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11155422366945,11160993349096), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11580961498875,11588725851609)⟩,⟨powerIntervalFromScaled (341493328853379471/500000000000000000:ℚ) (5738539312303,5743082392393), powerIntervalFromScaled (789464323683004049/1000000000000000000:ℚ) (7086835888378,7090313978004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16662287000749,16701177723496)⟩,⟨powerIntervalFromScaled (85870735259029471/500000000000000000:ℚ) (768250960607,771065313590), powerIntervalFromScaled (310975297639204049/1000000000000000000:ℚ) (1824290008119,1828718052971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (8853078793/8565824000:ℚ) (10749101160413,10752647331104), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11333307393265,11339786351491)⟩,⟨powerIntervalFromScaled (192427098283199781/250000000000000000:ℚ) (6829995030363,6833706513976), powerIntervalFromScaled (894538102596309063/1000000000000000000:ℚ) (8501545029339,8503511795459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11580961498875,11588725851609), powerIntervalFromScaled (232871063/214145600:ℚ) (12015170849869,12025247242101)⟩,⟨powerIntervalFromScaled (175290576017949781/250000000000000000:ℚ) (5962330902794,5966725884615), powerIntervalFromScaled (811352068750109063/1000000000000000000:ℚ) (7374837053519,7378037692438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16662287000749,16701177723496), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880)⟩,⟨powerIntervalFromScaled (39778092348474781/250000000000000000:ℚ) (687361488019,689988891605), powerIntervalFromScaled (303219518562709063/1000000000000000000:ℚ) (1758395585780,1762756090134)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11333307393265,11339786351491), powerIntervalFromScaled (18355809523/17131648000:ℚ) (11631719908827,11639750730880)⟩,⟨powerIntervalFromScaled (804349884197538327/1000000000000000000:ℚ) (7282310733815,7285602285754), powerIntervalFromScaled (869386394174697781/1000000000000000000:ℚ) (8155604274549,8157973901508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (12015170849869,12025247242101), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12235535538543,12246813033916)⟩,⟨powerIntervalFromScaled (743643653893938327/1000000000000000000:ℚ) (6495721202170,6499715765770), powerIntervalFromScaled (801200048514297781/1000000000000000000:ℚ) (7240808647198,7244140435184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880), powerIntervalFromScaled (66837656473/51394944000:ℚ) (17777913486917,17824682247295)⟩,⟨powerIntervalFromScaled (185856732556038327/1000000000000000000:ℚ) (861925556559,864941260727), powerIntervalFromScaled (262549964045397781/1000000000000000000:ℚ) (1425646808932,1429609419273)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (18355809523/17131648000:ℚ) (11631719908827,11639750730880), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11934351391287,11943991907714)⟩,⟨powerIntervalFromScaled (807304969700150553/1000000000000000000:ℚ) (7321314335033,7324567766257), powerIntervalFromScaled (87351593473988451/100000000000000000:ℚ) (8212093019725,8214398267186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12235535538543,12246813033916), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12458078152306,12470587114575)⟩,⟨powerIntervalFromScaled (754645449014050553/1000000000000000000:ℚ) (6636174901632,6640053434578), powerIntervalFromScaled (81313437176828451/100000000000000000:ℚ) (7398446666234,7401623841745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66837656473/51394944000:ℚ) (17777913486917,17824682247295), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18158532418758,18208063647387)⟩,⟨powerIntervalFromScaled (180897795732850553/1000000000000000000:ℚ) (828632019430,831577912196), powerIntervalFromScaled (25889657693088451/100000000000000000:ℚ) (1396842543061,1400765830914)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11934351391287,11943991907714), powerIntervalFromScaled (56366732443/51394944000:ℚ) (12241211252787,12252519925901)⟩,⟨powerIntervalFromScaled (810541555097634057/1000000000000000000:ℚ) (7364108259602,7367319525341), powerIntervalFromScaled (877927779109221313/1000000000000000000:ℚ) (8272578318429,8274814018547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12458078152306,12470587114575), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12682802099683,12696573122168)⟩,⟨powerIntervalFromScaled (766136235470934057/1000000000000000000:ℚ) (6783872773037,6787624726834), powerIntervalFromScaled (825555103007321313/1000000000000000000:ℚ) (7563635149008,7566645177660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18158532418758,18208063647387), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18543536542124,18595899398244)⟩,⟨powerIntervalFromScaled (176203607863334057/1000000000000000000:ℚ) (797497472937,800376354074), powerIntervalFromScaled (255509676362121313/1000000000000000000:ℚ) (1370304555716,1374190865153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (56366732443/51394944000:ℚ) (12241211252787,12252519925901), powerIntervalFromScaled (950273073/856582400:ℚ) (12552308816989,12565344736092)⟩,⟨powerIntervalFromScaled (407030559996784583/500000000000000000:ℚ) (7410732355574,7413897279029), powerIntervalFromScaled (882623277080241889/1000000000000000000:ℚ) (8337105069697,8339265881711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12682802099683,12696573122168), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12909710766640,12924774671007)⟩,⟨powerIntervalFromScaled (389059063251034583/500000000000000000:ℚ) (6938963995213,6942578107531), powerIntervalFromScaled (838464192390641889/1000000000000000000:ℚ) (7736525210107,7739354800369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18543536542124,18595899398244), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909)⟩,⟨powerIntervalFromScaled (85887894655934583/500000000000000000:ℚ) (768474588685,771289441028), powerIntervalFromScaled (252390748146541889/1000000000000000000:ℚ) (1346007873753,1349859685085)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12552308816989,12565344736092), powerIntervalFromScaled (57666036317/51394944000:ℚ) (12867653320908,12882476197602)⟩,⟨powerIntervalFromScaled (204466279805255897/250000000000000000:ℚ) (7461227986070,7464342248185), powerIntervalFromScaled (44380187802774509/50000000000000000:ℚ) (8405719609506,8407800009589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12909710766640,12924774671007), powerIntervalFromScaled (232871063/205579776:ℚ) (13138807516919,13155195351970)⟩,⟨powerIntervalFromScaled (197648300946055897/250000000000000000:ℚ) (7101601654207,7105065918544), powerIntervalFromScaled (42593178054519509/50000000000000000:ℚ) (7917271532500,7919906606599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19326732259955,19384968059504)⟩,⟨powerIntervalFromScaled (41903983257705897/250000000000000000:ℚ) (741517442800,744271422443), powerIntervalFromScaled (12477062655154509/50000000000000000:ℚ) (1323929583264,1327749503864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (57666036317/51394944000:ℚ) (12867653320908,12882476197602), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13187253916700,13203924080282)⟩,⟨powerIntervalFromScaled (821954983682565233/1000000000000000000:ℚ) (7515638047048,7518697176151), powerIntervalFromScaled (223217630448941729/250000000000000000:ℚ) (8478469720239,8480463991242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13138807516919,13155195351970), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13370095692361,13387838732842)⟩,⟨powerIntervalFromScaled (803563518426565233/1000000000000000000:ℚ) (7271942652205,7275244287568), powerIntervalFromScaled (216438775548666729/250000000000000000:ℚ) (8106032281316,8108457946194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19326732259955,19384968059504), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333)⟩,⟨powerIntervalFromScaled (163725605477465233/1000000000000000000:ℚ) (716581744491,719278170896), powerIntervalFromScaled (61740656972766729/250000000000000000:ℚ) (1304048978875,1307839733846)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13187253916700,13203924080282), powerIntervalFromScaled (1156183141/1007744000:ℚ) (13511119673375,13529698066315)⟩,⟨powerIntervalFromScaled (826332121150624823/1000000000000000000:ℚ) (7574006982391,7577006343723), powerIntervalFromScaled (449212429567624739/500000000000000000:ℚ) (8555404637896,8557306859011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13370095692361,13387838732842), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13603578613219,13622708358649)⟩,⟨powerIntervalFromScaled (817031091917224823/1000000000000000000:ℚ) (7450147614690,7453273035315), powerIntervalFromScaled (440070340784574739/500000000000000000:ℚ) (8302969016622,8305169534971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333), powerIntervalFromScaled (14147113619/10278988800:ℚ) (20127563825039,20191955802954)⟩,⟨powerIntervalFromScaled (160106347486724823/1000000000000000000:ℚ) (693625072089,696267418118), powerIntervalFromScaled (122328142899574739/500000000000000000:ℚ) (1286347709432,1290112132147)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156183141/1007744000:ℚ) (13511119673375,13529698066315), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (166199583405428057/200000000000000000:ℚ) (7636380796356,7639315581479), powerIntervalFromScaled (452134016331362769/500000000000000000:ℚ) (8636575057183,8638379093517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13603578613219,13622708358649), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (166199583405428057/200000000000000000:ℚ) (7636380796356,7639315581479), powerIntervalFromScaled (447511069339162769/500000000000000000:ℚ) (8508246605606,8510205366991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (20127563825039,20191955802954), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (31351935020588057/200000000000000000:ℚ) (672607115344,675198997267), powerIntervalFromScaled (121311808748162769/500000000000000000:ℚ) (1270809919101,1274550941611)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T35Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T35Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (702802137841596209/1000000000000000000:ℚ) (5982653333192,5987034266992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (843204942349696209/1000000000000000000:ℚ) (7800324336896,7803085946820)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823)⟩,⟨powerIntervalFromScaled (113612059412441113/250000000000000000:ℚ) (3170185074738,3175378684798), powerIntervalFromScaled (78880159704752571/125000000000000000:ℚ) (5113990836373,5118879845925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (232871063/642436800:ℚ) (1072573972407,1083513689704)⟩,⟨powerIntervalFromScaled (193050938640416113/250000000000000000:ℚ) (6862272192005,6865955089966), powerIntervalFromScaled (116463399811577571/125000000000000000:ℚ) (9020940180332,9022264709578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (140977144471291113/250000000000000000:ℚ) (4341155754422,4346320484916), powerIntervalFromScaled (95138467036052571/125000000000000000:ℚ) (6719113109206,6722921132493)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4552768157889,4569080694266)⟩,⟨powerIntervalFromScaled (539163046117978621/1000000000000000000:ℚ) (4066472963649,4071690113758), powerIntervalFromScaled (61597073350933903/100000000000000000:ℚ) (4937064369311,4942032170675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1072573972407,1083513689704), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1322790786501,1335009583384)⟩,⟨powerIntervalFromScaled (862570157206178621/1000000000000000000:ℚ) (8062631593953,8065105966325), powerIntervalFromScaled (93316364747593903/100000000000000000:ℚ) (9041488159816,9042786389542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099)⟩,⟨powerIntervalFromScaled (635372700734678621/1000000000000000000:ℚ) (5165201283087,5170065846299), powerIntervalFromScaled (72543285244433903/100000000000000000:ℚ) (6265316023280,6269491518474)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4552768157889,4569080694266), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4711330351810,4727475300992)⟩,⟨powerIntervalFromScaled (141663129676744511/250000000000000000:ℚ) (4371959232827,4377116510987), powerIntervalFromScaled (150799821986015939/250000000000000000:ℚ) (4788666798864,4793693735398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1322790786501,1335009583384), powerIntervalFromScaled (5356034449/12848736000:ℚ) (1458688310752,1471508154678)⟩,⟨powerIntervalFromScaled (223062308334594511/250000000000000000:ℚ) (8469877610146,8471882099790), powerIntervalFromScaled (231549256270715939/250000000000000000:ℚ) (8943333919792,8944757175790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099), powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827)⟩,⟨powerIntervalFromScaled (163875631480869511/250000000000000000:ℚ) (5405282216121,5410022645228), powerIntervalFromScaled (174863319400690939/250000000000000000:ℚ) (5941174052206,5945583554050)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4711330351810,4727475300992), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (35544487205049301/62500000000000000:ℚ) (4395121468578,4400272939296), powerIntervalFromScaled (603142639353915623/1000000000000000000:ℚ) (4788011740251,4793038923447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/12848736000:ℚ) (1458688310752,1471508154678), powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627)⟩,⟨powerIntervalFromScaled (56004183559943051/62500000000000000:ℚ) (8522717687980,8524659138681), powerIntervalFromScaled (928406843459715623/1000000000000000000:ℚ) (8974432146074,8975815955092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268)⟩,⟨powerIntervalFromScaled (40606754955936801/62500000000000000:ℚ) (5335823979847,5340601914186), powerIntervalFromScaled (692052733747415623/1000000000000000000:ℚ) (5849831870128,5854302824120)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5037360160777,5053085257016)⟩,⟨powerIntervalFromScaled (284110756318073787/500000000000000000:ℚ) (4389603410934,4394756281001), powerIntervalFromScaled (150146641527235907/250000000000000000:ℚ) (4758483721824,4763521890923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627), powerIntervalFromScaled (232871063/513949440:ℚ) (1752384013483,1766311641401)⟩,⟨powerIntervalFromScaled (448449437098823787/500000000000000000:ℚ) (8534246028999,8536173664171), powerIntervalFromScaled (231921458518160907/250000000000000000:ℚ) (8964281840640,8965678541839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130)⟩,⟨powerIntervalFromScaled (320433350112373787/500000000000000000:ℚ) (5230386494011,5235218894637), powerIntervalFromScaled (170413681948660907/250000000000000000:ℚ) (5722245466395,5726798849623)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (13/64:ℚ) (299971111493,304790761180)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5037360160777,5053085257016), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5120729515805,5136331616918)⟩,⟨powerIntervalFromScaled (71703677777292291/125000000000000000:ℚ) (4450588636660,4455725495080), powerIntervalFromScaled (590126541650345883/1000000000000000000:ℚ) (4638247203155,4643327393790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/513949440:ℚ) (1752384013483,1766311641401), powerIntervalFromScaled (232871063/503872000:ℚ) (1830415397614,1844597889699)⟩,⟨powerIntervalFromScaled (112850349367529791/125000000000000000:ℚ) (8616198148888,8618026935860), powerIntervalFromScaled (918624156379745883/1000000000000000000:ℚ) (8837019938381,8838576884237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130), powerIntervalFromScaled (3552307633/5139494400:ℚ) (4437091432316,4453510456268)⟩,⟨powerIntervalFromScaled (80238942285417291/125000000000000000:ℚ) (5242812261009,5247638398982), powerIntervalFromScaled (662851232733845883/1000000000000000000:ℚ) (5493775319739,5498466126156)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (299971111493,304790761180), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5120729515805,5136331616918), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5204845869815,5220317630446)⟩,⟨powerIntervalFromScaled (28564364380394629/50000000000000000:ℚ) (4424143907690,4429287856310), powerIntervalFromScaled (587251412271873797/1000000000000000000:ℚ) (4605367421585,4610458335133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/503872000:ℚ) (1830415397614,1844597889699), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1910304633294,1924732343632)⟩,⟨powerIntervalFromScaled (45042290814464629/50000000000000000:ℚ) (8589006197929,8590867906519), powerIntervalFromScaled (916282824090973797/1000000000000000000:ℚ) (8804231201401,8805829012859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/5139494400:ℚ) (4437091432316,4453510456268), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443)⟩,⟨powerIntervalFromScaled (31754039425409629/50000000000000000:ℚ) (5161744978627,5166611214612), powerIntervalFromScaled (655615220620773797/1000000000000000000:ℚ) (5406635880808,5411375566299)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (11/64:ℚ) (207715050041,211405283675)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5204845869815,5220317630446), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5289710330089,5305044339136)⟩,⟨powerIntervalFromScaled (71042637412448919/125000000000000000:ℚ) (4390949140507,4396101670215), powerIntervalFromScaled (583781594540426471/1000000000000000000:ℚ) (4565784617079,4570887995761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1910304633294,1924732343632), powerIntervalFromScaled (12342166339/25697472000:ℚ) (1992058950098,2006721834979)⟩,⟨powerIntervalFromScaled (112271668714411419/125000000000000000:ℚ) (8551916193070,8553822609362), powerIntervalFromScaled (913235718192526471/1000000000000000000:ℚ) (8761615862413,8763266526861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443), powerIntervalFromScaled (6075760097/8565824000:ℚ) (4697093822076,4713254820522)⟩,⟨powerIntervalFromScaled (78440006395123919/125000000000000000:ℚ) (5072477416826,5077385707969), powerIntervalFromScaled (647657860974926471/1000000000000000000:ℚ) (5311315480343,5316106342011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (207715050041,211405283675), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5289710330089,5305044339136), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5375323997390,5390512778314)⟩,⟨powerIntervalFromScaled (22591950389354157/40000000000000000:ℚ) (4351141452266,4356303800906), powerIntervalFromScaled (579725957446139909/1000000000000000000:ℚ) (4519654939542,4524772227968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/25697472000:ℚ) (1992058950098,2006721834979), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2075685467211,2090573089906)⟩,⟨powerIntervalFromScaled (35791709142986157/40000000000000000:ℚ) (8505070170525,8507032726957), powerIntervalFromScaled (909491095445239909/1000000000000000000:ℚ) (8709334259357,8711049362138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/8565824000:ℚ) (4697093822076,4713254820522), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4830128480700,4846131945817)⟩,⟨powerIntervalFromScaled (24769473719342157/40000000000000000:ℚ) (4975242173639,4980193726215), powerIntervalFromScaled (638987608247439909/1000000000000000000:ℚ) (5208062612956,5212906159255)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (9/64:ℚ) (133578812401,136225042683)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5375323997390,5390512778314), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5461687966051,5476723977186)⟩,⟨powerIntervalFromScaled (280334366596718773/500000000000000000:ℚ) (4304873289396,4310046398221), powerIntervalFromScaled (575094051165351631/1000000000000000000:ℚ) (4467150652415,4472282956252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2075685467211,2090573089906), powerIntervalFromScaled (2561581693/5139494400:ℚ) (2161191197140,2176292732544)⟩,⟨powerIntervalFromScaled (445355928828818773/500000000000000000:ℚ) (8448628213966,8450657922326), powerIntervalFromScaled (905057904183251631/1000000000000000000:ℚ) (8647565975620,8649356633512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4830128480700,4846131945817), powerIntervalFromScaled (18693022417/25697472000:ℚ) (4965192327041,4981018839269)⟩,⟨powerIntervalFromScaled (305119623492568773/500000000000000000:ℚ) (4870291905451,4875287112900), powerIntervalFromScaled (629613602834351631/1000000000000000000:ℚ) (5097146513271,5102043404530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (133578812401,136225042683), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5461687966051,5476723977186), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5548803324058,5563678958911)⟩,⟨powerIntervalFromScaled (555960142270580773/1000000000000000000:ℚ) (4252313117114,4257497589481), powerIntervalFromScaled (71237029451820371/125000000000000000:ℚ) (4408461129211,4413609176322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/5139494400:ℚ) (2161191197140,2176292732544), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2248583049255,2263887288386)⟩,⟨powerIntervalFromScaled (885939309323080773/1000000000000000000:ℚ) (8382769424073,8384876809378), powerIntervalFromScaled (112493239063207871/125000000000000000:ℚ) (8576511204943,8578388000308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/25697472000:ℚ) (4965192327041,4981018839269), powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589)⟩,⟨powerIntervalFromScaled (600536008802780773/1000000000000000000:ℚ) (4757900256405,4762938639959), powerIntervalFromScaled (77443224939445371/125000000000000000:ℚ) (4978858360392,4983808352205)⟩⟩]))

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (3/32:ℚ) (54744035431,56055353453)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5548803324058,5563678958911), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5725292528804,5739824333812)⟩,⟨powerIntervalFromScaled (270919166776917907/500000000000000000:ℚ) (4095897258551,4101110027069), powerIntervalFromScaled (566636237462681561/1000000000000000000:ℚ) (4371776258317,4376933581659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2248583049255,2263887288386), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2429052261748,2444726767642)⟩,⟨powerIntervalFromScaled (435674045085417907/500000000000000000:ℚ) (8182423434044,8184762564748), powerIntervalFromScaled (896658264942981561/1000000000000000000:ℚ) (8530911350465,8532842984185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589), powerIntervalFromScaled (9695817803/12848736000:ℚ) (5382609681141,5397785816139)⟩,⟨powerIntervalFromScaled (288021092660567907/500000000000000000:ℚ) (4477882425361,4483011731219), powerIntervalFromScaled (611287524355981561/1000000000000000000:ℚ) (4882483145343,4887473445798)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (54744035431,56055353453), powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920)⟩ ![
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5725292528804,5739824333812), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5904800191644,5918956970364)⟩,⟨powerIntervalFromScaled (529472996810058643/1000000000000000000:ℚ) (3960455170468,3965685576300), powerIntervalFromScaled (110526143311464219/200000000000000000:ℚ) (4215270417544,4220462343243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2429052261748,2444726767642), powerIntervalFromScaled (232871063/428291200:ℚ) (2617146440095,2633141877398)⟩,⟨powerIntervalFromScaled (858054506106658643/1000000000000000000:ℚ) (8001222958359,8003765679565), powerIntervalFromScaled (176450948652584219/200000000000000000:ℚ) (8332034901046,8334201623172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/12848736000:ℚ) (5382609681141,5397785816139), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5671125920345,5685765911661)⟩,⟨powerIntervalFromScaled (552792102680358643/1000000000000000000:ℚ) (4217063631585,4222255207122), powerIntervalFromScaled (117379800264724219/200000000000000000:ℚ) (4601342321704,4606434525012)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5904800191644,5918956970364), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (12411681412436863/25000000000000000:ℚ) (3606017881249,3611262600357), powerIntervalFromScaled (268604990417912769/500000000000000000:ℚ) (4045034111029,4050254262715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2617146440095,2633141877398), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (20544987186624363/25000000000000000:ℚ) (7513567116844,7516628354685), powerIntervalFromScaled (432987677995362769/500000000000000000:ℚ) (8109036340352,8111458621591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5671125920345,5685765911661), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (12411681412436863/25000000000000000:ℚ) (3606017881249,3611262600357), powerIntervalFromScaled (280288703982862769/500000000000000000:ℚ) (4303851937932,4309025276320)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7045702410792,7056925768689)⟩,⟨powerIntervalFromScaled (4219974231311/10000000000000:ℚ) (2845891791642,2850992476759), powerIntervalFromScaled (256134379944582093/500000000000000000:ℚ) (3774404993505,3779648818877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (698613189/1070728000:ℚ) (3908649837135,3925375332412)⟩,⟨powerIntervalFromScaled (1837881166897/2500000000000:ℚ) (6387965200291,6392045856141), powerIntervalFromScaled (418958823461832093/500000000000000000:ℚ) (7729180584803,7732017953085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7576495736965,7586059665840)⟩,⟨powerIntervalFromScaled (46135504177/125000000000:ℚ) (2341345788448,2346194496122), powerIntervalFromScaled (256134379944582093/500000000000000000:ℚ) (3774404993505,3779648818877)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7045702410792,7056925768689), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7450524825439,7460498285994)⟩,⟨powerIntervalFromScaled (49158142397617129/125000000000000000:ℚ) (2568090435649,2573069779227), powerIntervalFromScaled (56495528213451081/125000000000000000:ℚ) (3144975960347,3150164107413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3908649837135,3925375332412), powerIntervalFromScaled (4424550197/6424368000:ℚ) (4402356170803,4418804513014)⟩,⟨powerIntervalFromScaled (87179314559867129/125000000000000000:ℚ) (5916213243920,5920639738478), powerIntervalFromScaled (95708685384163581/125000000000000000:ℚ) (6777853495082,6781610697653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7576495736965,7586059665840), powerIntervalFromScaled (1179165737/1284873600:ℚ) (8278883670494,8285994405854)⟩,⟨powerIntervalFromScaled (38839440899367129/125000000000000000:ℚ) (1822070680363,1826496506393), powerIntervalFromScaled (49860611636288581/125000000000000000:ℚ) (2621719435405,2626725404458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7450524825439,7460498285994), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321)⟩,⟨powerIntervalFromScaled (368426165415526203/1000000000000000000:ℚ) (2335269354207,2340114143189), powerIntervalFromScaled (218398739559176213/500000000000000000:ℚ) (2992433250631,2997582111574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/6424368000:ℚ) (4402356170803,4418804513014), powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437)⟩,⟨powerIntervalFromScaled (661642395003926203/1000000000000000000:ℚ) (5479187564208,5483886691355), powerIntervalFromScaled (370807172290976213/500000000000000000:ℚ) (6469917232663,6473932645843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/1284873600:ℚ) (8278883670494,8285994405854), powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101)⟩,⟨powerIntervalFromScaled (254093974837526203/1000000000000000000:ℚ) (1359259250163,1363129953582), powerIntervalFromScaled (176980797306426213/500000000000000000:ℚ) (2202926685435,2207680430370)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8297330124266,8304372690758)⟩,⟨powerIntervalFromScaled (350667056389284377/1000000000000000000:ℚ) (2173123712678,2177855414447), powerIntervalFromScaled (107302147946455489/250000000000000000:ℚ) (2917004411740,2922129785307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5486680894751,5501671535310)⟩,⟨powerIntervalFromScaled (630937171934084377/1000000000000000000:ℚ) (5112761963629,5117651550864), powerIntervalFromScaled (180788592026680489/250000000000000000:ℚ) (6236672485304,6240869639346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9786213856793,9787175196994)⟩,⟨powerIntervalFromScaled (202386805765684377/1000000000000000000:ℚ) (975821569370,979062613711), powerIntervalFromScaled (78610788711805489/250000000000000000:ℚ) (1853998312147,1858455689584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8297330124266,8304372690758), powerIntervalFromScaled (355453673/377904000:ℚ) (8739434633185,8744788762882)⟩,⟨powerIntervalFromScaled (34048007899516097/100000000000000000:ℚ) (2081780577045,2086441052897), powerIntervalFromScaled (429575872028821379/1000000000000000000:ℚ) (2920641029375,2925767598547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5486680894751,5501671535310), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6077950401843,6091721972240)⟩,⟨powerIntervalFromScaled (60578675805936097/100000000000000000:ℚ) (4818617052244,4823632574999), powerIntervalFromScaled (710640794980321379/1000000000000000000:ℚ) (6080096476367,6084408692126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9786213856793,9787175196994), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019)⟩,⟨powerIntervalFromScaled (15579109088146097/100000000000000000:ℚ) (666562101652,669139297060), powerIntervalFromScaled (280687498776121379/1000000000000000000:ℚ) (1571339886521,1575488999993)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8739434633185,8744788762882), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9194086198362,9197598367208)⟩,⟨powerIntervalFromScaled (42283050200559929/125000000000000000:ℚ) (2062076783399,2066721153965), powerIntervalFromScaled (87643810857461381/200000000000000000:ℚ) (3006629811103,3011782787515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6077950401843,6091721972240), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6702371452063,6714572441841)⟩,⟨powerIntervalFromScaled (73320874267647429/125000000000000000:ℚ) (4597551275124,4602644688608), powerIntervalFromScaled (140873495484301381/200000000000000000:ℚ) (6002072768547,6006440186681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929)⟩,⟨powerIntervalFromScaled (14352877441547429/125000000000000000:ℚ) (427384182097,429308415076), powerIntervalFromScaled (50654273179501381/200000000000000000:ℚ) (1352854139862,1356715734838)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9194086198362,9197598367208), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9426135288879,9428667785105)⟩,⟨powerIntervalFromScaled (91944257596812313/250000000000000000:ℚ) (2329278436754,2334119340125), powerIntervalFromScaled (422842552810781279/1000000000000000000:ℚ) (2854197505466,2859301203551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6702371452063,6714572441841), powerIntervalFromScaled (10944939961/12848736000:ℚ) (7027106748792,7038385034044)⟩,⟨powerIntervalFromScaled (151701326373337313/250000000000000000:ℚ) (4830422897752,4835433848453), powerIntervalFromScaled (672014027440681279/1000000000000000000:ℚ) (5604742467899,5609368184295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11856109971586,11865330909569)⟩,⟨powerIntervalFromScaled (31027679485212313/250000000000000000:ℚ) (478656074252,480733535045), powerIntervalFromScaled (199745184997881279/1000000000000000000:ℚ) (957324366999,960530168134)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9426135288879,9428667785105), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (7486920513814753/20000000000000000:ℚ) (2390126124565,2395005480790), powerIntervalFromScaled (108052836895008887/250000000000000000:ℚ) (2946777748963,2951912721657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/12848736000:ℚ) (7027106748792,7038385034044), powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534)⟩,⟨powerIntervalFromScaled (12071629901738753/20000000000000000:ℚ) (4793087203055,4798112471755), powerIntervalFromScaled (168028550397183887/250000000000000000:ℚ) (5605959478410,5610584463485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11856109971586,11865330909569), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (2197717559310753/20000000000000000:ℚ) (400881303036,402722945361), powerIntervalFromScaled (47303469827333887/250000000000000000:ℚ) (884696965556,887759355867)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9899715831733,9900169385912)⟩,⟨powerIntervalFromScaled (383100852589503791/1000000000000000000:ℚ) (2471981043866,2476908654188), powerIntervalFromScaled (221890013004602169/500000000000000000:ℚ) (3062366289565,3067534503863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534), powerIntervalFromScaled (11410682087/12848736000:ℚ) (7701807144457,7710954270414)⟩,⟨powerIntervalFromScaled (602022364139303791/1000000000000000000:ℚ) (4775063158564,4780095191309), powerIntervalFromScaled (336945144920002169/500000000000000000:ℚ) (5627550828834,5632162776844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12744301357188,12758420962783)⟩,⟨powerIntervalFromScaled (97275694902403791/1000000000000000000:ℚ) (335664851969,337292213546), powerIntervalFromScaled (90164754909802169/500000000000000000:ℚ) (824842971352,827780799415)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9899715831733,9900169385912), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10140614800179,10141261390772)⟩,⟨powerIntervalFromScaled (394008668832157473/1000000000000000000:ℚ) (2575165934837,2580148881940), powerIntervalFromScaled (457577039573705197/1000000000000000000:ℚ) (3202027497716,3207227600179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/12848736000:ℚ) (7701807144457,7710954270414), powerIntervalFromScaled (232871063/256974720:ℚ) (8051842534450,8059776925700)⟩,⟨powerIntervalFromScaled (602157115339357473/1000000000000000000:ℚ) (4776620084300,4781651536582), powerIntervalFromScaled (677367908301305197/1000000000000000000:ℚ) (5669902410670,5674488444171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12744301357188,12758420962783), powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341)⟩,⟨powerIntervalFromScaled (86309748275257473/1000000000000000000:ℚ) (281995663527,283433180961), powerIntervalFromScaled (173118487028205197/1000000000000000000:ℚ) (777239865546,780074217723)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10140614800179,10141261390772), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10384198679617,10385986442478)⟩,⟨powerIntervalFromScaled (101778727723039683/250000000000000000:ℚ) (2700881919854,2705924342034), powerIntervalFromScaled (473694145821786197/1000000000000000000:ℚ) (3367624002612,3372850691469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8051842534450,8059776925700), powerIntervalFromScaled (232871063/251936000:ℚ) (8410380624809,8417001371740)⟩,⟨powerIntervalFromScaled (151003354491489683/250000000000000000:ℚ) (4798084131506,4803107507857), powerIntervalFromScaled (682571372394686197/1000000000000000000:ℚ) (5733457460686,5738003761278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13667462486456,13686974872594)⟩,⟨powerIntervalFromScaled (19254016970139683/250000000000000000:ℚ) (238875162376,240149646338), powerIntervalFromScaled (167605898651486197/1000000000000000000:ℚ) (741452782574,744206614544)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10384198679617,10385986442478), powerIntervalFromScaled (52569184253/51394944000:ℚ) (10507169567842,10509543436621)⟩,⟨powerIntervalFromScaled (17397166202276661/40000000000000000:ℚ) (2973807298892,2978950614649), powerIntervalFromScaled (470412366424304249/1000000000000000000:ℚ) (3333693274645,3338915480400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8410380624809,8417001371740), powerIntervalFromScaled (23985719489/25697472000:ℚ) (8592848748268,8598774183797)⟩,⟨powerIntervalFromScaled (25040243213572661/40000000000000000:ℚ) (5054661129985,5059577548029), powerIntervalFromScaled (667794171905104249/1000000000000000000:ℚ) (5553550987584,5558207123916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13667462486456,13686974872594), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13903741854159,13924681335107)⟩,⟨powerIntervalFromScaled (3736614608332661/40000000000000000:ℚ) (316438773976,317999649633), powerIntervalFromScaled (142085985740404249/1000000000000000000:ℚ) (582892332558,585257873343)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (52569184253/51394944000:ℚ) (10507169567842,10509543436621), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10630927494169,10633897886727)⟩,⟨powerIntervalFromScaled (443559234344713259/1000000000000000000:ℚ) (3060147228328,3065314863766), powerIntervalFromScaled (239922467203070487/500000000000000000:ℚ) (3431507035349,3436740846502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23985719489/25697472000:ℚ) (8592848748268,8598774183797), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8777455159237,8782659281489)⟩,⟨powerIntervalFromScaled (628683094868513259/1000000000000000000:ℚ) (5086177360770,5091079342050), powerIntervalFromScaled (335638508181770487/500000000000000000:ℚ) (5595791105756,5600422189602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13903741854159,13924681335107), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894)⟩,⟨powerIntervalFromScaled (90486821628013259/1000000000000000000:ℚ) (302092734734,303602917087), powerIntervalFromScaled (70093852887220487/500000000000000000:ℚ) (571583599080,573919267393)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10630927494169,10633897886727), powerIntervalFromScaled (3125461699/3023232000:ℚ) (10755473258559,10759050646032)⟩,⟨powerIntervalFromScaled (226383878451302573/500000000000000000:ℚ) (3153123730507,3158313674640), powerIntervalFromScaled (489854996089762389/1000000000000000000:ℚ) (3536273702668,3541515539588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8777455159237,8782659281489), powerIntervalFromScaled (1630097441/1713164800:ℚ) (8964203993749,8968660546084)⟩,⟨powerIntervalFromScaled (315903383448702573/500000000000000000:ℚ) (5123029580313,5127914327910), powerIntervalFromScaled (675202229582962389/1000000000000000000:ℚ) (5643516368678,5648118600652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14382910472438,14406800381731)⟩,⟨powerIntervalFromScaled (43996391666352573/500000000000000000:ℚ) (290041010304,291507855260), powerIntervalFromScaled (138725402283062389/1000000000000000000:ℚ) (562919639131,565232205306)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125461699/3023232000:ℚ) (10755473258559,10759050646032), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10880807657527,10885002564138)⟩,⟨powerIntervalFromScaled (231278989860828627/500000000000000000:ℚ) (3252924781838,3258134326477), powerIntervalFromScaled (250222778790238719/500000000000000000:ℚ) (3648185021712,3653430548587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1713164800:ℚ) (8964203993749,8968660546084), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9153099356146,9156781828734)⟩,⟨powerIntervalFromScaled (317690026631028627/500000000000000000:ℚ) (5165288347979,5170152869011), powerIntervalFromScaled (339786242030738719/500000000000000000:ℚ) (5696801957392,5701371297186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14382910472438,14406800381731), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970)⟩,⟨powerIntervalFromScaled (42968123569228627/500000000000000000:ℚ) (280219874195,281650874483), powerIntervalFromScaled (68850918096288719/500000000000000000:ℚ) (556879879253,559176228099)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10880807657527,10885002564138), powerIntervalFromScaled (53696513513/51394944000:ℚ) (11006931484174,11011754487050)⟩,⟨powerIntervalFromScaled (47293309395621673/100000000000000000:ℚ) (3359745802240,3364971493798), powerIntervalFromScaled (511619564938591261/1000000000000000000:ℚ) (3767439584492,3772683662428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9153099356146,9156781828734), powerIntervalFromScaled (24917203741/25697472000:ℚ) (9344145319613,9347026950997)⟩,⟨powerIntervalFromScaled (63940584756151673/100000000000000000:ℚ) (5213028765662,5217869844270), powerIntervalFromScaled (684390395076691261/1000000000000000000:ℚ) (5755727308078,5760259448232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14870913844940,14897883968829)⟩,⟨powerIntervalFromScaled (8432014577831673/100000000000000000:ℚ) (272576896331,273979661894), powerIntervalFromScaled (137119710070891261/1000000000000000000:ℚ) (553454049637,555741158271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (53696513513/51394944000:ℚ) (11006931484174,11011754487050), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11133845528216,11139307257210)⟩,⟨powerIntervalFromScaled (483896227799167063/1000000000000000000:ℚ) (3473789404464,3479026995575), powerIntervalFromScaled (523379906754217303/1000000000000000000:ℚ) (3894242591180,3899479231230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24917203741/25697472000:ℚ) (9344145319613,9347026950997), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9537345926709,9539399705336)⟩,⟨powerIntervalFromScaled (643886982986567063/1000000000000000000:ℚ) (5266330534341,5271144704243), powerIntervalFromScaled (689658523210317303/1000000000000000000:ℚ) (5820376144910,5824866484237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14870913844940,14897883968829), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688)⟩,⟨powerIntervalFromScaled (83147350751367063/1000000000000000000:ℚ) (267072096111,268454336415), powerIntervalFromScaled (136981670677617303/1000000000000000000:ℚ) (552642656286,554927571984)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11133845528216,11139307257210), powerIntervalFromScaled (108238523971/102789888000:ℚ) (11197599127630,11203384222304)⟩,⟨powerIntervalFromScaled (501878198290430427/1000000000000000000:ℚ) (3663407574375,3668653221823), powerIntervalFromScaled (104625051161497949/200000000000000000:ℚ) (3891482969363,3896719834612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9537345926709,9539399705336), powerIntervalFromScaled (50533020671/51394944000:ℚ) (9634755476671,9636385121846)⟩,⟨powerIntervalFromScaled (658578108336230427/1000000000000000000:ℚ) (5442263545882,5446983486656), powerIntervalFromScaled (136555043191637949/200000000000000000:ℚ) (5735951720587,5740496441303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688), powerIntervalFromScaled (48865293/40309760:ℚ) (15242729601269,15272096109419)⟩,⟨powerIntervalFromScaled (95007009578930427/1000000000000000000:ℚ) (324322744047,325911079796), powerIntervalFromScaled (24937230119837949/200000000000000000:ℚ) (481892118530,483978977714)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (108238523971/102789888000:ℚ) (11197599127630,11203384222304), powerIntervalFromScaled (54260178143/51394944000:ℚ) (11261550576020,11267661713528)⟩,⟨powerIntervalFromScaled (507897972706207403/1000000000000000000:ℚ) (3727587440279,3732832609385), powerIntervalFromScaled (105870811322998691/200000000000000000:ℚ) (3959159321984,3964389865044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50533020671/51394944000:ℚ) (9634755476671,9636385121846), powerIntervalFromScaled (25382945867/25697472000:ℚ) (9732705189881,9733903855615)⟩,⟨powerIntervalFromScaled (661273758497507403/1000000000000000000:ℚ) (5474741430703,5479443082896), powerIntervalFromScaled (137127684342178691/200000000000000000:ℚ) (5771022236256,5775544579920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15242729601269,15272096109419), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15367777584448,15397959455366)⟩,⟨powerIntervalFromScaled (94868198522407403/1000000000000000000:ℚ) (323632746650,325218690158), powerIntervalFromScaled (24968201850218691/200000000000000000:ℚ) (482764159223,484853545740)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (54260178143/51394944000:ℚ) (11261550576020,11267661713528), powerIntervalFromScaled (108802188601/102789888000:ℚ) (11325699971164,11332139835199)⟩,⟨powerIntervalFromScaled (514066653839595147/1000000000000000000:ℚ) (3793716177568,3798959207048), powerIntervalFromScaled (535730835593501913/1000000000000000000:ℚ) (4028821152441,4034043466588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25382945867/25697472000:ℚ) (9732705189881,9733903855615), powerIntervalFromScaled (16999587599/17131648000:ℚ) (9831195563274,9831956372735)⟩,⟨powerIntervalFromScaled (664085000085995147/1000000000000000000:ℚ) (5508676446941,5513358696931), powerIntervalFromScaled (688615374207401913/1000000000000000000:ℚ) (5807556977580,5812055687199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15367777584448,15397959455366), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15493380923358,15524386485965)⟩,⟨powerIntervalFromScaled (94841988762995147/1000000000000000000:ℚ) (323502515759,325088007517), powerIntervalFromScaled (125108134750701913/1000000000000000000:ℚ) (484269558466,486363302610)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (108802188601/102789888000:ℚ) (11325699971164,11332139835199), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11390047410634,11396818691419)⟩,⟨powerIntervalFromScaled (520384609298771471/1000000000000000000:ℚ) (3861821766023,3867060875329), powerIntervalFromScaled (2711279677771481/5000000000000000:ℚ) (4100496273994,4105708330402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16999587599/17131648000:ℚ) (9831195563274,9831956372735), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930227091961,9930543137571)⟩,⟨powerIntervalFromScaled (667012164683571471/1000000000000000000:ℚ) (5544080565870,5548742256416), powerIntervalFromScaled (3458531881716481/5000000000000000:ℚ) (5845567787534,5850041560894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15493380923358,15524386485965), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402)⟩,⟨powerIntervalFromScaled (94928716400471471/1000000000000000000:ℚ) (323933510271,325520496794), powerIntervalFromScaled (627439201674481/5000000000000000:ℚ) (486411935174,488511869255)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11390047410634,11396818691419), powerIntervalFromScaled (109365853231/102789888000:ℚ) (11454592991798,11461698386073)⟩,⟨powerIntervalFromScaled (526852203368434571/1000000000000000000:ℚ) (3931932568953,3937165855244), powerIntervalFromScaled (68616212025567647/125000000000000000:ℚ) (4174212860856,4179412505668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930227091961,9930543137571), powerIntervalFromScaled (3027323819/3023232000:ℚ) (10029664612767,10029800269253)⟩,⟨powerIntervalFromScaled (670042015050434571/1000000000000000000:ℚ) (5580801466442,5585441492751), powerIntervalFromScaled (86863966008980147/125000000000000000:ℚ) (5885066781326,5889514269267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15746255236527,15778933276617)⟩,⟨powerIntervalFromScaled (95128714314034571/1000000000000000000:ℚ) (324928088783,326518521551), powerIntervalFromScaled (15747554529342647/125000000000000000:ℚ) (489195675443,491303632410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (109365853231/102789888000:ℚ) (11454592991798,11461698386073), powerIntervalFromScaled (54823842773/51394944000:ℚ) (11519336811820,11526779022834)⟩,⟨powerIntervalFromScaled (533469797074709047/1000000000000000000:ℚ) (4004077325235,4009302760358), powerIntervalFromScaled (69469056776053977/125000000000000000:ℚ) (4249999440609,4255184392011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3023232000:ℚ) (10029664612767,10029800269253), powerIntervalFromScaled (8616229331/8565824000:ℚ) (10129321259279,10129915586659)⟩,⟨powerIntervalFromScaled (673156140692209047/1000000000000000000:ℚ) (5618622852305,5623240205444), powerIntervalFromScaled (87280661513941477/125000000000000000:ℚ) (5926234054809,5930653745423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15746255236527,15778933276617), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15873526991931,15907053871321)⟩,⟨powerIntervalFromScaled (95442312226009047/1000000000000000000:ℚ) (326489516590,328085350977), powerIntervalFromScaled (15823278716941477/125000000000000000:ℚ) (492625933544,494743745575)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (54823842773/51394944000:ℚ) (11519336811820,11526779022834), powerIntervalFromScaled (109929517861/102789888000:ℚ) (11584278967661,11592060705158)⟩,⟨powerIntervalFromScaled (540237748249473157/1000000000000000000:ℚ) (4078285141427,4083500568898), powerIntervalFromScaled (70340567905813713/125000000000000000:ℚ) (4327884886681,4333052731977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8616229331/8565824000:ℚ) (10129321259279,10129915586659), powerIntervalFromScaled (51930247049/51394944000:ℚ) (10229513536366,10230573533922)⟩,⟨powerIntervalFromScaled (676386465373073157/1000000000000000000:ℚ) (5657939995842,5662533394822), powerIntervalFromScaled (87715762312576213/125000000000000000:ℚ) (5969315551585,5973705716326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15873526991931,15907053871321), powerIntervalFromScaled (21233491651/17131648000:ℚ) (16001355665370,16035739819996)⟩,⟨powerIntervalFromScaled (95869836765673157/1000000000000000000:ℚ) (328621969596,330225163775), powerIntervalFromScaled (15913190654426213/125000000000000000:ℚ) (496708630950,498838128022)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (109929517861/102789888000:ℚ) (11584278967661,11592060705158), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11649419556080,11657543536291)⟩,⟨powerIntervalFromScaled (136789102898061403/250000000000000000:ℚ) (4154585483945,4159788615932), powerIntervalFromScaled (142461573518184229/250000000000000000:ℚ) (4407898410894,4413046603589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51930247049/51394944000:ℚ) (10229513536366,10230573533922), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10330241901618,10331774599023)⟩,⟨powerIntervalFromScaled (169933326329761403/250000000000000000:ℚ) (5698765809690,5703333923633), powerIntervalFromScaled (176330709300559229/250000000000000000:ℚ) (6013934549944,6018293668405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (16001355665370,16035739819996), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907)⟩,⟨powerIntervalFromScaled (24102902882661403/250000000000000000:ℚ) (331330535133,332943048947), powerIntervalFromScaled (32034656075459229/250000000000000000:ℚ) (501450453439,503593461861)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11649419556080,11657543536291), powerIntervalFromScaled (110493182491/102789888000:ℚ) (11714758673638,11723227619266)⟩,⟨powerIntervalFromScaled (69278267341253451/125000000000000000:ℚ) (4233008171308,4238196585623), powerIntervalFromScaled (577118034571118827/1000000000000000000:ℚ) (4490069556103,4495195412996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10330241901618,10331774599023), powerIntervalFromScaled (698613189/685265920:ℚ) (10431506810965,10433519268190)⟩,⟨powerIntervalFromScaled (85399621729703451/125000000000000000:ℚ) (5741113491780,5745654938100), powerIntervalFromScaled (709035800017318827/1000000000000000000:ℚ) (6060104465138,6064430961985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16258685315896,16294809435108)⟩,⟨powerIntervalFromScaled (12133494643228451/125000000000000000:ℚ) (334621209727,336245003527), powerIntervalFromScaled (129085825727518827/1000000000000000000:ℚ) (506858846348,509017187262)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (110493182491/102789888000:ℚ) (11714758673638,11723227619266), powerIntervalFromScaled (55387507403/51394944000:ℚ) (11780296416693,11789113056907)⟩,⟨powerIntervalFromScaled (22457891131026219/40000000000000000:ℚ) (4313583366475,4318754503571), powerIntervalFromScaled (584540089808756617/1000000000000000000:ℚ) (4574428188911,4579528887192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/685265920:ℚ) (10431506810965,10433519268190), powerIntervalFromScaled (26314430119/25697472000:ℚ) (10533308718693,10535808025923)⟩,⟨powerIntervalFromScaled (27471111254962219/40000000000000000:ℚ) (5784996524522,5789509867108), powerIntervalFromScaled (712865276076056617/1000000000000000000:ℚ) (6107838983931,6112131227116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16258685315896,16294809435108), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16388187064896,16425193926454)⟩,⟨powerIntervalFromScaled (3913567652838219/40000000000000000:ℚ) (338500893924,340137927355), powerIntervalFromScaled (130147425582956617/1000000000000000000:ℚ) (512942008040,515117495881)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (55387507403/51394944000:ℚ) (11780296416693,11789113056907), powerIntervalFromScaled (6532755713/6046464000:ℚ) (11846032881405,11855199951828)⟩,⟨powerIntervalFromScaled (568820175884285177/1000000000000000000:ℚ) (4396341569273,4401492729248), powerIntervalFromScaled (592112782089574239/1000000000000000000:ℚ) (4661004492503,4666077066856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26314430119/25697472000:ℚ) (10533308718693,10535808025923), powerIntervalFromScaled (52861731301/51394944000:ℚ) (10635648077454,10638641354999)⟩,⟨powerIntervalFromScaled (690476035567185177/1000000000000000000:ℚ) (5830428673872,5834912421258), powerIntervalFromScaled (716811551889574239/1000000000000000000:ℚ) (6157152063411,6161408362394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16388187064896,16425193926454), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16518247275772,16556145421603)⟩,⟨powerIntervalFromScaled (98725628906785177/1000000000000000000:ℚ) (342977384267,344629615009), powerIntervalFromScaled (131323717269274239/1000000000000000000:ℚ) (519708881693,521903322611)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (6532755713/6046464000:ℚ) (11846032881405,11855199951828), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11911968163738,11921488406432)⟩,⟨powerIntervalFromScaled (288172587154374561/500000000000000000:ℚ) (4481313608938,4486441948542), powerIntervalFromScaled (74979553875612847/125000000000000000:ℚ) (4749828959563,4754870299281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52861731301/51394944000:ℚ) (10635648077454,10638641354999), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10738525338281,10742019736491)⟩,⟨powerIntervalFromScaled (347146020651424561/500000000000000000:ℚ) (5877423988240,5881876591769), powerIntervalFromScaled (90109363925000347/125000000000000000:ℚ) (6208057929692,6212276533641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16518247275772,16556145421603), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029)⟩,⟨powerIntervalFromScaled (49863790974524561/500000000000000000:ℚ) (348059362603,349728745048), powerIntervalFromScaled (16576873946025347/125000000000000000:ℚ) (527169145502,529384335741)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11911968163738,11921488406432), powerIntervalFromScaled (111620511751/102789888000:ℚ) (11978102359455,11987978522918)⟩,⟨powerIntervalFromScaled (584022613452195899/1000000000000000000:ℚ) (4568530636744,4573633166401), powerIntervalFromScaled (60771135348301157/100000000000000000:ℚ) (4840932385310,4845939231417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10738525338281,10742019736491), powerIntervalFromScaled (53327473427/51394944000:ℚ) (10841940950601,10845943649778)⟩,⟨powerIntervalFromScaled (698226100766195899/1000000000000000000:ℚ) (5925996797256,5930416649242), powerIntervalFromScaled (72505563602871157/100000000000000000:ℚ) (6260571076477,6264750172478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16780044614567,16819751060026)⟩,⟨powerIntervalFromScaled (100845359741395899/1000000000000000000:ℚ) (353756382880,355444866744), powerIntervalFromScaled (13402153669111157/100000000000000000:ℚ) (535333201420,537570925646)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424)⟩ ![
    ⟨⟨powerIntervalFromScaled (111620511751/102789888000:ℚ) (11978102359455,11987978522918), powerIntervalFromScaled (223522855817/205579776000:ℚ) (12011244079707,12021299236247)⟩,⟨powerIntervalFromScaled (23807597884948093/40000000000000000:ℚ) (4696329881182,4701390319793), powerIntervalFromScaled (38024777739437441/62500000000000000:ℚ) (4848883679565,4853887398610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53327473427/51394944000:ℚ) (10841940950601,10845943649778), powerIntervalFromScaled (2095839567/2015488000:ℚ) (10893850778579,10898110330191)⟩,⟨powerIntervalFromScaled (28300353509172093/40000000000000000:ℚ) (6041103609654,6045443592529), powerIntervalFromScaled (45125786544774941/62500000000000000:ℚ) (6222334253848,6226542179467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16780044614567,16819751060026), powerIntervalFromScaled (5217130949/4111595520:ℚ) (16845843585232,16886007485385)⟩,⟨powerIntervalFromScaled (4348764888396093/40000000000000000:ℚ) (394696237338,396518250646), powerIntervalFromScaled (8012638644987441/62500000000000000:ℚ) (501812996842,503957035650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (223522855817/205579776000:ℚ) (12011244079707,12021299236247), powerIntervalFromScaled (55951172033/51394944000:ℚ) (12044435564127,12054670403276)⟩,⟨powerIntervalFromScaled (119833499705479483/200000000000000000:ℚ) (4742115248449,4747159395106), powerIntervalFromScaled (76552961476555977/125000000000000000:ℚ) (4895707312347,4900692241035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2015488000:ℚ) (10893850778579,10898110330191), powerIntervalFromScaled (5356034449/5139494400:ℚ) (10945895362245,10950413572560)⟩,⟨powerIntervalFromScaled (141918636319799483/200000000000000000:ℚ) (6067044937943,6071366487560), powerIntervalFromScaled (90520377740655977/125000000000000000:ℚ) (6249347511691,6253535104550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5217130949/4111595520:ℚ) (16845843585232,16886007485385), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16911782505407,16952406018717)⟩,⟨powerIntervalFromScaled (21878787396659483/200000000000000000:ℚ) (398269809189,400103180399), powerIntervalFromScaled (16120467657493477/125000000000000000:ℚ) (506160739894,508317106369)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087)⟩ ![
    ⟨⟨powerIntervalFromScaled (55951172033/51394944000:ℚ) (12044435564127,12054670403276), powerIntervalFromScaled (224086520447/205579776000:ℚ) (12077676824633,12088092036723)⟩,⟨powerIntervalFromScaled (603183370830468419/1000000000000000000:ℚ) (4788482737741,4793509743596), powerIntervalFromScaled (616488913546332903/1000000000000000000:ℚ) (4943115260581,4948080514593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/5139494400:ℚ) (10945895362245,10950413572560), powerIntervalFromScaled (107353560043/102789888000:ℚ) (10998074757329,11002853436337)⟩,⟨powerIntervalFromScaled (711707230869068419/1000000000000000000:ℚ) (6093391538983,6097694205711), powerIntervalFromScaled (726342933734532903/1000000000000000000:ℚ) (6276768432626,6280935215842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16911782505407,16952406018717), powerIntervalFromScaled (43631338617/34263296000:ℚ) (16977861422532,17018946710731)⟩,⟨powerIntervalFromScaled (110097903429668419/1000000000000000000:ℚ) (402008499763,403853704619), powerIntervalFromScaled (129754219418332903/1000000000000000000:ℚ) (510686212484,512855353887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (224086520447/205579776000:ℚ) (12077676824633,12088092036723), powerIntervalFromScaled (112184176381/102789888000:ℚ) (12110967873128,12121564149291)⟩,⟨powerIntervalFromScaled (607237605405536073/1000000000000000000:ℚ) (4835436364340,4840445361036), powerIntervalFromScaled (620592147764463387/1000000000000000000:ℚ) (4991111476592,4996056152108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107353560043/102789888000:ℚ) (10998074757329,11002853436337), powerIntervalFromScaled (17931071851/17131648000:ℚ) (11050389019465,11055429980872)⟩,⟨powerIntervalFromScaled (713851022247436073/1000000000000000000:ℚ) (6120145321953,6124428647979), powerIntervalFromScaled (728552354494863387/1000000000000000000:ℚ) (6304598914736,6308744403095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43631338617/34263296000:ℚ) (16977861422532,17018946710731), powerIntervalFromScaled (65563443457/51394944000:ℚ) (17044080383981,17085629612063)⟩,⟨powerIntervalFromScaled (110831059128336073/1000000000000000000:ℚ) (405913831707,407771344594), powerIntervalFromScaled (130573687974563387/1000000000000000000:ℚ) (515390962502,517573324167)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804)⟩ ![
    ⟨⟨powerIntervalFromScaled (112184176381/102789888000:ℚ) (12110967873128,12121564149291), powerIntervalFromScaled (224650185077/205579776000:ℚ) (12144308721503,12155086753671)⟩,⟨powerIntervalFromScaled (122266048691859491/200000000000000000:ℚ) (4882980161887,4887970261373), powerIntervalFromScaled (156183358260624319/250000000000000000:ℚ) (5039699930147,5044623103666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17931071851/17131648000:ℚ) (11050389019465,11055429980872), powerIntervalFromScaled (107819302169/102789888000:ℚ) (11102838204191,11108143265410)⟩,⟨powerIntervalFromScaled (143204918457079491/200000000000000000:ℚ) (6147308213138,6151571732352), powerIntervalFromScaled (182697829602199319/250000000000000000:ℚ) (6332840872537,6336964572380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (17044080383981,17085629612063), powerIntervalFromScaled (131359757977/102789888000:ℚ) (17110439437058,17152454773277)⟩,⟨powerIntervalFromScaled (22318688299739491/200000000000000000:ℚ) (409987376134,411857669969), powerIntervalFromScaled (32855545489299319/250000000000000000:ℚ) (520276581016,522472606235)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (224650185077/205579776000:ℚ) (12144308721503,12155086753671), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12177699381637,12188659862542)⟩,⟨powerIntervalFromScaled (615461326034330289/1000000000000000000:ℚ) (4931118182177,4936088476524), powerIntervalFromScaled (628912807801558589/1000000000000000000:ℚ) (5088884608255,5093785336419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107819302169/102789888000:ℚ) (11102838204191,11108143265410), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11155422366945,11160993349096)⟩,⟨powerIntervalFromScaled (718227977378930289/1000000000000000000:ℚ) (6174882155875,6179125393749), powerIntervalFromScaled (733059859532758589/1000000000000000000:ℚ) (6361496236927,6365597646033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131359757977/102789888000:ℚ) (17110439437058,17152454773277), powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867)⟩,⟨powerIntervalFromScaled (112385087801830289/1000000000000000000:ℚ) (414230751993,416114298118), powerIntervalFromScaled (132299736246058589/1000000000000000000:ℚ) (525344701743,527554831652)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12177699381637,12188659862542), powerIntervalFromScaled (225213849707/205579776000:ℚ) (12211139865397,12222283488569)⟩,⟨powerIntervalFromScaled (309815447005379471/500000000000000000:ℚ) (4979854494951,4984804056171), powerIntervalFromScaled (633130310309026739/1000000000000000000:ℚ) (5138669514962,5143546834376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11155422366945,11160993349096), powerIntervalFromScaled (7219002953/6852659200:ℚ) (11208141563069,11213980290970)⟩,⟨powerIntervalFromScaled (360230606885329471/500000000000000000:ℚ) (6202869110498,6207091583976), powerIntervalFromScaled (735358011778226739/1000000000000000000:ℚ) (6390566955121,6394645562600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867), powerIntervalFromScaled (131825500103/102789888000:ℚ) (17243578006975,17286532077253)⟩,⟨powerIntervalFromScaled (56603017571179471/500000000000000000:ℚ) (418645625414,420542893484), powerIntervalFromScaled (133206385572726739/1000000000000000000:ℚ) (530597000492,532821673953)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (225213849707/205579776000:ℚ) (12211139865397,12222283488569), powerIntervalFromScaled (112747841011/102789888000:ℚ) (12244630184640,12255957644405)⟩,⟨powerIntervalFromScaled (311919494053591057/500000000000000000:ℚ) (5029193187685,5034121067546), powerIntervalFromScaled (159346494670057017/250000000000000000:ℚ) (5189058671150,5193911598209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6852659200:ℚ) (11208141563069,11213980290970), powerIntervalFromScaled (54258957679/51394944000:ℚ) (11260995847809,11267104149973)⟩,⟨powerIntervalFromScaled (361362168775191057/500000000000000000:ℚ) (6231271054273,6235472271649), powerIntervalFromScaled (184421452228257017/250000000000000000:ℚ) (6420054990594,6424110276765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131825500103/102789888000:ℚ) (17243578006975,17286532077253), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17310357618084,17353784320784)⟩,⟨powerIntervalFromScaled (57028160234641057/500000000000000000:ℚ) (423233709038,425145166904), powerIntervalFromScaled (33535541130607017/250000000000000000:ℚ) (536035194604,538274848088)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675)⟩ ![
    ⟨⟨powerIntervalFromScaled (112747841011/102789888000:ℚ) (12244630184640,12255957644405), powerIntervalFromScaled (225777514337/205579776000:ℚ) (12278170351207,12289682342690)⟩,⟨powerIntervalFromScaled (125617129776447767/200000000000000000:ℚ) (5079138365389,5084043595234), powerIntervalFromScaled (25667194035183563/40000000000000000:ℚ) (5240056114348,5244883645057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54258957679/51394944000:ℚ) (11260995847809,11267104149973), powerIntervalFromScaled (108750786421/102789888000:ℚ) (11313985276315,11320364984944)⟩,⟨powerIntervalFromScaled (145003476931367767/200000000000000000:ℚ) (6260089981337,6264269442141), powerIntervalFromScaled (29601731382507563/40000000000000000:ℚ) (6449962323012,6453993759298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17310357618084,17353784320784), powerIntervalFromScaled (44097080743/34263296000:ℚ) (17377277509361,17421179025741)⟩,⟨powerIntervalFromScaled (22987196115427767/200000000000000000:ℚ) (427996761326,429922874925), powerIntervalFromScaled (5404284301407563/40000000000000000:ℚ) (541661042380,543916109848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (225777514337/205579776000:ℚ) (12278170351207,12289682342690), powerIntervalFromScaled (56514836663/51394944000:ℚ) (12311760376930,12323457596053)⟩,⟨powerIntervalFromScaled (632370916736212769/1000000000000000000:ℚ) (5129694150404,5134575740968), powerIntervalFromScaled (646011964722025799/1000000000000000000:ℚ) (5291665898531,5296467008333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108750786421/102789888000:ℚ) (11313985276315,11320364984944), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11367109903640,11373762854619)⟩,⟨powerIntervalFromScaled (727340390879612769/1000000000000000000:ℚ) (6289327902647,6293485097527), powerIntervalFromScaled (742430472211225799/1000000000000000000:ℚ) (6480290948167,6484297996975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44097080743/34263296000:ℚ) (17377277509361,17421179025741), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17444337727773,17488716242330)⟩,⟨powerIntervalFromScaled (115845052108512769/1000000000000000000:ℚ) (432936585871,434877819102), powerIntervalFromScaled (136101248906625799/1000000000000000000:ℚ) (547476342492,549747255272)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (56514836663/51394944000:ℚ) (12311760376930,12323457596053), powerIntervalFromScaled (113311505641/102789888000:ℚ) (12379090053109,12391159818457)⟩,⟨powerIntervalFromScaled (158326797944302207/250000000000000000:ℚ) (5140760804591,5145637125605), powerIntervalFromScaled (131631011505220477/200000000000000000:ℚ) (5437172023323,5441894806193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11367109903640,11373762854619), powerIntervalFromScaled (10944939961/10278988800:ℚ) (11473764974486,11480969932532)⟩,⟨powerIntervalFromScaled (181081545092427207/250000000000000000:ℚ) (6251398564271,6255584606510), powerIntervalFromScaled (150524020971020477/200000000000000000:ℚ) (6610247801661,6614148074539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17444337727773,17488716242330), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17578879333534,17624218410883)⟩,⟨powerIntervalFromScaled (27500333133652207/250000000000000000:ℚ) (401494974259,403338556667), powerIntervalFromScaled (28979464488360477/200000000000000000:ℚ) (599767459217,602176995273)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (113311505641/102789888000:ℚ) (12379090053109,12391159818457), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12446619307589,12459064412386)⟩,⟨powerIntervalFromScaled (80257625556863283/125000000000000000:ℚ) (5244590547335,5249415785609), powerIntervalFromScaled (667097555066604049/1000000000000000000:ℚ) (5545114431270,5549775516594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/10278988800:ℚ) (11473764974486,11480969932532), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11580961498875,11588725851609)⟩,⟨powerIntervalFromScaled (91136857566575783/125000000000000000:ℚ) (6311438372286,6315578600539), powerIntervalFromScaled (757630062928904049/1000000000000000000:ℚ) (6674439863924,6678286048288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17578879333534,17624218410883), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697)⟩,⟨powerIntervalFromScaled (13992290377975783/125000000000000000:ℚ) (411834323290,413710392918), powerIntervalFromScaled (147118627024104049/1000000000000000000:ℚ) (613207185834,615651274498)⟩⟩])

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12446619307589,12459064412386), powerIntervalFromScaled (113875170271/102789888000:ℚ) (12514348234590,12527171478410)⟩,⟨powerIntervalFromScaled (162742470110224781/250000000000000000:ℚ) (5350925239324,5355695128435), powerIntervalFromScaled (676193771256880091/1000000000000000000:ℚ) (5655592254754,5660187095056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11580961498875,11588725851609), powerIntervalFromScaled (18396813977/17131648000:ℚ) (11688699913828,11697031078157)⟩,⟨powerIntervalFromScaled (183495980116549781/250000000000000000:ℚ) (6373180247891,6377272515325), powerIntervalFromScaled (762759552128280091/1000000000000000000:ℚ) (6740364583512,6744154304625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17849648529804,17896935088905)⟩,⟨powerIntervalFromScaled (28498379847849781/250000000000000000:ℚ) (422894302694,424804713306), powerIntervalFromScaled (149457421039280091/1000000000000000000:ℚ) (627458241940,629938509584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (113875170271/102789888000:ℚ) (12514348234590,12527171478410), powerIntervalFromScaled (57078501293/51394944000:ℚ) (12582276928144,12595481116897)⟩,⟨powerIntervalFromScaled (132006827233447219/200000000000000000:ℚ) (5459798619616,5464508720414), powerIntervalFromScaled (10710062516890241/15625000000000000:ℚ) (5768638718472,5773162592593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18396813977/17131648000:ℚ) (11688699913828,11697031078157), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11796980654867,11805886076906)⟩,⟨powerIntervalFromScaled (147798728033267219/200000000000000000:ℚ) (6436640976630,6440683060590), powerIntervalFromScaled (6000069009040433/7812500000000000:ℚ) (6808038781327,6811769586034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17849648529804,17896935088905), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17985876865936,18034150395527)⟩,⟨powerIntervalFromScaled (23233441660847219/200000000000000000:ℚ) (434691417157,436638002071), powerIntervalFromScaled (1186827902809183/7812500000000000:ℚ) (642536858563,645054902856)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (57078501293/51394944000:ℚ) (12582276928144,12595481116897), powerIntervalFromScaled (114438834901/102789888000:ℚ) (12650405482093,12663993428020)⟩,⟨powerIntervalFromScaled (669254085676156179/1000000000000000000:ℚ) (5571244682735,5575890380475), powerIntervalFromScaled (694848537287708189/1000000000000000000:ℚ) (5884287286835,5888735297166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11796980654867,11805886076906), powerIntervalFromScaled (55656184057/51394944000:ℚ) (11905804156026,11915291311018)⟩,⟨powerIntervalFromScaled (744124297376356179/1000000000000000000:ℚ) (6501837606694,6505827206828), powerIntervalFromScaled (773378164615408189/1000000000000000000:ℚ) (6877479526243,6881148881152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17985876865936,18034150395527), powerIntervalFromScaled (67426411961/51394944000:ℚ) (18122668189398,18171937543479)⟩,⟨powerIntervalFromScaled (118459674130256179/1000000000000000000:ℚ) (447242822923,449227392885), powerIntervalFromScaled (154488543508508189/1000000000000000000:ℚ) (658459825747,661017213525)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (114438834901/102789888000:ℚ) (12650405482093,12663993428020), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12718733990095,12732708511752)⟩,⟨powerIntervalFromScaled (42414377541232471/62500000000000000:ℚ) (5685297672777,5689874174251), powerIntervalFromScaled (704407670428309063/1000000000000000000:ℚ) (6002571658415,6006938728149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55656184057/51394944000:ℚ) (11905804156026,11915291311018), powerIntervalFromScaled (232871063/214145600:ℚ) (12015170849869,12025247242101)⟩,⟨powerIntervalFromScaled (46836010476551221/62500000000000000:ℚ) (6568787446555,6572722182921), powerIntervalFromScaled (778867803035009063/1000000000000000000:ℚ) (6948704132735,6952309422387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (18122668189398,18171937543479), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576)⟩,⟨powerIntervalFromScaled (7554449936082471/62500000000000000:ℚ) (460566301895,462590642892), powerIntervalFromScaled (157181399697809063/1000000000000000000:ℚ) (675244473668,677842738765)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12718733990095,12732708511752), powerIntervalFromScaled (115002499531/102789888000:ℚ) (12787262545618,12801626467870)⟩,⟨powerIntervalFromScaled (688162310498538327/1000000000000000000:ℚ) (5801992077648,5806494408338), powerIntervalFromScaled (89265211111446129/125000000000000000:ℚ) (6123525760511,6127806630904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (12015170849869,12025247242101), powerIntervalFromScaled (56121926183/51394944000:ℚ) (12125081167493,12135754330222)⟩,⟨powerIntervalFromScaled (754749524263338327/1000000000000000000:ℚ) (6637508062534,6641385473718), powerIntervalFromScaled (98059750364271129/125000000000000000:ℚ) (7021730158425,7025268683469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18397941278062,18449228945541)⟩,⟨powerIntervalFromScaled (123402062731438327/1000000000000000000:ℚ) (474680235831,476746106836), powerIntervalFromScaled (19999100107808629/125000000000000000:ℚ) (692908653750,695549294793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (115002499531/102789888000:ℚ) (12787262545618,12801626467870), powerIntervalFromScaled (57642165923/51394944000:ℚ) (12855991241945,12870747395954)⟩,⟨powerIntervalFromScaled (348925601149883549/500000000000000000:ℚ) (5921362623451,5925785624693), powerIntervalFromScaled (723990878939397781/1000000000000000000:ℚ) (6247183743865,6251372971517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56121926183/51394944000:ℚ) (12125081167493,12135754330222), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12235535538543,12246813033916)⟩,⟨powerIntervalFromScaled (380122319251783549/500000000000000000:ℚ) (6708017276315,6711834817540), powerIntervalFromScaled (790209016751897781/1000000000000000000:ℚ) (7096575401607,7100044376970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18397941278062,18449228945541), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18536423780561,18588733988013)⟩,⟨powerIntervalFromScaled (63026271546933549/500000000000000000:ℚ) (489603580783,491712711450), powerIntervalFromScaled (162923005694997781/1000000000000000000:ℚ) (711470719876,714155198046)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (57642165923/51394944000:ℚ) (12855991241945,12870747395954), powerIntervalFromScaled (115566164161/102789888000:ℚ) (12924920172176,12940071395391)⟩,⟨powerIntervalFromScaled (707697020932450553/1000000000000000000:ℚ) (6043444268993,6047782595154), powerIntervalFromScaled (734015524740718239/1000000000000000000:ℚ) (6373579977500,6377671931642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12235535538543,12246813033916), powerIntervalFromScaled (18862556103/17131648000:ℚ) (12346534391223,12358423810198)⟩,⟨powerIntervalFromScaled (765861779451750553/1000000000000000000:ℚ) (6780333162372,6784088203609), powerIntervalFromScaled (796061095080918239/1000000000000000000:ℚ) (7173257898698,7176654451759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18536423780561,18588733988013), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18675470744996,18728812448551)⟩,⟨powerIntervalFromScaled (128822915616450553/1000000000000000000:ℚ) (505355841916,507509930208), powerIntervalFromScaled (165972270879118239/1000000000000000000:ℚ) (730949509779,733679246537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (115566164161/102789888000:ℚ) (12924920172176,12940071395391), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12994049429224,13009598565372)⟩,⟨powerIntervalFromScaled (358850034532405893/500000000000000000:ℚ) (6168272200462,6172520316134), powerIntervalFromScaled (74419590840498451/100000000000000000:ℚ) (6502749043693,6506737903494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18862556103/17131648000:ℚ) (12346534391223,12358423810198), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12458078152306,12470587114575)⟩,⟨powerIntervalFromScaled (385800607072255893/500000000000000000:ℚ) (6854474045374,6858163869455), powerIntervalFromScaled (80203448650028451/100000000000000000:ℚ) (7251795921669,7255117090431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18675470744996,18728812448551), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642)⟩,⟨powerIntervalFromScaled (65856726868905893/500000000000000000:ℚ) (521957048816,524157758596), powerIntervalFromScaled (16914085112298451/100000000000000000:ℚ) (751364326681,754140701466)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12994049429224,13009598565372), powerIntervalFromScaled (116129828791/102789888000:ℚ) (13063379105821,13079329004896)⟩,⟨powerIntervalFromScaled (727860647198134057/1000000000000000000:ℚ) (6295881826216,6300034003419), powerIntervalFromScaled (754532310014382731/1000000000000000000:ℚ) (6634725733074,6638605484960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12458078152306,12470587114575), powerIntervalFromScaled (11410682087/10278988800:ℚ) (12570167247145,12583303401057)⟩,⟨powerIntervalFromScaled (777463207582034057/1000000000000000000:ℚ) (6930458497521,6934080298243), powerIntervalFromScaled (808129437706182731/1000000000000000000:ℚ) (7332207975414,7335450706675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642), powerIntervalFromScaled (68823638339/51394944000:ℚ) (18955259523058,19010691188710)⟩,⟨powerIntervalFromScaled (134724428816734057/1000000000000000000:ℚ) (539427731385,541676689956), powerIntervalFromScaled (172428999190282731/1000000000000000000:ℚ) (772734921228,775559269131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (116129828791/102789888000:ℚ) (13063379105821,13079329004896), powerIntervalFromScaled (58205830553/51394944000:ℚ) (13132909294514,13149262812768)⟩,⟨powerIntervalFromScaled (738179053700904261/1000000000000000000:ℚ) (6426308771715,6430359087122), powerIntervalFromScaled (765025007655821313/1000000000000000000:ℚ) (6769545039855,6773309474846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/10278988800:ℚ) (12570167247145,12583303401057), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12682802099683,12696573122168)⟩,⟨powerIntervalFromScaled (783448022760904261/1000000000000000000:ℚ) (7008305335832,7011856216069), powerIntervalFromScaled (814346193523421313/1000000000000000000:ℚ) (7414512795106,7417673942636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68823638339/51394944000:ℚ) (18955259523058,19010691188710), powerIntervalFromScaled (34528254701/25697472000:ℚ) (19096002065860,19152492248116)⟩,⟨powerIntervalFromScaled (137856110166104261/1000000000000000000:ℚ) (557788896408,560087692009), powerIntervalFromScaled (175836965932121313/1000000000000000000:ℚ) (795081473805,797955083213)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (58205830553/51394944000:ℚ) (13132909294514,13149262812768), powerIntervalFromScaled (116693493421/102789888000:ℚ) (13202640087670,13219400087602)⟩,⟨powerIntervalFromScaled (374327792421284583/500000000000000000:ℚ) (6559588874603,6563531206769), powerIntervalFromScaled (775674277452229647/1000000000000000000:ℚ) (6907242157198,6910884868252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12682802099683,12696573122168), powerIntervalFromScaled (57519152561/51394944000:ℚ) (12795983132463,12810396728957)⟩,⟨powerIntervalFromScaled (394777960353534583/500000000000000000:ℚ) (7088033619413,7091510589226), powerIntervalFromScaled (820684996935329647/1000000000000000000:ℚ) (7498729343512,7501805666226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (19096002065860,19152492248116), powerIntervalFromScaled (4619292031/3426329600:ℚ) (19237310528961,19294868285171)⟩,⟨powerIntervalFromScaled (70554382542834583/500000000000000000:ℚ) (577062004846,579412184119), powerIntervalFromScaled (179365000317629647/1000000000000000000:ℚ) (818424577244,821348687470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (116693493421/102789888000:ℚ) (13202640087670,13219400087602), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13272571577476,13289740927823)⟩,⟨powerIntervalFromScaled (379645267412511751/500000000000000000:ℚ) (6695758179893,6699586206510), powerIntervalFromScaled (786480393591941889/1000000000000000000:ℚ) (7047852472678,7051366852057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57519152561/51394944000:ℚ) (12795983132463,12810396728957), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12909710766640,12924774671007)⟩,⟨powerIntervalFromScaled (397893580253311751/500000000000000000:ℚ) (7169662646671,7173062621417), powerIntervalFromScaled (827146089112641889/1000000000000000000:ℚ) (7584876808280,7587864968415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4619292031/3426329600:ℚ) (19237310528961,19294868285171), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140)⟩,⟨powerIntervalFromScaled (72241329446661751/500000000000000000:ℚ) (597268949916,599672015337), powerIntervalFromScaled (183013349462841889/1000000000000000000:ℚ) (842785219985,845761018873)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13272571577476,13289740927823), powerIntervalFromScaled (117257158051/102789888000:ℚ) (13342703855936,13360285431663)⟩,⟨powerIntervalFromScaled (192521048953730897/250000000000000000:ℚ) (6834852935311,6838560130471), powerIntervalFromScaled (797443628358806283/1000000000000000000:ℚ) (7191411563896,7194790800544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12909710766640,12924774671007), powerIntervalFromScaled (19328298229/17131648000:ℚ) (13023985421989,13039707396449)⟩,⟨powerIntervalFromScaled (200535499834080897/250000000000000000:ℚ) (7253211952497,7256531750937), powerIntervalFromScaled (833729709442406283/1000000000000000000:ℚ) (7672974599210,7675871160501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140), powerIntervalFromScaled (69755122591/51394944000:ℚ) (19521626663479,19581346840247)⟩,⟨powerIntervalFromScaled (36994513739130897/250000000000000000:ℚ) (618432035990,620889443275), powerIntervalFromScaled (186782258660106283/1000000000000000000:ℚ) (868184769715,871213391234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (117257158051/102789888000:ℚ) (13342703855936,13360285431663), powerIntervalFromScaled (58769495183/51394944000:ℚ) (13413037014877,13431033697167)⟩,⟨powerIntervalFromScaled (781036857974549883/1000000000000000000:ℚ) (6976909586759,6980489218231), powerIntervalFromScaled (40428212608039509/50000000000000000:ℚ) (7337955194204,7341192271140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19328298229/17131648000:ℚ) (13023985421989,13039707396449), powerIntervalFromScaled (232871063/205579776:ℚ) (13138807516919,13155195351970)⟩,⟨powerIntervalFromScaled (808620692494249883/1000000000000000000:ℚ) (7338701305439,7341937647852), powerIntervalFromScaled (42021804777774509/50000000000000000:ℚ) (7763042345494,7765843771356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69755122591/51394944000:ℚ) (19521626663479,19581346840247), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19664635056146,19725450129683)⟩,⟨powerIntervalFromScaled (151595214722949883/1000000000000000000:ℚ) (640573958345,643087113833), powerIntervalFromScaled (9533598570324509/50000000000000000:ℚ) (894644957507,897727479331)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (58769495183/51394944000:ℚ) (13413037014877,13431033697167), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13554306340613,13573141904402)⟩,⟨powerIntervalFromScaled (785033201270565233/1000000000000000000:ℚ) (7028969986699,7032501833581), powerIntervalFromScaled (209583038099716729/250000000000000000:ℚ) (7734750620775,7737582091252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13138807516919,13155195351970), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13370095692361,13387838732842)⟩,⟨powerIntervalFromScaled (803563518426565233/1000000000000000000:ℚ) (7271942652205,7275244287568), powerIntervalFromScaled (216438775548666729/250000000000000000:ℚ) (8106032281316,8108457946194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19664635056146,19725450129683), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175)⟩,⟨powerIntervalFromScaled (140808726393265233/1000000000000000000:ℚ) (575275593953,577621049658), powerIntervalFromScaled (53293087067991729/250000000000000000:ℚ) (1052483472202,1055865348100)⟩⟩])

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13554306340613,13573141904402), powerIntervalFromScaled (59333159813/51394944000:ℚ) (13696380285734,13716066330129)⟩,⟨powerIntervalFromScaled (807695294769224823/1000000000000000000:ℚ) (7326471041063,7329719410136), powerIntervalFromScaled (430859808371974739/500000000000000000:ℚ) (8051053791505,8053541101242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13370095692361,13387838732842), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13603578613219,13622708358649)⟩,⟨powerIntervalFromScaled (817031091917224823/1000000000000000000:ℚ) (7450147614690,7453273035315), powerIntervalFromScaled (440070340784574739/500000000000000000:ℚ) (8302969016622,8305169534971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20242345832151,20307632318705)⟩,⟨powerIntervalFromScaled (148538695911624823/1000000000000000000:ℚ) (621847905684,624313986210), powerIntervalFromScaled (110957410996324739/500000000000000000:ℚ) (1115941032264,1119433423083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (59333159813/51394944000:ℚ) (13696380285734,13716066330129), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (166199583405428057/200000000000000000:ℚ) (7636380796356,7639315581479), powerIntervalFromScaled (442870985713412769/500000000000000000:ℚ) (8380049739589,8382160316824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13603578613219,13622708358649), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (166199583405428057/200000000000000000:ℚ) (7636380796356,7639315581479), powerIntervalFromScaled (447511069339162769/500000000000000000:ℚ) (8508246605606,8510205366991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20242345832151,20307632318705), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (31351935020588057/200000000000000000:ℚ) (672607115344,675198997267), powerIntervalFromScaled (115572708392562769/500000000000000000:ℚ) (1184191520820,1187797029892)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T35Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T35Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T35Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T35Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T35Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T35Pack4Fast.wy smallRowParametersB9T35Pack4Fast.wz smallRowParametersB9T35Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T36Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8731520273129/8000000000000:ℚ),(2760056273129/8000000000000:ℚ),(-30037/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/321218400:ℚ) (2932039817581,2948436772103), powerIntervalFromScaled (502768181/1606092000:ℚ) (776808920604,785883608417)⟩,⟨powerIntervalFromScaled (38840446030087231/500000000000000000:ℚ) (241884679229,243170881865), powerIntervalFromScaled (102959347069209049/125000000000000000:ℚ) (7538554524909,7541590264994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (85843723/377904000:ℚ) (383636148721,389364409827)⟩,⟨powerIntervalFromScaled (19181807435937231/500000000000000000:ℚ) (86558043689,87145823500), powerIntervalFromScaled (88712239271846549/125000000000000000:ℚ) (6068349337867,6072669956434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (31885837/160609200:ℚ) (285246474941,289895859246)⟩,⟨powerIntervalFromScaled (14262323746937231/500000000000000000:ℚ) (56213602888,56630146996), powerIntervalFromScaled (88712239271846549/125000000000000000:ℚ) (6068349337867,6072669956434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (502768181/1606092000:ℚ) (776808920604,785883608417), powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563)⟩,⟨powerIntervalFromScaled (132175477791715771/250000000000000000:ℚ) (3952056587664,3957287872154), powerIntervalFromScaled (960850569660996209/1000000000000000000:ℚ) (9434874977449,9435657066157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (383636148721,389364409827), powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037)⟩,⟨powerIntervalFromScaled (131775260214365771/250000000000000000:ℚ) (3934637937671,3939870963371), powerIntervalFromScaled (921198649801996209/1000000000000000000:ℚ) (8873118008382,8874629763908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (285246474941,289895859246), powerIntervalFromScaled (12240313/200761500:ℚ) (21244504262,21847184709)⟩,⟨powerIntervalFromScaled (131230272672565771/250000000000000000:ℚ) (3910957296388,3916192512956), powerIntervalFromScaled (911251794743896209/1000000000000000000:ℚ) (8733904539669,8735589414456)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563), powerIntervalFromScaled (12240313/160609200:ℚ) (34709521768,35614627714)⟩,⟨powerIntervalFromScaled (219248415190166113/250000000000000000:ℚ) (8259760177738,8262010669155), powerIntervalFromScaled (124874909741377571/125000000000000000:ℚ) (9985426603171,9985447353798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037), powerIntervalFromScaled (1530954473/12848736000:ℚ) (92773536967,94768301196)⟩,⟨powerIntervalFromScaled (217769573353116113/250000000000000000:ℚ) (8178733293917,8181076628138), powerIntervalFromScaled (124668906605177571/125000000000000000:ℚ) (9961441135814,9961495972716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (21244504262,21847184709), powerIntervalFromScaled (306312941/1606092000:ℚ) (261137256873,265500221953)⟩,⟨powerIntervalFromScaled (213501275334191113/250000000000000000:ℚ) (7946280173960,7948883478956), powerIntervalFromScaled (124403913906065071/125000000000000000:ℚ) (9930613969318,9930712494676)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/160609200:ℚ) (34709521768,35614627714), powerIntervalFromScaled (453196697/3212184000:ℚ) (134545726216,137206613067)⟩,⟨powerIntervalFromScaled (982350454237878621/1000000000000000000:ℚ) (9743952295439,9744312435101), powerIntervalFromScaled (103695009253983903/100000000000000000:ℚ) (10541939413655,10542733344829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (92773536967,94768301196), powerIntervalFromScaled (1515040877/8565824000:ℚ) (221228690345,225094506648)⟩,⟨powerIntervalFromScaled (973561664879778621/1000000000000000000:ℚ) (9617229463538,9617764316791), powerIntervalFromScaled (103114369101993903/100000000000000000:ℚ) (10456187579570,10456853180412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (261137256873,265500221953), powerIntervalFromScaled (821016319/3212184000:ℚ) (497293777341,504124159771)⟩,⟨powerIntervalFromScaled (945658699567478621/1000000000000000000:ℚ) (9218372423127,9219441524688), powerIntervalFromScaled (101430731902933903/100000000000000000:ℚ) (10208781400125,10209082411804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (453196697/3212184000:ℚ) (134545726216,137206613067), powerIntervalFromScaled (330793567/1606092000:ℚ) (309264876693,314190271462)⟩,⟨powerIntervalFromScaled (251995255414994511/250000000000000000:ℚ) (10116297850790,10116464763563), powerIntervalFromScaled (1060821101913315623/1000000000000000000:ℚ) (10896767207153,10898102657106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (221228690345,225094506648), powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595)⟩,⟨powerIntervalFromScaled (249404914761669511/250000000000000000:ℚ) (9965346304856,9965395597631), powerIntervalFromScaled (1052152805500415623/1000000000000000000:ℚ) (10767494130572,10768630350132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (497293777341,504124159771), powerIntervalFromScaled (257351689/803046000:ℚ) (817957086370,827318342658)⟩,⟨powerIntervalFromScaled (239167053635094511/250000000000000000:ℚ) (9375114284872,9375976310434), powerIntervalFromScaled (1024546296800815623/1000000000000000000:ℚ) (10359020042216,10359541443811)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (330793567/1606092000:ℚ) (309264876693,314190271462), powerIntervalFromScaled (306312941/1284873600:ℚ) (426649131940,432810528639)⟩,⟨powerIntervalFromScaled (515124492736923787/500000000000000000:ℚ) (10442993596010,10443639540644), powerIntervalFromScaled (264236469245635907/250000000000000000:ℚ) (10838915153726,10840161171940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595), powerIntervalFromScaled (265487967/1007744000:ℚ) (531530470221,538668053072)⟩,⟨powerIntervalFromScaled (509831616515273787/500000000000000000:ℚ) (10287284284845,10287700063710), powerIntervalFromScaled (261673346806960907/250000000000000000:ℚ) (10686323942294,10687336197601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (817957086370,827318342658), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1011235702082,1021823278716)⟩,⟨powerIntervalFromScaled (485673855233073787/500000000000000000:ℚ) (9585389239076,9585967618375), powerIntervalFromScaled (251519164003710907/250000000000000000:ℚ) (10088509657889,10088636514005)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1284873600:ℚ) (426649131940,432810528639), powerIntervalFromScaled (869977571/3212184000:ℚ) (564880797450,572307892524)⟩,⟨powerIntervalFromScaled (128753974332217291/125000000000000000:ℚ) (10439791526454,10440432704281), powerIntervalFromScaled (1056659450658373797/1000000000000000000:ℚ) (10834643003217,10835882434712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (531530470221,538668053072), powerIntervalFromScaled (7511550001/25697472000:ℚ) (668107203209,676375335752)⟩,⟨powerIntervalFromScaled (127453131291867291/125000000000000000:ℚ) (10286723967368,10287138924037), powerIntervalFromScaled (1046171316830273797/1000000000000000000:ℚ) (10678571902700,10679572364971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1011235702082,1021823278716), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1227066144178,1238823636242)⟩,⟨powerIntervalFromScaled (120422527535742291/125000000000000000:ℚ) (9471078285189,9471811685562), powerIntervalFromScaled (998200793644173797/1000000000000000000:ℚ) (9973803151320,9973840430539)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (869977571/3212184000:ℚ) (564880797450,572307892524), powerIntervalFromScaled (134796001/401523000:ℚ) (905996411158,915939548762)⟩,⟨powerIntervalFromScaled (125906447292123919/125000000000000000:ℚ) (10105651110519,10105802663119), powerIntervalFromScaled (132447119059332871/125000000000000000:ℚ) (10878183191304,10879489864822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (668107203209,676375335752), powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813)⟩,⟨powerIntervalFromScaled (124810202378986419/125000000000000000:ℚ) (9977890613148,9977922082176), powerIntervalFromScaled (131156788987345371/125000000000000000:ℚ) (10724375660970,10725445920093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1227066144178,1238823636242), powerIntervalFromScaled (144618763/321218400:ℚ) (1727958474301,1741803100069)⟩,⟨powerIntervalFromScaled (115583152900786419/125000000000000000:ℚ) (8921797120388,8923247604880), powerIntervalFromScaled (124169802225232871/125000000000000000:ℚ) (9903404190672,9903541164781)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (134796001/401523000:ℚ) (905996411158,915939548762), powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820)⟩,⟨powerIntervalFromScaled (464232726226517907/500000000000000000:ℚ) (8975257396457,8976640156583), powerIntervalFromScaled (518545179442212769/500000000000000000:ℚ) (10544013643070,10544810690775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813), powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820)⟩,⟨powerIntervalFromScaled (464232726226517907/500000000000000000:ℚ) (8975257396457,8976640156583), powerIntervalFromScaled (514187072703512769/500000000000000000:ℚ) (10415362721936,10415967579708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1727958474301,1741803100069), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (477447076285062769/500000000000000000:ℚ) (9349801110740,9350696832372)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T36Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820), powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437)⟩,⟨powerIntervalFromScaled (6332767588563/10000000000000:ℚ) (5140400973722,5145277466608), powerIntervalFromScaled (497960968139326213/500000000000000000:ℚ) (9940653415218,9940737727540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919)⟩,⟨powerIntervalFromScaled (6750304023081/10000000000000:ℚ) (5641424524373,5646028033031), powerIntervalFromScaled (497960968139326213/500000000000000000:ℚ) (9940653415218,9940737727540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (674132563/803046000:ℚ) (6804727547547,6816645239412)⟩,⟨powerIntervalFromScaled (1115063690147/2500000000000:ℚ) (3084962744249,3090136722819), powerIntervalFromScaled (440104187760476213/500000000000000000:ℚ) (8303899236004,8306098674985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (214818734515484377/1000000000000000000:ℚ) (1064344621268,1067747559421), powerIntervalFromScaled (220499823345208887/250000000000000000:ℚ) (8328521071894,8330691887387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449)⟩,⟨powerIntervalFromScaled (333646763520184377/1000000000000000000:ℚ) (2021201953411,2025812054928), powerIntervalFromScaled (230950151027808887/250000000000000000:ℚ) (8909647954296,8911113766079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6804727547547,6816645239412), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (173588030428308887/250000000000000000:ℚ) (5878164842654,5882616950922)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (190534977582834229/250000000000000000:ℚ) (6732390102342,6736186702427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (220364218337859229/250000000000000000:ℚ) (8321061379006,8323240877528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (588930576881696209/1000000000000000000:ℚ) (4624561326250,4629646020660)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907), powerIntervalFromScaled (4412615/3212184:ℚ) (20044323953962,20108069117835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (356474054186009063/1000000000000000000:ℚ) (2225740183770,2230510413329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578)⟩,⟨powerIntervalFromScaled (3043465512353451/125000000000000000:ℚ) (44635599549,44981129750), powerIntervalFromScaled (590371873211309063/1000000000000000000:ℚ) (4641056191581,4646135450707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23885847826114,23981002304976)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (83943916230121549/125000000000000000:ℚ) (5599122253872,5603751342663)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4412615/3212184:ℚ) (20044323953962,20108069117835), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (484142554067861673/1000000000000000000:ℚ) (3476365482487,3481603280101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (278644741081212769/500000000000000000:ℚ) (4267131509872,4272312871685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23885847826114,23981002304976), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (66602391305587231/500000000000000000:ℚ) (530587699951,532812347724), powerIntervalFromScaled (913945181284661673/1000000000000000000:ℚ) (8771532277712,8773170669767)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB9T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T36Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T36Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/321218400:ℚ) (2932039817581,2948436772103), powerIntervalFromScaled (1475256887/2141456000:ℚ) (4405028165405,4421474296389)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (221073714819562769/500000000000000000:ℚ) (3045969847825,3051133730771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2953011445098,2969429480909)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (322836769/535364000:ℚ) (3286505940733,3303171200443)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1475256887/2141456000:ℚ) (4405028165405,4421474296389), powerIntervalFromScaled (9599115763/12848736000:ℚ) (5265211380484,5280585794890)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (143102180976847427/500000000000000000:ℚ) (1616527924497,1620730879739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2953011445098,2969429480909), powerIntervalFromScaled (19124323/30232320:ℚ) (3651338592721,3668098264854)⟩,⟨powerIntervalFromScaled (40073995668940771/250000000000000000:ℚ) (694822085814,697467278229), powerIntervalFromScaled (215703016992197427/500000000000000000:ℚ) (2938783494524,2943915932105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3286505940733,3303171200443), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4218934732571,4235517012216)⟩,⟨powerIntervalFromScaled (25888526984890771/250000000000000000:ℚ) (367681729239,369416355134), powerIntervalFromScaled (199028292210447427/500000000000000000:ℚ) (2613793119552,2618795252655)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (9599115763/12848736000:ℚ) (5265211380484,5280585794890), powerIntervalFromScaled (2586672551/3212184000:ℚ) (6209695262564,6223158717748)⟩,⟨powerIntervalFromScaled (51251118517429513/500000000000000000:ℚ) (362254183173,363970916013), powerIntervalFromScaled (355741070770896209/1000000000000000000:ℚ) (2219076977574,2223842427044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3651338592721,3668098264854), powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716)⟩,⟨powerIntervalFromScaled (140027608869029513/500000000000000000:ℚ) (1566186647514,1570329504098), powerIntervalFromScaled (517128349547196209/1000000000000000000:ℚ) (3826672861405,3831914209509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4218934732571,4235517012216), powerIntervalFromScaled (120138137/160609200:ℚ) (5279624591751,5294975297384)⟩,⟨powerIntervalFromScaled (97660289535629513/500000000000000000:ℚ) (926592208276,929738321560), powerIntervalFromScaled (460368735562196209/1000000000000000000:ℚ) (3230523200952,3235728730673)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/3212184000:ℚ) (6209695262564,6223158717748), powerIntervalFromScaled (21440954849/25697472000:ℚ) (6713951282985,6726120575943)⟩,⟨powerIntervalFromScaled (51985766484441113/250000000000000000:ℚ) (1015087662535,1018401873936), powerIntervalFromScaled (80941666211462687/250000000000000000:ℚ) (1934611813812,1939145394883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4852171832581,4868147575990)⟩,⟨powerIntervalFromScaled (98435091483266113/250000000000000000:ℚ) (2572612035108,2577593684720), powerIntervalFromScaled (125403927000362687/250000000000000000:ℚ) (3660616991975,3665862624078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5279624591751,5294975297384), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5858902316872,5873157370979)⟩,⟨powerIntervalFromScaled (73309846608541113/250000000000000000:ℚ) (1674730055779,1678999710594), powerIntervalFromScaled (104193432981787687/250000000000000000:ℚ) (2794723518450,2799804875859)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (21440954849/25697472000:ℚ) (6713951282985,6726120575943), powerIntervalFromScaled (739617643/856582400:ℚ) (7239754745213,7250391754424)⟩,⟨powerIntervalFromScaled (43635661390358619/200000000000000000:ℚ) (1088676982795,1092122540494), powerIntervalFromScaled (40745079172027571/125000000000000000:ℚ) (1953737156758,1958288106185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4852171832581,4868147575990), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918)⟩,⟨powerIntervalFromScaled (82455774880478619/200000000000000000:ℚ) (2750928146085,2755991900969), powerIntervalFromScaled (64017322302077571/125000000000000000:ℚ) (3773007913829,3778251791329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5858902316872,5873157370979), powerIntervalFromScaled (878544601/1070728000:ℚ) (6471221117100,6484035636341)⟩,⟨powerIntervalFromScaled (58962783752018619/200000000000000000:ℚ) (1687844570397,1692128852455), powerIntervalFromScaled (51433191248440071/125000000000000000:ℚ) (2743026574173,2748087047826)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/856582400:ℚ) (7239754745213,7250391754424), powerIntervalFromScaled (45124633021/51394944000:ℚ) (7510783245100,7520561999441)⟩,⟨powerIntervalFromScaled (244014915600478621/1000000000000000000:ℚ) (1281438662221,1285195720915), powerIntervalFromScaled (296086918463962577/1000000000000000000:ℚ) (1698470989443,1702767016990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5522900424689,5537824398536)⟩,⟨powerIntervalFromScaled (442288675690978621/1000000000000000000:ℚ) (3047387315138,3052551577486), powerIntervalFromScaled (490656463248162577/1000000000000000000:ℚ) (3544704580176,3549946868893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6471221117100,6484035636341), powerIntervalFromScaled (431016251/513949440:ℚ) (6789865091779,6801824355086)⟩,⟨powerIntervalFromScaled (315888680035978621/1000000000000000000:ℚ) (1866426122700,1870895568712), powerIntervalFromScaled (372940281275262577/1000000000000000000:ℚ) (2377063580438,2381934869878)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (45124633021/51394944000:ℚ) (7510783245100,7520561999441), powerIntervalFromScaled (22936103731/25697472000:ℚ) (7787253877218,7796111489979)⟩,⟨powerIntervalFromScaled (23929579447001873/100000000000000000:ℚ) (1245500115417,1249202438883), powerIntervalFromScaled (28934272020663903/100000000000000000:ℚ) (1642412426444,1646645408128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5522900424689,5537824398536), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984)⟩,⟨powerIntervalFromScaled (44175684246951873/100000000000000000:ℚ) (3042051207328,3047214036510), powerIntervalFromScaled (48813100224773903/100000000000000000:ℚ) (3518159831162,3523400600423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6789865091779,6801824355086), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7116881006538,7127892069041)⟩,⟨powerIntervalFromScaled (30611773656381873/100000000000000000:ℚ) (1782930362718,1787316419398), powerIntervalFromScaled (36143453553873903/100000000000000000:ℚ) (2270997736248,2275799684535)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (22936103731/25697472000:ℚ) (7787253877218,7796111489979), powerIntervalFromScaled (15539927301/17131648000:ℚ) (8069184555725,8077057046457)⟩,⟨powerIntervalFromScaled (57923586040119511/250000000000000000:ℚ) (1188290100909,1191902220942), powerIntervalFromScaled (69937679002790939/250000000000000000:ℚ) (1563706780837,1567846617835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984), powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085)⟩,⟨powerIntervalFromScaled (109589143899419511/250000000000000000:ℚ) (3008004284649,3013157654430), powerIntervalFromScaled (120693183861140939/250000000000000000:ℚ) (3462047526316,3467284141665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7116881006538,7127892069041), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7452304740537,7462272481416)⟩,⟨powerIntervalFromScaled (73293200166144511/250000000000000000:ℚ) (1674176160086,1678445193899), powerIntervalFromScaled (86697000769790939/250000000000000000:ℚ) (2138196706166,2142901832508)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (15539927301/17131648000:ℚ) (8069184555725,8077057046457), powerIntervalFromScaled (5920919543/6424368000:ℚ) (8356592962707,8363415268684)⟩,⟨powerIntervalFromScaled (13828187403336801/62500000000000000:ℚ) (1111081916041,1114566030360), powerIntervalFromScaled (267357218962415623/1000000000000000000:ℚ) (1463827999110,1467841455789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796)⟩,⟨powerIntervalFromScaled (27008007208886801/62500000000000000:ℚ) (2945951196810,2951085908825), powerIntervalFromScaled (474627765969715623/1000000000000000000:ℚ) (3377296478923,3382524356306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7452304740537,7462272481416), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7796171570710,7804998722705)⟩,⟨powerIntervalFromScaled (17318290815705551/62500000000000000:ℚ) (1542111881969,1546225186007), powerIntervalFromScaled (329045200481215623/1000000000000000000:ℚ) (1980725576611,1985300581467)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/6424368000:ℚ) (8356592962707,8363415268684), powerIntervalFromScaled (9622986157/10278988800:ℚ) (8649496554837,8655202542223)⟩,⟨powerIntervalFromScaled (104004892057723787/500000000000000000:ℚ) (1015562102932,1018877184958), powerIntervalFromScaled (63053267095285907/250000000000000000:ℚ) (1344627842594,1348477675787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530)⟩,⟨powerIntervalFromScaled (211557650442373787/500000000000000000:ℚ) (2856879621376,2861984285057), powerIntervalFromScaled (115936682424585907/250000000000000000:ℚ) (3265109053141,3270320689094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7796171570710,7804998722705), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8148516194040,8156103371987)⟩,⟨powerIntervalFromScaled (128959850569523787/500000000000000000:ℚ) (1389171886952,1393084560931), powerIntervalFromScaled (77063801895210907/250000000000000000:ℚ) (1801093196611,1805497858817)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/10278988800:ℚ) (8649496554837,8655202542223), powerIntervalFromScaled (8143750871/8565824000:ℚ) (8947912569733,8952435044473)⟩,⟨powerIntervalFromScaled (24002384932854791/125000000000000000:ℚ) (903866677575,906967720070), powerIntervalFromScaled (234374708368673797/1000000000000000000:ℚ) (1208366720621,1212010933832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023)⟩,⟨powerIntervalFromScaled (51420791075979791/125000000000000000:ℚ) (2742063328804,2747123400240), powerIntervalFromScaled (450185873486373797/1000000000000000000:ℚ) (3126967067152,3132151135343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8148516194040,8156103371987), powerIntervalFromScaled (397992053/428291200:ℚ) (8509372748582,8515618477025)⟩,⟨powerIntervalFromScaled (29462592025954791/125000000000000000:ℚ) (1218337917068,1221997892151), powerIntervalFromScaled (284472744448373797/1000000000000000000:ℚ) (1602301213341,1606487414167)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (8143750871/8565824000:ℚ) (8947912569733,8952435044473), powerIntervalFromScaled (12589413527/12848736000:ℚ) (9561349759327,9563299438536)⟩,⟨powerIntervalFromScaled (17814448669948919/125000000000000000:ℚ) (585461255794,587833538583), powerIntervalFromScaled (27659221905795371/125000000000000000:ℚ) (1111248529542,1114732928154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957)⟩,⟨powerIntervalFromScaled (46298199964686419/125000000000000000:ℚ) (2353382350671,2358238754395), powerIntervalFromScaled (55172080289920371/125000000000000000:ℚ) (3038238295799,3043400092743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8509372748582,8515618477025), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9256755526973,9260005701691)⟩,⟨powerIntervalFromScaled (21605620380511419/125000000000000000:ℚ) (775451744695,778282130410), powerIntervalFromScaled (33140969670182871/125000000000000000:ℚ) (1446081372069,1450071374378)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (12589413527/12848736000:ℚ) (9561349759327,9563299438536), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (15154947201967907/500000000000000000:ℚ) (61410690042,61857950239), powerIntervalFromScaled (85777512033762769/500000000000000000:ℚ) (767036395097,769848034343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (200141576056512769/500000000000000000:ℚ) (2635116820495,2640129195610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9256755526973,9260005701691), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (15154947201967907/500000000000000000:ℚ) (61410690042,61857950239), powerIntervalFromScaled (101007223651462769/500000000000000000:ℚ) (973207521791,976443616110)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2436820682829/10000000000000:ℚ) (1278893369276,1282646599239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265)⟩,⟨powerIntervalFromScaled (75800598147/2000000000000:ℚ) (85039561103,85619188725), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3196156732273/10000000000000:ℚ) (1898588468437,1903088601068)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829), powerIntervalFromScaled (30411848141/25697472000:ℚ) (14461181655653,14485560545902)⟩,⟨powerIntervalFromScaled (38356228473019511/250000000000000000:ℚ) (651866782234,654407946991), powerIntervalFromScaled (267451729125115623/1000000000000000000:ℚ) (1464581802803,1468596248905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11572200301940,11579918763736)⟩,⟨powerIntervalFromScaled (23112449091484377/1000000000000000000:ℚ) (41375539501,41700339351), powerIntervalFromScaled (31654025041380489/250000000000000000:ℚ) (492795266795,494913564430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15436033061295,15466661960584)⟩,⟨powerIntervalFromScaled (57223902230444511/250000000000000000:ℚ) (1167439747874,1171018025299), powerIntervalFromScaled (365561870593315623/1000000000000000000:ℚ) (2308870920411,2313698422569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (30411848141/25697472000:ℚ) (14461181655653,14485560545902), powerIntervalFromScaled (5193237097/4282912000:ℚ) (15251087372508,15280508230060)⟩,⟨powerIntervalFromScaled (186809281109878621/1000000000000000000:ℚ) (868367732251,871396730384), powerIntervalFromScaled (31309186772263903/100000000000000000:ℚ) (1842404273315,1846850284733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11572200301940,11579918763736), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102088854261421379/1000000000000000000:ℚ) (360128107825,361837800014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15436033061295,15466661960584), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16458866559448,16496357191294)⟩,⟨powerIntervalFromScaled (284294421674078621/1000000000000000000:ℚ) (1600838380463,1605022848360), powerIntervalFromScaled (43467676384603903/100000000000000000:ℚ) (2971293922404,2976436477188)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (5193237097/4282912000:ℚ) (15251087372508,15280508230060), powerIntervalFromScaled (12613283921/10278988800:ℚ) (15654612992371,15686682750278)⟩,⟨powerIntervalFromScaled (240582209669040109/1000000000000000000:ℚ) (1255265034040,1258982374359), powerIntervalFromScaled (38830504587815071/125000000000000000:ℚ) (1821460055751,1825885270620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12631959897662,12645443775875)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (57216659201359891/1000000000000000000:ℚ) (154946285887,155869088146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16458866559448,16496357191294), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16983679033947,17024805033679)⟩,⟨powerIntervalFromScaled (361360128363040109/1000000000000000000:ℚ) (2270316766171,2275118246795), powerIntervalFromScaled (55557033130327571/125000000000000000:ℚ) (3069165949793,3074335923576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/10278988800:ℚ) (15654612992371,15686682750278), powerIntervalFromScaled (31906997023/25697472000:ℚ) (16063871126797,16098676249152)⟩,⟨powerIntervalFromScaled (50659756326258619/200000000000000000:ℚ) (1353067455187,1356929354206), powerIntervalFromScaled (326747515748496449/1000000000000000000:ℚ) (1960610951493,1965168077873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12631959897662,12645443775875), powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9793305567921381/200000000000000000:ℚ) (123503656740,124279356552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16983679033947,17024805033679), powerIntervalFromScaled (331943657/256974720:ℚ) (17517454588645,17562354532997)⟩,⟨powerIntervalFromScaled (77241077157778619/200000000000000000:ℚ) (2501214252913,2506158153158), powerIntervalFromScaled (473115344132996449/1000000000000000000:ℚ) (3361631879361,3366857812072)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (31906997023/25697472000:ℚ) (16063871126797,16098676249152), powerIntervalFromScaled (128375562533/102789888000:ℚ) (16270653907228,16306859411452)⟩,⟨powerIntervalFromScaled (34936114639160109/125000000000000000:ℚ) (1561575671765,1565712909356), powerIntervalFromScaled (80010533061862687/250000000000000000:ℚ) (1902279594616,1906783199051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13180806322469,13197438864524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3406675529464891/125000000000000000:ℚ) (52601849295,52996644770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17517454588645,17562354532997), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17787711061901,17834550464874)⟩,⟨powerIntervalFromScaled (53105907912260109/125000000000000000:ℚ) (2873929591586,2879040309685), powerIntervalFromScaled (118202809397412687/250000000000000000:ℚ) (3358484915849,3363710445349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (128375562533/102789888000:ℚ) (16270653907228,16306859411452), powerIntervalFromScaled (21520522829/17131648000:ℚ) (16478874625341,16516502457345)⟩,⟨powerIntervalFromScaled (284814218075818721/1000000000000000000:ℚ) (1605103588114,1609293103424), powerIntervalFromScaled (163161365995951351/500000000000000000:ℚ) (1956899321752,1961453117051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13180806322469,13197438864524), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24170540400081279/1000000000000000000:ℚ) (44163242705,44505791007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17787711061901,17834550464874), powerIntervalFromScaled (5610017971/4282912000:ℚ) (18060217319907,18109031447813)⟩,⟨powerIntervalFromScaled (436519933543118721/1000000000000000000:ℚ) (2989664000344,2994812047328), powerIntervalFromScaled (242787815519351351/500000000000000000:ℚ) (3491364454684,3496603400676)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836)⟩ ![
    ⟨⟨powerIntervalFromScaled (21520522829/17131648000:ℚ) (16478874625341,16516502457345), powerIntervalFromScaled (25974142283/20557977600:ℚ) (16688534868388,16727607083171)⟩,⟨powerIntervalFromScaled (72415506006516529/250000000000000000:ℚ) (1645053191287,1649289203432), powerIntervalFromScaled (6642581833535247/20000000000000000:ℚ) (2007823817445,2012422447960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13553760565367,13572592875190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5391943760008471/250000000000000000:ℚ) (37409841473,37708923824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (18060217319907,18109031447813), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18334976332212,18385800656764)⟩,⟨powerIntervalFromScaled (111949073370666529/250000000000000000:ℚ) (3102819551672,3107997918491), powerIntervalFromScaled (9958968980721247/20000000000000000:ℚ) (3621699500725,3626944601860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (25974142283/20557977600:ℚ) (16688534868388,16727607083171), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (73507152592716113/250000000000000000:ℚ) (1681299611194,1685576611588), powerIntervalFromScaled (168728579359232809/500000000000000000:ℚ) (2054912668526,2059551116936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13553760565367,13572592875190), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9835958528832809/500000000000000000:ℚ) (32717585333,32985452819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18334976332212,18385800656764), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (114668189188316113/250000000000000000:ℚ) (3213202384690,3218404658407), powerIntervalFromScaled (254962892945282809/500000000000000000:ℚ) (3749285519146,3754530169023)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (65/128:ℚ) (2251891446900,2267203051943)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (261984146153/205579776000:ℚ) (17005727796067,17047008175759)⟩,⟨powerIntervalFromScaled (306603400654939833/1000000000000000000:ℚ) (1787052151059,1791442453044), powerIntervalFromScaled (331583026395196209/1000000000000000000:ℚ) (2003017120785,2007611598828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13837190726834,13857726368434)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12654845662696209/1000000000000000000:ℚ) (17207091601,17363862237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18751345220081,18805251796093)⟩,⟨powerIntervalFromScaled (477838884212439833/1000000000000000000:ℚ) (3410630553857,3415862225478), powerIntervalFromScaled (507407388428596209/1000000000000000000:ℚ) (3722344006916,3727589274536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2251891446900,2267203051943), powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586)⟩ ![
    ⟨⟨powerIntervalFromScaled (261984146153/205579776000:ℚ) (17005727796067,17047008175759), powerIntervalFromScaled (43788620099/34263296000:ℚ) (17112180241238,17154207820871)⟩,⟨powerIntervalFromScaled (154259754985109183/500000000000000000:ℚ) (1803343071744,1807750020423), powerIntervalFromScaled (3337872355116339/10000000000000000:ℚ) (2022441608424,2027052766471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13837190726834,13857726368434), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13932376099832,13953489787130)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (137154321375339/10000000000000000:ℚ) (19347293688,19520302304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18751345220081,18805251796093), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18891264415147,18946216365097)⟩,⟨powerIntervalFromScaled (241540626185809183/500000000000000000:ℚ) (3465270666598,3470507555436), powerIntervalFromScaled (5129880899342339/10000000000000000:ℚ) (3782127611803,3787371135747)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586), powerIntervalFromScaled (67/128:ℚ) (2407147111260,2422780024950)⟩ ![
    ⟨⟨powerIntervalFromScaled (43788620099/34263296000:ℚ) (17112180241238,17154207820871), powerIntervalFromScaled (52695859007/41115955200:ℚ) (17218993747131,17261774121663)⟩,⟨powerIntervalFromScaled (6206270869804269/20000000000000000:ℚ) (1818638034886,1823060421458), powerIntervalFromScaled (67173886709160161/200000000000000000:ℚ) (2040844762558,2045471478090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13932376099832,13953489787130), powerIntervalFromScaled (239938839227/205579776000:ℚ) (14027916151010,14049613042122)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2930665118340161/200000000000000000:ℚ) (21304146729,21491703272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18891264415147,18946216365097), powerIntervalFromScaled (68950313093/51394944000:ℚ) (19031749001513,19087755346009)⟩,⟨powerIntervalFromScaled (9764439217622269/20000000000000000:ℚ) (3519114797679,3524355626539), powerIntervalFromScaled (103693511196080161/200000000000000000:ℚ) (3841116402032,3846356885596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2407147111260,2422780024950), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (52695859007/41115955200:ℚ) (17218993747131,17261774121663), powerIntervalFromScaled (3885689257/3023232000:ℚ) (17326168508720,17369707286553)⟩,⟨powerIntervalFromScaled (155992534098197831/500000000000000000:ℚ) (1832924939972,1837361581191), powerIntervalFromScaled (16891457803281053/50000000000000000:ℚ) (2058213097585,2062854278685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (14027916151010,14049613042122), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (773403160811053/50000000000000000:ℚ) (23051243459,23251569526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (19031749001513,19087755346009), powerIntervalFromScaled (1017399767/755808000:ℚ) (19172799342721,19229869127618)⟩,⟨powerIntervalFromScaled (246630296817297831/500000000000000000:ℚ) (3572141619576,3577385181144), powerIntervalFromScaled (26192267008606053/50000000000000000:ℚ) (3899288021819,3904524242933)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (69/128:ℚ) (2568065322165,2583983137280)⟩ ![
    ⟨⟨powerIntervalFromScaled (3885689257/3023232000:ℚ) (17326168508720,17369707286553), powerIntervalFromScaled (88324814639/68526592000:ℚ) (17433704720532,17478007523489)⟩,⟨powerIntervalFromScaled (61237042278139/195312500000000:ℚ) (1846192310298,1850642046667), powerIntervalFromScaled (339665944439542527/1000000000000000000:ℚ) (2074533735862,2079188319419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14220061128786,14242939959029)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16159187993542527/1000000000000000000:ℚ) (24566668248,24777915984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19172799342721,19229869127618), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19314415801323,19372558097667)⟩,⟨powerIntervalFromScaled (3113729624151073/6250000000000000:ℚ) (3624330281794,3629575437530), powerIntervalFromScaled (529121001857342527/1000000000000000000:ℚ) (3956620585553,3961851395710)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2568065322165,2583983137280), powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165)⟩ ![
    ⟨⟨powerIntervalFromScaled (88324814639/68526592000:ℚ) (17433704720532,17478007523489), powerIntervalFromScaled (132861009179/102789888000:ℚ) (17541602576647,17586675039945)⟩,⟨powerIntervalFromScaled (62991777183828423/200000000000000000:ℚ) (1858429290243,1862890984166), powerIntervalFromScaled (68275869135855023/200000000000000000:ℚ) (2089794404663,2094461354553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14220061128786,14242939959029), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14316666474502,14340144068564)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3345249708235023/200000000000000000:ℚ) (25832414765,26052681510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19314415801323,19372558097667), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19456598738882,19515822642851)⟩,⟨powerIntervalFromScaled (100605998799648423/200000000000000000:ℚ) (3675660402294,3680906081304), powerIntervalFromScaled (106858821193975023/200000000000000000:ℚ) (4013092669493,4018316992653)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165), powerIntervalFromScaled (71/128:ℚ) (2734679493156,2750843923110)⟩ ![
    ⟨⟨powerIntervalFromScaled (132861009179/102789888000:ℚ) (17541602576647,17586675039945), powerIntervalFromScaled (266469592799/205579776000:ℚ) (17649862270704,17695710042931)⟩,⟨powerIntervalFromScaled (31626033929950841/100000000000000000:ℚ) (1869625643152,1874098177064), powerIntervalFromScaled (3429689122919357/10000000000000000:ℚ) (2103983433739,2108661738970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14316666474502,14340144068564), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14413627336640,14437708909644)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171687989632357/10000000000000000:ℚ) (26833979404,27061319434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19456598738882,19515822642851), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19599348515980,19659663148834)⟩,⟨powerIntervalFromScaled (50775995552300841/100000000000000000:ℚ) (3726112059430,3731357257319), powerIntervalFromScaled (5393642228822357/10000000000000000:ℚ) (4068683303993,4073900135470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2734679493156,2750843923110), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (266469592799/205579776000:ℚ) (17649862270704,17695710042931), powerIntervalFromScaled (2226809727/1713164800:ℚ) (17758483995899,17805112738990)⟩,⟨powerIntervalFromScaled (317437604323394803/1000000000000000000:ℚ) (1879771749836,1884254024305), powerIntervalFromScaled (86108550533822759/250000000000000000:ℚ) (2117089753409,2121778426244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14413627336640,14437708909644), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4371599676547759/250000000000000000:ℚ) (27560078931,27792513185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19599348515980,19659663148834), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19742665492224,19804080000246)⟩,⟨powerIntervalFromScaled (512386228850994803/1000000000000000000:ℚ) (3775665784391,3780909562089), powerIntervalFromScaled (136082732065222759/250000000000000000:ℚ) (4123371966166,4128580371481)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/1713164800:ℚ) (17758483995899,17805112738990), powerIntervalFromScaled (134356158061/102789888000:ℚ) (17976814310304,18025022034184)⟩,⟨powerIntervalFromScaled (154259774703513413/500000000000000000:ℚ) (1803343407516,1807750356536), powerIntervalFromScaled (89197162069610317/250000000000000000:ℚ) (2228601930233,2233374204031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14706645101497,14732570043719)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6885862307985317/250000000000000000:ℚ) (53419267204,53819015144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19742665492224,19804080000246), powerIntervalFromScaled (35290205267/25697472000:ℚ) (20031002475738,20094644272769)⟩,⟨powerIntervalFromScaled (253468849519763413/500000000000000000:ℚ) (3717326069636,3722571421679), powerIntervalFromScaled (140937718034235317/250000000000000000:ℚ) (4339387425597,4344552574476)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (134356158061/102789888000:ℚ) (17976814310304,18025022034184), powerIntervalFromScaled (67551866251/51394944000:ℚ) (18196595056708,18246404568653)⟩,⟨powerIntervalFromScaled (309925805190713803/1000000000000000000:ℚ) (1815328957914,1819748020092), powerIntervalFromScaled (179583809745950169/500000000000000000:ℚ) (2250279822997,2255067412320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14706645101497,14732570043719), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13811174022100169/500000000000000000:ℚ) (53642306006,54043402139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (20031002475738,20094644272769), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20321612546998,20387518517099)⟩,⟨powerIntervalFromScaled (515344621734113803/1000000000000000000:ℚ) (3807461604411,3812703982017), powerIntervalFromScaled (286639507168250169/500000000000000000:ℚ) (4446629086124,4451767020435)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (67551866251/51394944000:ℚ) (18196595056708,18246404568653), powerIntervalFromScaled (45283768981/34263296000:ℚ) (18417827765047,18469261978225)⟩,⟨powerIntervalFromScaled (310827271284795751/1000000000000000000:ℚ) (1823025253150,1827452034008), powerIntervalFromScaled (14441707964139339/40000000000000000:ℚ) (2267412391595,2272211874340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15102325259455,15130781896013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1087787635291339/40000000000000000:ℚ) (52436862206,52830655879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20321612546998,20387518517099), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20614498548343,20682705773823)⟩,⟨powerIntervalFromScaled (523329020313795751/1000000000000000000:ℚ) (3893691091891,3898927777169), powerIntervalFromScaled (23295483146531339/40000000000000000:ℚ) (4549906535426,4555014777188)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (45283768981/34263296000:ℚ) (18417827765047,18469261978225), powerIntervalFromScaled (17074860173/12848736000:ℚ) (18640513958414,18693595891501)⟩,⟨powerIntervalFromScaled (155610442657179513/500000000000000000:ℚ) (1826388945153,1830819084921), powerIntervalFromScaled (362410566132686741/1000000000000000000:ℚ) (2279936235303,2284744295232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15102325259455,15130781896013), powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26257169048986741/1000000000000000000:ℚ) (49824538929,50202369810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20614498548343,20682705773823), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20909663307063,20980209067621)⟩,⟨powerIntervalFromScaled (265443981821979513/500000000000000000:ℚ) (3975881367895,3981110093775), powerIntervalFromScaled (591071883744686741/1000000000000000000:ℚ) (4649074076867,4654150663810)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (17074860173/12848736000:ℚ) (18640513958414,18693595891501), powerIntervalFromScaled (5493858233/4111595520:ℚ) (18864655153129,18919407929930)⟩,⟨powerIntervalFromScaled (311103650334737611/1000000000000000000:ℚ) (1825386891532,1829816031596), powerIntervalFromScaled (181633985743597427/500000000000000000:ℚ) (2287797438609,2292610832282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15503720096468,15534793671135)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12403272803847427/500000000000000000:ℚ) (45866070983,46219335451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20909663307063,20980209067621), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21207109635567,21280031407455)⟩,⟨powerIntervalFromScaled (538018585199637611/1000000000000000000:ℚ) (4053905874282,4059124803451), powerIntervalFromScaled (299665159619847427/500000000000000000:ℚ) (4743992433202,4749035898415)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/4111595520:ℚ) (18864655153129,18919407929930), powerIntervalFromScaled (23015671711/17131648000:ℚ) (19090252858805,19146699707876)⟩,⟨powerIntervalFromScaled (155236315938261281/500000000000000000:ℚ) (1819996290190,1824420038817), powerIntervalFromScaled (181805867326071373/500000000000000000:ℚ) (2290951645469,2295767168403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15503720096468,15534793671135), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15706564593399,15738978882107)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12810436894788719/500000000000000000:ℚ) (48075576630,48442611203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21207109635567,21280031407455), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21506840331565,21582175786751)⟩,⟨powerIntervalFromScaled (272359040060161281/500000000000000000:ℚ) (4127644523786,4132852227108), powerIntervalFromScaled (303579671269821373/500000000000000000:ℚ) (4834528613731,4839537964773)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (23015671711/17131648000:ℚ) (19090252858805,19146699707876), powerIntervalFromScaled (34897294787/25697472000:ℚ) (19545823808351,19605728904773)⟩,⟨powerIntervalFromScaled (284952230708882697/1000000000000000000:ℚ) (1606236653180,1610427506630), powerIntervalFromScaled (38646434781608327/100000000000000000:ℚ) (2503657580485,2508602820113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15706564593399,15738978882107), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (53416595831717303/1000000000000000000:ℚ) (140186579522,141041595119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21506840331565,21582175786751), powerIntervalFromScaled (9230075677/6424368000:ℚ) (22113165944389,22193442560827)⟩,⟨powerIntervalFromScaled (526610977984882697/1000000000000000000:ℚ) (3929310516173,3934544052498), powerIntervalFromScaled (64523571342148327/100000000000000000:ℚ) (5282406525573,5287212428554)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (34897294787/25697472000:ℚ) (19545823808351,19605728904773), powerIntervalFromScaled (14108432803/10278988800:ℚ) (20007238752294,20070696258041)⟩,⟨powerIntervalFromScaled (1398782240822019/5000000000000000:ℚ) (1563753452202,1567893346081), powerIntervalFromScaled (384853005283269573/1000000000000000000:ℚ) (2488466592945,2493403449911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16532294049165,16570288737918)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (315851751835481/5000000000000000:ℚ) (178979156586,180008101644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (22113165944389,22193442560827), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22728662239572,22814033033273)⟩,⟨powerIntervalFromScaled (2682453308841019/5000000000000000:ℚ) (4037147082031,4042368297265), powerIntervalFromScaled (659186682806469573/1000000000000000000:ℚ) (5449590511897,5454306350845)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/10278988800:ℚ) (20007238752294,20070696258041), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515)⟩,⟨powerIntervalFromScaled (68112421097640771/250000000000000000:ℚ) (1504617734221,1508683941975), powerIntervalFromScaled (381139401475765429/1000000000000000000:ℚ) (2453567064883,2458484161545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16532294049165,16570288737918), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18761196480584229/250000000000000000:ℚ) (230021404264,231261095703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22728662239572,22814033033273), powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085)⟩,⟨powerIntervalFromScaled (136148008279590771/250000000000000000:ℚ) (4126253333165,4131461265756), powerIntervalFromScaled (671375019032765429/1000000000000000000:ℚ) (5596981137822,5601611509271)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515), powerIntervalFromScaled (36392443669/25697472000:ℚ) (21426665466780,21501353391718)⟩,⟨powerIntervalFromScaled (204107273316341411/1000000000000000000:ℚ) (987928165658,991192005387), powerIntervalFromScaled (52948304814396549/125000000000000000:ℚ) (2861514495494,2866620819331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17814117245138,17861147165849)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147964481485658589/1000000000000000000:ℚ) (618349408787,620806605939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24630392820312,24731979545280)⟩,⟨powerIntervalFromScaled (491991428700541411/1000000000000000000:ℚ) (3558761451731,3564004430228), powerIntervalFromScaled (93331131733921549/125000000000000000:ℚ) (6533995884622,6537959253708)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (36392443669/25697472000:ℚ) (21426665466780,21501353391718), powerIntervalFromScaled (3714001811/2569747200:ℚ) (22402384356615,22485045007994)⟩,⟨powerIntervalFromScaled (173218328040390937/1000000000000000000:ℚ) (777892882321,780728681574), powerIntervalFromScaled (203322628965870529/500000000000000000:ℚ) (2696344616704,2701385039818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17814117245138,17861147165849), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (188036494123809063/1000000000000000000:ℚ) (876689620206,879735690308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24630392820312,24731979545280), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25944461795768,26057652062733)⟩,⟨powerIntervalFromScaled (493591063393590937/1000000000000000000:ℚ) (3575628178073,3580871879836), powerIntervalFromScaled (381952981702820529/500000000000000000:ℚ) (6755126124983,6758903077014)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/2569747200:ℚ) (22402384356615,22485045007994), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (484142554067861673/1000000000000000000:ℚ) (3476365482487,3481603280101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (192808450969862769/500000000000000000:ℚ) (2495664642064,2500605487476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25944461795768,26057652062733), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (169533089788287231/500000000000000000:ℚ) (2069200130107,2073850353935), powerIntervalFromScaled (913945181284661673/1000000000000000000:ℚ) (8771532277712,8773170669767)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T36Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T36Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T36Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T36Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T36Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T36Pack4Fast.wy smallRowParametersB9T36Pack4Fast.wz smallRowParametersB9T36Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T37Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9193514273129/8000000000000:ℚ),(3164050273129/8000000000000:ℚ),(-137679/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (28611583/66920500:ℚ) (1542275505612,1555435956187)⟩,⟨powerIntervalFromScaled (77113775280487231/500000000000000000:ℚ) (656840102744,659393513761), powerIntervalFromScaled (121046430932834049/125000000000000000:ℚ) (9542637989042,9543274573129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (85843723/377904000:ℚ) (383636148721,389364409827)⟩,⟨powerIntervalFromScaled (19181807435937231/500000000000000000:ℚ) (86558043689,87145823500), powerIntervalFromScaled (88712239271846549/125000000000000000:ℚ) (6068349337867,6072669956434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/321218400:ℚ) (2932039817581,2948436772103), powerIntervalFromScaled (502768181/1606092000:ℚ) (776808920604,785883608417)⟩,⟨powerIntervalFromScaled (38840446030087231/500000000000000000:ℚ) (241884679229,243170881865), powerIntervalFromScaled (102959347069209049/125000000000000000:ℚ) (7538554524909,7541590264994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1542275505612,1555435956187), powerIntervalFromScaled (44982853/267682000:ℚ) (197670209320,201227320324)⟩,⟨powerIntervalFromScaled (136718207523290771/250000000000000000:ℚ) (4151449388503,4156653065453), powerIntervalFromScaled (1037805804437996209/1000000000000000000:ℚ) (10554595486371,10555408442373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (383636148721,389364409827), powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037)⟩,⟨powerIntervalFromScaled (131775260214365771/250000000000000000:ℚ) (3934637937671,3939870963371), powerIntervalFromScaled (921198649801996209/1000000000000000000:ℚ) (8873118008382,8874629763908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (502768181/1606092000:ℚ) (776808920604,785883608417), powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563)⟩,⟨powerIntervalFromScaled (132175477791715771/250000000000000000:ℚ) (3952056587664,3957287872154), powerIntervalFromScaled (960850569660996209/1000000000000000000:ℚ) (9434874977449,9435657066157)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (197670209320,201227320324), powerIntervalFromScaled (12240313/133841000:ℚ) (51837896623,53092764313)⟩,⟨powerIntervalFromScaled (218811461775191113/250000000000000000:ℚ) (8235793107165,8238071179030), powerIntervalFromScaled (1094398406567315623/1000000000000000000:ℚ) (11402037780685,11404172722492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037), powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595)⟩,⟨powerIntervalFromScaled (209693683443141113/250000000000000000:ℚ) (7740699323029,7743524488448), powerIntervalFromScaled (1074271165701615623/1000000000000000000:ℚ) (11098303818959,11099954231484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563), powerIntervalFromScaled (330793567/1606092000:ℚ) (309264876693,314190271462)⟩,⟨powerIntervalFromScaled (212284024096466113/250000000000000000:ℚ) (7880374330172,7883049593949), powerIntervalFromScaled (1075919190791215623/1000000000000000000:ℚ) (11123077192888,11124766684303)⟩⟩]) (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (51837896623,53092764313), powerIntervalFromScaled (167385983/1070728000:ℚ) (168611751608,171770049489)⟩,⟨powerIntervalFromScaled (528176516694423787/500000000000000000:ℚ) (10830073263386,10831305652008), powerIntervalFromScaled (1094140574190073797/1000000000000000000:ℚ) (11398130734737,11400259369771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595), powerIntervalFromScaled (7511550001/25697472000:ℚ) (668107203209,676375335752)⟩,⟨powerIntervalFromScaled (502946252381273787/500000000000000000:ℚ) (10085823819676,10085946809951), powerIntervalFromScaled (1058145386428373797/1000000000000000000:ℚ) (10856811979761,10858085617104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330793567/1606092000:ℚ) (309264876693,314190271462), powerIntervalFromScaled (869977571/3212184000:ℚ) (564880797450,572307892524)⟩,⟨powerIntervalFromScaled (508149624542673787/500000000000000000:ℚ) (10237955633432,10238299195970), powerIntervalFromScaled (1068397876183073797/1000000000000000000:ℚ) (11010156138231,11011668143852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (168611751608,171770049489), powerIntervalFromScaled (118424731/535364000:ℚ) (361863795486,367364513008)⟩,⟨powerIntervalFromScaled (132763635239048919/125000000000000000:ℚ) (10916016365070,10917381669154), powerIntervalFromScaled (137400482132357871/125000000000000000:ℚ) (11474933372904,11477186333330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (668107203209,676375335752), powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813)⟩,⟨powerIntervalFromScaled (124810202378986419/125000000000000000:ℚ) (9977890613148,9977922082176), powerIntervalFromScaled (131156788987345371/125000000000000000:ℚ) (10724375660970,10725445920093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (869977571/3212184000:ℚ) (564880797450,572307892524), powerIntervalFromScaled (134796001/401523000:ℚ) (905996411158,915939548762)⟩,⟨powerIntervalFromScaled (125906447292123919/125000000000000000:ℚ) (10105651110519,10105802663119), powerIntervalFromScaled (132447119059332871/125000000000000000:ℚ) (10878183191304,10879489864822)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (361863795486,367364513008), powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826)⟩,⟨powerIntervalFromScaled (507436316076217907/500000000000000000:ℚ) (10217058452666,10217371524403), powerIntervalFromScaled (545751810225812769/500000000000000000:ℚ) (11358195865415,11360260147267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813), powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820)⟩,⟨powerIntervalFromScaled (464232726226517907/500000000000000000:ℚ) (8975257396457,8976640156583), powerIntervalFromScaled (514187072703512769/500000000000000000:ℚ) (10415362721936,10415967579708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134796001/401523000:ℚ) (905996411158,915939548762), powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820)⟩,⟨powerIntervalFromScaled (464232726226517907/500000000000000000:ℚ) (8975257396457,8976640156583), powerIntervalFromScaled (518545179442212769/500000000000000000:ℚ) (10544013643070,10544810690775)⟩⟩]))

private theorem firstLRChecked : firstLR.check smallRowParametersB9T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T37Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826), powerIntervalFromScaled (257351689/535364000:ℚ) (1995865582995,2010539040432)⟩,⟨powerIntervalFromScaled (579147559973/625000000000:ℚ) (8949510161160,8950925595048), powerIntervalFromScaled (519831305564482093/500000000000000000:ℚ) (10582074174249,10582928511317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3027054723468,3043541802030)⟩,⟨powerIntervalFromScaled (823335819797/1000000000000:ℚ) (7534036148905,7537076508393), powerIntervalFromScaled (476815603840682093/500000000000000000:ℚ) (9331793880641,9332713513561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820), powerIntervalFromScaled (477982439/803046000:ℚ) (3193576612389,3210189160389)⟩,⟨powerIntervalFromScaled (8066710839611/10000000000000:ℚ) (7312942298702,7316203937438), powerIntervalFromScaled (476815603840682093/500000000000000000:ℚ) (9331793880641,9332713513561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (1995865582995,2010539040432), powerIntervalFromScaled (10212974/16730125:ℚ) (3376266262067,3392971085167)⟩,⟨powerIntervalFromScaled (100002232407954629/125000000000000000:ℚ) (7225251380025,7228598163542), powerIntervalFromScaled (491131701681376213/500000000000000000:ℚ) (9742694588023,9743056473267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3027054723468,3043541802030), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919)⟩,⟨powerIntervalFromScaled (85831921261054629/125000000000000000:ℚ) (5783494637657,5788008949941), powerIntervalFromScaled (439572244657726213/500000000000000000:ℚ) (8289283575987,8291499956905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477982439/803046000:ℚ) (3193576612389,3210189160389), powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437)⟩,⟨powerIntervalFromScaled (80612715829579629/125000000000000000:ℚ) (5278424189179,5283232146537), powerIntervalFromScaled (431246150211676213/500000000000000000:ℚ) (8061571568094,8064047125954)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3376266262067,3392971085167), powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534)⟩,⟨powerIntervalFromScaled (444054203911684377/1000000000000000000:ℚ) (3065122609655,3070291539771), powerIntervalFromScaled (259299562565308887/250000000000000000:ℚ) (10545609204990,10546408650425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449)⟩,⟨powerIntervalFromScaled (333646763520184377/1000000000000000000:ℚ) (2021201953411,2025812054928), powerIntervalFromScaled (230950151027808887/250000000000000000:ℚ) (8909647954296,8911113766079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4928255830871,4944132411437), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (214818734515484377/1000000000000000000:ℚ) (1064344621268,1067747559421), powerIntervalFromScaled (220499823345208887/250000000000000000:ℚ) (8328521071894,8330691887387)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534), powerIntervalFromScaled (151167271/133841000:ℚ) (13055161063828,13071063369731)⟩,⟨powerIntervalFromScaled (66011454207603791/1000000000000000000:ℚ) (190823861204,191903377541), powerIntervalFromScaled (248062543540534229/250000000000000000:ℚ) (9887314426235,9887474085939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (220364218337859229/250000000000000000:ℚ) (8321061379006,8323240877528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (190534977582834229/250000000000000000:ℚ) (6732390102342,6736186702427)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13055161063828,13071063369731), powerIntervalFromScaled (674132563/535364000:ℚ) (16565728900188,16603953606019)⟩,⟨powerIntervalFromScaled (8269192506840951/125000000000000000:ℚ) (191422443760,192504487266), powerIntervalFromScaled (663932112254809063/1000000000000000000:ℚ) (5506829220004,5511512533817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578)⟩,⟨powerIntervalFromScaled (3043465512353451/125000000000000000:ℚ) (44635599549,44981129750), powerIntervalFromScaled (590371873211309063/1000000000000000000:ℚ) (4641056191581,4646135450707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907), powerIntervalFromScaled (4412615/3212184:ℚ) (20044323953962,20108069117835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (356474054186009063/1000000000000000000:ℚ) (2225740183770,2230510413329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16565728900188,16603953606019), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (299403554990712769/500000000000000000:ℚ) (4737961102458,4743006753363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (278644741081212769/500000000000000000:ℚ) (4267131509872,4272312871685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4412615/3212184:ℚ) (20044323953962,20108069117835), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (484142554067861673/1000000000000000000:ℚ) (3476365482487,3481603280101)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB9T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T37Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T37Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (829583349/1070728000:ℚ) (5704241537155,5718815664444)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (285940783222312769/500000000000000000:ℚ) (4430849152376,4435991324482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2953011445098,2969429480909)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/321218400:ℚ) (2932039817581,2948436772103), powerIntervalFromScaled (1475256887/2141456000:ℚ) (4405028165405,4421474296389)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (221073714819562769/500000000000000000:ℚ) (3045969847825,3051133730771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5704241537155,5718815664444), powerIntervalFromScaled (461763727/535364000:ℚ) (7222631061128,7233320768817)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (311838055103796209/1000000000000000000:ℚ) (1831666980285,1836102372780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2953011445098,2969429480909), powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716)⟩,⟨powerIntervalFromScaled (20585729522390771/250000000000000000:ℚ) (263316712410,264684857431), powerIntervalFromScaled (586961064309496209/1000000000000000000:ℚ) (4602051100787,4607143077345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1475256887/2141456000:ℚ) (4405028165405,4421474296389), powerIntervalFromScaled (2586672551/3212184000:ℚ) (6209695262564,6223158717748)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (441759392278796209/1000000000000000000:ℚ) (3042076783649,3047239619732)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7222631061128,7233320768817), powerIntervalFromScaled (3788053921/4282912000:ℚ) (7632897011788,7642274495084)⟩,⟨powerIntervalFromScaled (29081918505916113/250000000000000000:ℚ) (435566326909,437515576237), powerIntervalFromScaled (55618271247362687/250000000000000000:ℚ) (1120032598631,1123531935161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4852171832581,4868147575990)⟩,⟨powerIntervalFromScaled (98435091483266113/250000000000000000:ℚ) (2572612035108,2577593684720), powerIntervalFromScaled (125403927000362687/250000000000000000:ℚ) (3660616991975,3665862624078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/3212184000:ℚ) (6209695262564,6223158717748), powerIntervalFromScaled (21440954849/25697472000:ℚ) (6713951282985,6726120575943)⟩,⟨powerIntervalFromScaled (51985766484441113/250000000000000000:ℚ) (1015087662535,1018401873936), powerIntervalFromScaled (80941666211462687/250000000000000000:ℚ) (1934611813812,1939145394883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3788053921/4282912000:ℚ) (7632897011788,7642274495084), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8055556535457,8063477684195)⟩,⟨powerIntervalFromScaled (27373942794938619/200000000000000000:ℚ) (551984850705,554267987316), powerIntervalFromScaled (29258257561990071/125000000000000000:ℚ) (1206049500767,1209690034274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4852171832581,4868147575990), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918)⟩,⟨powerIntervalFromScaled (82455774880478619/200000000000000000:ℚ) (2750928146085,2755991900969), powerIntervalFromScaled (64017322302077571/125000000000000000:ℚ) (3773007913829,3778251791329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21440954849/25697472000:ℚ) (6713951282985,6726120575943), powerIntervalFromScaled (739617643/856582400:ℚ) (7239754745213,7250391754424)⟩,⟨powerIntervalFromScaled (43635661390358619/200000000000000000:ℚ) (1088676982795,1092122540494), powerIntervalFromScaled (40745079172027571/125000000000000000:ℚ) (1953737156758,1958288106185)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8055556535457,8063477684195), powerIntervalFromScaled (7857940157/8565824000:ℚ) (8271552957235,8278690731584)⟩,⟨powerIntervalFromScaled (168202042386178621/1000000000000000000:ℚ) (745297319668,748059917978), powerIntervalFromScaled (214506739439562577/1000000000000000000:ℚ) (1062093699742,1065492655426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5522900424689,5537824398536)⟩,⟨powerIntervalFromScaled (442288675690978621/1000000000000000000:ℚ) (3047387315138,3052551577486), powerIntervalFromScaled (490656463248162577/1000000000000000000:ℚ) (3544704580176,3549946868893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/856582400:ℚ) (7239754745213,7250391754424), powerIntervalFromScaled (45124633021/51394944000:ℚ) (7510783245100,7520561999441)⟩,⟨powerIntervalFromScaled (244014915600478621/1000000000000000000:ℚ) (1281438662221,1285195720915), powerIntervalFromScaled (296086918463962577/1000000000000000000:ℚ) (1698470989443,1702767016990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (7857940157/8565824000:ℚ) (8271552957235,8278690731584), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8490670508495,8496987489273)⟩,⟨powerIntervalFromScaled (16920819454061873/100000000000000000:ℚ) (751800122696,754577484352), powerIntervalFromScaled (21326574899313903/100000000000000000:ℚ) (1053155248461,1056538322332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5522900424689,5537824398536), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984)⟩,⟨powerIntervalFromScaled (44175684246951873/100000000000000000:ℚ) (3042051207328,3047214036510), powerIntervalFromScaled (48813100224773903/100000000000000000:ℚ) (3518159831162,3523400600423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45124633021/51394944000:ℚ) (7510783245100,7520561999441), powerIntervalFromScaled (22936103731/25697472000:ℚ) (7787253877218,7796111489979)⟩,⟨powerIntervalFromScaled (23929579447001873/100000000000000000:ℚ) (1245500115417,1249202438883), powerIntervalFromScaled (28934272020663903/100000000000000000:ℚ) (1642412426444,1646645408128)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8490670508495,8496987489273), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8712916616759,8718374928398)⟩,⟨powerIntervalFromScaled (41890638991594511/250000000000000000:ℚ) (741173508296,743926702355), powerIntervalFromScaled (52352263220865939/250000000000000000:ℚ) (1025528452445,1028861750392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984), powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085)⟩,⟨powerIntervalFromScaled (109589143899419511/250000000000000000:ℚ) (3008004284649,3013157654430), powerIntervalFromScaled (120693183861140939/250000000000000000:ℚ) (3462047526316,3467284141665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22936103731/25697472000:ℚ) (7787253877218,7796111489979), powerIntervalFromScaled (15539927301/17131648000:ℚ) (8069184555725,8077057046457)⟩,⟨powerIntervalFromScaled (57923586040119511/250000000000000000:ℚ) (1188290100909,1191902220942), powerIntervalFromScaled (69937679002790939/250000000000000000:ℚ) (1563706780837,1567846617835)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8712916616759,8718374928398), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8938298639671,8942859953695)⟩,⟨powerIntervalFromScaled (10206658122018051/62500000000000000:ℚ) (713911604617,716601795454), powerIntervalFromScaled (202984012859015623/1000000000000000000:ℚ) (980018696016,983267667233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796)⟩,⟨powerIntervalFromScaled (27008007208886801/62500000000000000:ℚ) (2945951196810,2951085908825), powerIntervalFromScaled (474627765969715623/1000000000000000000:ℚ) (3377296478923,3382524356306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15539927301/17131648000:ℚ) (8069184555725,8077057046457), powerIntervalFromScaled (5920919543/6424368000:ℚ) (8356592962707,8363415268684)⟩,⟨powerIntervalFromScaled (13828187403336801/62500000000000000:ℚ) (1111081916041,1114566030360), powerIntervalFromScaled (267357218962415623/1000000000000000000:ℚ) (1463827999110,1467841455789)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8938298639671,8942859953695), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9166823866465,9170449404905)⟩,⟨powerIntervalFromScaled (78242548923623787/500000000000000000:ℚ) (670891719061,673479441301), powerIntervalFromScaled (48510625171185907/250000000000000000:ℚ) (917773710107,920902429527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530)⟩,⟨powerIntervalFromScaled (211557650442373787/500000000000000000:ℚ) (2856879621376,2861984285057), powerIntervalFromScaled (115936682424585907/250000000000000000:ℚ) (3265109053141,3270320689094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/6424368000:ℚ) (8356592962707,8363415268684), powerIntervalFromScaled (9622986157/10278988800:ℚ) (8649496554837,8655202542223)⟩,⟨powerIntervalFromScaled (104004892057723787/500000000000000000:ℚ) (1015562102932,1018877184958), powerIntervalFromScaled (63053267095285907/250000000000000000:ℚ) (1344627842594,1348477675787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9166823866465,9170449404905), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9398499519378,9401150058118)⟩,⟨powerIntervalFromScaled (18393447262292291/125000000000000000:ℚ) (613382966188,615827503963), powerIntervalFromScaled (182641977205873797/1000000000000000000:ℚ) (840295280216,843265842554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023)⟩,⟨powerIntervalFromScaled (51420791075979791/125000000000000000:ℚ) (2742063328804,2747123400240), powerIntervalFromScaled (450185873486373797/1000000000000000000:ℚ) (3126967067152,3132151135343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/10278988800:ℚ) (8649496554837,8655202542223), powerIntervalFromScaled (8143750871/8565824000:ℚ) (8947912569733,8952435044473)⟩,⟨powerIntervalFromScaled (24002384932854791/125000000000000000:ℚ) (903866677575,906967720070), powerIntervalFromScaled (234374708368673797/1000000000000000000:ℚ) (1208366720621,1212010933832)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9398499519378,9401150058118), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871330665695,9871911764488)⟩,⟨powerIntervalFromScaled (13956794595548919/125000000000000000:ℚ) (410313406942,412184721207), powerIntervalFromScaled (22026885035232871/125000000000000000:ℚ) (797573107887,800452153892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957)⟩,⟨powerIntervalFromScaled (46298199964686419/125000000000000000:ℚ) (2353382350671,2358238754395), powerIntervalFromScaled (55172080289920371/125000000000000000:ℚ) (3038238295799,3043400092743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8143750871/8565824000:ℚ) (8947912569733,8952435044473), powerIntervalFromScaled (12589413527/12848736000:ℚ) (9561349759327,9563299438536)⟩,⟨powerIntervalFromScaled (17814448669948919/125000000000000000:ℚ) (585461255794,587833538583), powerIntervalFromScaled (27659221905795371/125000000000000000:ℚ) (1111248529542,1114732928154)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871330665695,9871911764488), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (15154947201967907/500000000000000000:ℚ) (61410690042,61857950239), powerIntervalFromScaled (70278466715362769/500000000000000000:ℚ) (573777775644,576119264760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (200141576056512769/500000000000000000:ℚ) (2635116820495,2640129195610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12589413527/12848736000:ℚ) (9561349759327,9563299438536), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (15154947201967907/500000000000000000:ℚ) (61410690042,61857950239), powerIntervalFromScaled (85777512033762769/500000000000000000:ℚ) (767036395097,769848034343)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (849874696351/5000000000000:ℚ) (756767499119,759556084080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265)⟩,⟨powerIntervalFromScaled (75800598147/2000000000000:ℚ) (85039561103,85619188725), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2436820682829/10000000000000:ℚ) (1278893369276,1282646599239)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13520785384006,13539421279960)⟩,⟨powerIntervalFromScaled (20037238171494511/250000000000000000:ℚ) (253159708958,254489344191), powerIntervalFromScaled (172837802530915623/1000000000000000000:ℚ) (775404951289,778235233127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11572200301940,11579918763736)⟩,⟨powerIntervalFromScaled (23112449091484377/1000000000000000000:ℚ) (41375539501,41700339351), powerIntervalFromScaled (31654025041380489/250000000000000000:ℚ) (492795266795,494913564430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829), powerIntervalFromScaled (30411848141/25697472000:ℚ) (14461181655653,14485560545902)⟩,⟨powerIntervalFromScaled (38356228473019511/250000000000000000:ℚ) (651866782234,654407946991), powerIntervalFromScaled (267451729125115623/1000000000000000000:ℚ) (1464581802803,1468596248905)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13520785384006,13539421279960), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13805357299059,13825700291478)⟩,⟨powerIntervalFromScaled (11560548186851873/100000000000000000:ℚ) (431633055792,433570307089), powerIntervalFromScaled (16761107386443903/100000000000000000:ℚ) (741486130748,744240038880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11572200301940,11579918763736), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11919850219757,11929412793778)⟩,⟨powerIntervalFromScaled (2201767590556097/100000000000000000:ℚ) (38551929643,38858477570), powerIntervalFromScaled (7925302633808127/100000000000000000:ℚ) (249048177979,250362060099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30411848141/25697472000:ℚ) (14461181655653,14485560545902), powerIntervalFromScaled (61571270723/51394944000:ℚ) (14853281293675,14880138826994)⟩,⟨powerIntervalFromScaled (20964510903321873/100000000000000000:ℚ) (1027212777399,1030549140163), powerIntervalFromScaled (27305492741603903/100000000000000000:ℚ) (1509488938626,1513561339728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13805357299059,13825700291478), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14093152817497,14115249650635)⟩,⟨powerIntervalFromScaled (121226845450478621/1000000000000000000:ℚ) (462541569298,464571759258), powerIntervalFromScaled (176207358048762577/1000000000000000000:ℚ) (797522196778,800401131809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11919850219757,11929412793778), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899)⟩,⟨powerIntervalFromScaled (6859332524837423/1000000000000000000:ℚ) (7051519396,7124815297), powerIntervalFromScaled (67323862479721379/1000000000000000000:ℚ) (196375085369,197477936567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61571270723/51394944000:ℚ) (14853281293675,14880138826994), powerIntervalFromScaled (5193237097/4282912000:ℚ) (15251087372508,15280508230060)⟩,⟨powerIntervalFromScaled (226019244912078621/1000000000000000000:ℚ) (1146132037554,1149675180825), powerIntervalFromScaled (292733215991262577/1000000000000000000:ℚ) (1670520903656,1674785832804)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14093152817497,14115249650635), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14238261234560,14261252639880)⟩,⟨powerIntervalFromScaled (34424410357654523/250000000000000000:ℚ) (556855169258,559151451563), powerIntervalFromScaled (21012628207840071/125000000000000000:ℚ) (744645423270,747406537120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12451826815247,12464300934269)⟩,⟨powerIntervalFromScaled (1449268112297429/125000000000000000:ℚ) (15147099039,15287878922), powerIntervalFromScaled (11076942984670477/250000000000000000:ℚ) (106766304114,107459176442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5193237097/4282912000:ℚ) (15251087372508,15280508230060), powerIntervalFromScaled (125385264769/102789888000:ℚ) (15452134426028,15482868981082)⟩,⟨powerIntervalFromScaled (63372774232929523/250000000000000000:ℚ) (1354564111282,1358428142163), powerIntervalFromScaled (36282832472865071/125000000000000000:ℚ) (1650024281133,1654265981549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14238261234560,14261252639880), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14384177714869,14408075525406)⟩,⟨powerIntervalFromScaled (139299595874240109/1000000000000000000:ℚ) (566316714801,568638361701), powerIntervalFromScaled (170536503544277007/1000000000000000000:ℚ) (760412107613,763208897579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12451826815247,12464300934269), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12631959897662,12645443775875)⟩,⟨powerIntervalFromScaled (5726671408822993/1000000000000000000:ℚ) (5421423624,5479828038), powerIntervalFromScaled (39343846057059891/1000000000000000000:ℚ) (89798286669,90403335414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125385264769/102789888000:ℚ) (15452134426028,15482868981082), powerIntervalFromScaled (12613283921/10278988800:ℚ) (15654612992371,15686682750278)⟩,⟨powerIntervalFromScaled (260686915021040109/1000000000000000000:ℚ) (1410935010667,1414877641840), powerIntervalFromScaled (298397226031477007/1000000000000000000:ℚ) (1717809685359,1722126845234)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14384177714869,14408075525406), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14530902973546,14555719071012)⟩,⟨powerIntervalFromScaled (35094433865409051/250000000000000000:ℚ) (572712542574,575051207296), powerIntervalFromScaled (172451797934496449/1000000000000000000:ℚ) (772883751350,775708430362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12631959897662,12645443775875), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12813499682836,12828013139624)⟩,⟨powerIntervalFromScaled (318795204303551/1000000000000000000:ℚ) (80712687,82072745), powerIntervalFromScaled (8711011564765949/250000000000000000:ℚ) (75237415756,75763452170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/10278988800:ℚ) (15654612992371,15686682750278), powerIntervalFromScaled (42293471217/34263296000:ℚ) (15858524689292,15891951266183)⟩,⟨powerIntervalFromScaled (66855315802959051/250000000000000000:ℚ) (1464338796411,1468352923609), powerIntervalFromScaled (306075017451596449/1000000000000000000:ℚ) (1782567952164,1786953634924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14530902973546,14555719071012), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14678437723026,14704184037667)⟩,⟨powerIntervalFromScaled (28185555949758619/200000000000000000:ℚ) (575984222104,578331552487), powerIntervalFromScaled (173842241245120011/1000000000000000000:ℚ) (781977519286,784822352301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12813499682836,12828013139624), powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6162509864441381/200000000000000000:ℚ) (62899750803,63355693084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42293471217/34263296000:ℚ) (15858524689292,15891951266183), powerIntervalFromScaled (31906997023/25697472000:ℚ) (16063871126797,16098676249152)⟩,⟨powerIntervalFromScaled (54737990264678619/200000000000000000:ℚ) (1514605132555,1518684014344), powerIntervalFromScaled (313291462393620011/1000000000000000000:ℚ) (1844115359376,1848563054757)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14678437723026,14704184037667), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14826782673081,14853471183527)⟩,⟨powerIntervalFromScaled (17618197092022609/125000000000000000:ℚ) (576090176641,578437787220), powerIntervalFromScaled (43675827363737687/250000000000000000:ℚ) (787625763785,790483038539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13180806322469,13197438864524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3406675529464891/125000000000000000:ℚ) (52601849295,52996644770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31906997023/25697472000:ℚ) (16063871126797,16098676249152), powerIntervalFromScaled (128375562533/102789888000:ℚ) (16270653907228,16306859411452)⟩,⟨powerIntervalFromScaled (34936114639160109/125000000000000000:ℚ) (1561575671765,1565712909356), powerIntervalFromScaled (80010533061862687/250000000000000000:ℚ) (1902279594616,1906783199051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14826782673081,14853471183527), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14975938530844,15003581263965)⟩,⟨powerIntervalFromScaled (140427094661118721/1000000000000000000:ℚ) (573005893862,575345336667), powerIntervalFromScaled (87515306326951351/500000000000000000:ℚ) (789776074704,792638070857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13180806322469,13197438864524), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24170540400081279/1000000000000000000:ℚ) (44163242705,44505791007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128375562533/102789888000:ℚ) (16270653907228,16306859411452), powerIntervalFromScaled (21520522829/17131648000:ℚ) (16478874625341,16516502457345)⟩,⟨powerIntervalFromScaled (284814218075818721/1000000000000000000:ℚ) (1605103588114,1609293103424), powerIntervalFromScaled (163161365995951351/500000000000000000:ℚ) (1956899321752,1961453117051)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14975938530844,15003581263965), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15125906000827,15154515031588)⟩,⟨powerIntervalFromScaled (34842103644091529/250000000000000000:ℚ) (566724293565,569047028004), powerIntervalFromScaled (3496397730369247/20000000000000000:ℚ) (788391439041,791250395934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13553760565367,13572592875190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5391943760008471/250000000000000000:ℚ) (37409841473,37708923824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21520522829/17131648000:ℚ) (16478874625341,16516502457345), powerIntervalFromScaled (25974142283/20557977600:ℚ) (16688534868388,16727607083171)⟩,⟨powerIntervalFromScaled (72415506006516529/250000000000000000:ℚ) (1645053191287,1649289203432), powerIntervalFromScaled (6642581833535247/20000000000000000:ℚ) (2007823817445,2012422447960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15125906000827,15154515031588), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (34441430903691113/250000000000000000:ℚ) (557256262016,559553624208), powerIntervalFromScaled (87033492300832809/500000000000000000:ℚ) (783450511747,786298595012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13553760565367,13572592875190), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9835958528832809/500000000000000000:ℚ) (32717585333,32985452819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25974142283/20557977600:ℚ) (16688534868388,16727607083171), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (73507152592716113/250000000000000000:ℚ) (1681299611194,1685576611588), powerIntervalFromScaled (168728579359232809/500000000000000000:ℚ) (2054912668526,2059551116936)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15428278582537,15458856625142)⟩,⟨powerIntervalFromScaled (67807654429009183/500000000000000000:ℚ) (544631369738,546894541729), powerIntervalFromScaled (172767871333496209/1000000000000000000:ℚ) (774948002802,777777270040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13932376099832,13953489787130)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22231187532296209/1000000000000000000:ℚ) (39097689422,39407787635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (43788620099/34263296000:ℚ) (17112180241238,17154207820871)⟩,⟨powerIntervalFromScaled (148955175991509183/500000000000000000:ℚ) (1713728544362,1718041270548), powerIntervalFromScaled (342302990906396209/1000000000000000000:ℚ) (2098035522778,2102709084619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15428278582537,15458856625142), powerIntervalFromScaled (616963241/503872000:ℚ) (15580685090386,15612265942675)⟩,⟨powerIntervalFromScaled (66456775868497831/500000000000000000:ℚ) (528898798077,531118777398), powerIntervalFromScaled (34183723129400161/200000000000000000:ℚ) (762895189561,765697555325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13932376099832,13953489787130), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4860331437080161/200000000000000000:ℚ) (44512637533,44857392191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43788620099/34263296000:ℚ) (17112180241238,17154207820871), powerIntervalFromScaled (3885689257/3023232000:ℚ) (17326168508720,17369707286553)⟩,⟨powerIntervalFromScaled (150651858803547831/500000000000000000:ℚ) (1742236055296,1746579463618), powerIntervalFromScaled (69332550006960161/200000000000000000:ℚ) (2137071887192,2141776144225)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15580685090386,15612265942675), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15733906002742,15766501930641)⟩,⟨powerIntervalFromScaled (25931384580908423/200000000000000000:ℚ) (510128510584,512296080760), powerIntervalFromScaled (168515385154742527/1000000000000000000:ℚ) (747320567814,750087768165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14316666474502,14340144068564)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25879598947042527/1000000000000000000:ℚ) (48784360946,49155781639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3885689257/3023232000:ℚ) (17326168508720,17369707286553), powerIntervalFromScaled (132861009179/102789888000:ℚ) (17541602576647,17586675039945)⟩,⟨powerIntervalFromScaled (60841052947588423/200000000000000000:ℚ) (1766728427523,1771097664733), powerIntervalFromScaled (350532696085142527/1000000000000000000:ℚ) (2171910968960,2176641761460)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15733906002742,15766501930641), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15887942011340,15921565328167)⟩,⟨powerIntervalFromScaled (125841977527194803/1000000000000000000:ℚ) (488412719487,490518422227), powerIntervalFromScaled (1655544408155357/10000000000000000:ℚ) (728270660415,730994217336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14316666474502,14340144068564), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (269613784687357/10000000000000000:ℚ) (51782852573,52172667753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132861009179/102789888000:ℚ) (17541602576647,17586675039945), powerIntervalFromScaled (2226809727/1713164800:ℚ) (17758483995899,17805112738990)⟩,⟨powerIntervalFromScaled (306611634917694803/1000000000000000000:ℚ) (1787122060240,1791512434112), powerIntervalFromScaled (3539091818978357/10000000000000000:ℚ) (2202451555446,2207204953491)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15887942011340,15921565328167), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16198462071755,16234177295263)⟩,⟨powerIntervalFromScaled (101038575294313803/1000000000000000000:ℚ) (354744087041,356435869155), powerIntervalFromScaled (44426043596585317/250000000000000000:ℚ) (807409412144,810309812150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11845407569410317/250000000000000000:ℚ) (117724188963,118471679397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/1713164800:ℚ) (17758483995899,17805112738990), powerIntervalFromScaled (67551866251/51394944000:ℚ) (18196595056708,18246404568653)⟩,⟨powerIntervalFromScaled (288092773750213803/1000000000000000000:ℚ) (1632087695283,1636308770397), powerIntervalFromScaled (94731725431335317/250000000000000000:ℚ) (2432848135508,2437753166829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16198462071755,16234177295263), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16512250755999,16550107704709)⟩,⟨powerIntervalFromScaled (44642157992579513/500000000000000000:ℚ) (296262772370,297752078058), powerIntervalFromScaled (6765090870075339/40000000000000000:ℚ) (751276460788,754052636556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176), powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1892907733895339/40000000000000000:ℚ) (117510950076,118257392046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67551866251/51394944000:ℚ) (18196595056708,18246404568653), powerIntervalFromScaled (17074860173/12848736000:ℚ) (18640513958414,18693595891501)⟩,⟨powerIntervalFromScaled (144548807240229513/500000000000000000:ℚ) (1640386210763,1644616863118), powerIntervalFromScaled (15339043617243339/40000000000000000:ℚ) (2475508668006,2480438270096)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16512250755999,16550107704709), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16829313509488,16869362376141)⟩,⟨powerIntervalFromScaled (37616096081761281/500000000000000000:ℚ) (230858597627,232101599557), powerIntervalFromScaled (79131708054147427/500000000000000000:ℚ) (682025906779,684640517498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15706564593399,15738978882107)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22881065400888719/500000000000000000:ℚ) (111909060806,112627757548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17074860173/12848736000:ℚ) (18640513958414,18693595891501), powerIntervalFromScaled (23015671711/17131648000:ℚ) (19090252858805,19146699707876)⟩,⟨powerIntervalFromScaled (144029256202511281/500000000000000000:ℚ) (1631804979332,1636025727107), powerIntervalFromScaled (192998574640897427/500000000000000000:ℚ) (2499250067251,2504192888301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16829313509488,16869362376141), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17149655739298,17191947088724)⟩,⟨powerIntervalFromScaled (58858295777182697/1000000000000000000:ℚ) (161464120581,162416204489), powerIntervalFromScaled (14508616621118327/100000000000000000:ℚ) (600906399476,603318880220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15706564593399,15738978882107), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (53416595831717303/1000000000000000000:ℚ) (140186579522,141041595119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23015671711/17131648000:ℚ) (19090252858805,19146699707876), powerIntervalFromScaled (34897294787/25697472000:ℚ) (19545823808351,19605728904773)⟩,⟨powerIntervalFromScaled (284952230708882697/1000000000000000000:ℚ) (1606236653180,1610427506630), powerIntervalFromScaled (38646434781608327/100000000000000000:ℚ) (2503657580485,2508602820113)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17149655739298,17191947088724), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (162496335019069573/1000000000000000000:ℚ) (708758317527,711436433536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29154652133809229/250000000000000000:ℚ) (437153999193,439108077142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34897294787/25697472000:ℚ) (19545823808351,19605728904773), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515)⟩,⟨powerIntervalFromScaled (56577047499065771/250000000000000000:ℚ) (1148266938957,1151813627768), powerIntervalFromScaled (431944822930669573/1000000000000000000:ℚ) (2944131236089,2949265372956)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19140876234115,19197704917463)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24152698886209049/125000000000000000:ℚ) (912123551388,915241062756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (274069020171409063/1000000000000000000:ℚ) (1517661760017,1521744501867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515), powerIntervalFromScaled (3714001811/2569747200:ℚ) (22402384356615,22485045007994)⟩,⟨powerIntervalFromScaled (78002734630590937/1000000000000000000:ℚ) (243345828280,244637701088), powerIntervalFromScaled (65244450017846549/125000000000000000:ℚ) (3878815431874,3884053295054)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19140876234115,19197704917463), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (170646188294362769/500000000000000000:ℚ) (2089018956886,2093685282242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (192808450969862769/500000000000000000:ℚ) (2495664642064,2500605487476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/2569747200:ℚ) (22402384356615,22485045007994), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (484142554067861673/1000000000000000000:ℚ) (3476365482487,3481603280101)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T37Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T37Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T37Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T37Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T37Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T37Pack4Fast.wy smallRowParametersB9T37Pack4Fast.wz smallRowParametersB9T37Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T38Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9165913273129/8000000000000:ℚ),(4787417273129/8000000000000:ℚ),(-334649/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (28611583/66920500:ℚ) (1542275505612,1555435956187)⟩,⟨powerIntervalFromScaled (77113775280487231/500000000000000000:ℚ) (656840102744,659393513761), powerIntervalFromScaled (121046430932834049/125000000000000000:ℚ) (9542637989042,9543274573129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (273875517/1070728000:ℚ) (498107305402,504945110030)⟩,⟨powerIntervalFromScaled (24905365269987231/500000000000000000:ℚ) (126617341415,127408077298), powerIntervalFromScaled (88712239271846549/125000000000000000:ℚ) (6068349337867,6072669956434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (85843723/377904000:ℚ) (383636148721,389364409827)⟩,⟨powerIntervalFromScaled (19181807435937231/500000000000000000:ℚ) (86558043689,87145823500), powerIntervalFromScaled (88712239271846549/125000000000000000:ℚ) (6068349337867,6072669956434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1542275505612,1555435956187), powerIntervalFromScaled (44982853/267682000:ℚ) (197670209320,201227320324)⟩,⟨powerIntervalFromScaled (136718207523290771/250000000000000000:ℚ) (4151449388503,4156653065453), powerIntervalFromScaled (1037805804437996209/1000000000000000000:ℚ) (10554595486371,10555408442373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (498107305402,504945110030), powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563)⟩,⟨powerIntervalFromScaled (132175477791715771/250000000000000000:ℚ) (3952056587664,3957287872154), powerIntervalFromScaled (932756719822296209/1000000000000000000:ℚ) (9035745638255,9037051224577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (383636148721,389364409827), powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037)⟩,⟨powerIntervalFromScaled (131775260214365771/250000000000000000:ℚ) (3934637937671,3939870963371), powerIntervalFromScaled (921198649801996209/1000000000000000000:ℚ) (8873118008382,8874629763908)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (197670209320,201227320324), powerIntervalFromScaled (12240313/133841000:ℚ) (51837896623,53092764313)⟩,⟨powerIntervalFromScaled (218811461775191113/250000000000000000:ℚ) (8235793107165,8238071179030), powerIntervalFromScaled (1094398406567315623/1000000000000000000:ℚ) (11402037780685,11404172722492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563), powerIntervalFromScaled (477677323/3212184000:ℚ) (151055054356,153961424053)⟩,⟨powerIntervalFromScaled (216289745281691113/250000000000000000:ℚ) (8097903489123,8100338301963), powerIntervalFromScaled (1075919190791215623/1000000000000000000:ℚ) (11123077192888,11124766684303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037), powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595)⟩,⟨powerIntervalFromScaled (209693683443141113/250000000000000000:ℚ) (7740699323029,7743524488448), powerIntervalFromScaled (1074271165701615623/1000000000000000000:ℚ) (11098303818959,11099954231484)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (51837896623,53092764313), powerIntervalFromScaled (167385983/1070728000:ℚ) (168611751608,171770049489)⟩,⟨powerIntervalFromScaled (528176516694423787/500000000000000000:ℚ) (10830073263386,10831305652008), powerIntervalFromScaled (1094140574190073797/1000000000000000000:ℚ) (11398130734737,11400259369771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (151055054356,153961424053), powerIntervalFromScaled (853453743/4282912000:ℚ) (287587390293,292264072415)⟩,⟨powerIntervalFromScaled (522151815548123787/500000000000000000:ℚ) (10650853693850,10651812054747), powerIntervalFromScaled (1084218858416773797/1000000000000000000:ℚ) (11248101070825,11249988981416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595), powerIntervalFromScaled (7511550001/25697472000:ℚ) (668107203209,676375335752)⟩,⟨powerIntervalFromScaled (502946252381273787/500000000000000000:ℚ) (10085823819676,10085946809951), powerIntervalFromScaled (1058145386428373797/1000000000000000000:ℚ) (10856811979761,10858085617104)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (168611751608,171770049489), powerIntervalFromScaled (80847089/428291200:ℚ) (255291008728,259583011794)⟩,⟨powerIntervalFromScaled (134110904004223919/125000000000000000:ℚ) (11077513648051,11079131325997), powerIntervalFromScaled (1091835815294239909/1000000000000000000:ℚ) (11363224318394,11365296692335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (287587390293,292264072415), powerIntervalFromScaled (1154074879/5139494400:ℚ) (374015757124,379644194736)⟩,⟨powerIntervalFromScaled (132610139217448919/125000000000000000:ℚ) (10897663861891,10899000701415), powerIntervalFromScaled (1079938251425739909/1000000000000000000:ℚ) (11183564667063,11185349905734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (668107203209,676375335752), powerIntervalFromScaled (16506313687/51394944000:ℚ) (821874173535,831262208059)⟩,⟨powerIntervalFromScaled (126964914050911419/125000000000000000:ℚ) (10229459072439,10229790230396), powerIntervalFromScaled (1041886270134139909/1000000000000000000:ℚ) (10615011234827,10615915307251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (255291008728,259583011794), powerIntervalFromScaled (118424731/535364000:ℚ) (361863795486,367364513008)⟩,⟨powerIntervalFromScaled (535802339805618773/500000000000000000:ℚ) (11058257358579,11059844766818), powerIntervalFromScaled (136316991418357871/125000000000000000:ℚ) (11343551862994,11345592596968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (374015757124,379644194736), powerIntervalFromScaled (1605006583/6424368000:ℚ) (472957478721,479562961121)⟩,⟨powerIntervalFromScaled (530192417399968773/500000000000000000:ℚ) (10890249502158,10891574854604), powerIntervalFromScaled (134832932063407871/125000000000000000:ℚ) (11164367709846,11166122510366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (821874173535,831262208059), powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813)⟩,⟨powerIntervalFromScaled (503988608365368773/500000000000000000:ℚ) (10116242306073,10116409138669), powerIntervalFromScaled (129234701858270371/125000000000000000:ℚ) (10496536264052,10497262123288)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (361863795486,367364513008), powerIntervalFromScaled (306312941/1070728000:ℚ) (637190962847,645215431538)⟩,⟨powerIntervalFromScaled (525649611890617907/500000000000000000:ℚ) (10754790491842,10755907252337), powerIntervalFromScaled (217794717977824219/200000000000000000:ℚ) (11319921474024,11321924266803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (472957478721,479562961121), powerIntervalFromScaled (3859665103/12848736000:ℚ) (709440991329,718024703173)⟩,⟨powerIntervalFromScaled (522009148308867907/500000000000000000:ℚ) (10646621045286,10647572986251), powerIntervalFromScaled (215572844313124219/200000000000000000:ℚ) (11152337401021,11154073150665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813), powerIntervalFromScaled (10477977371/25697472000:ℚ) (1389477505314,1401998825136)⟩,⟨powerIntervalFromScaled (487810442210717907/500000000000000000:ℚ) (9646874045230,9647368239059), powerIntervalFromScaled (205168822968904219/200000000000000000:ℚ) (10378112119071,10378661751388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (637190962847,645215431538), powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826)⟩,⟨powerIntervalFromScaled (25603517645354363/25000000000000000:ℚ) (10353055685642,10353568278275), powerIntervalFromScaled (531985451857762769/500000000000000000:ℚ) (10943860478686,10945269052905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (709440991329,718024703173), powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826)⟩,⟨powerIntervalFromScaled (25603517645354363/25000000000000000:ℚ) (10353055685642,10353568278275), powerIntervalFromScaled (528372950433662769/500000000000000000:ℚ) (10835932383380,10837173802563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10477977371/25697472000:ℚ) (1389477505314,1401998825136), powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820)⟩,⟨powerIntervalFromScaled (23443338152869363/25000000000000000:ℚ) (9106056290911,9107271447577), powerIntervalFromScaled (494371124734412769/500000000000000000:ℚ) (9836439583066,9836670727796)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826), powerIntervalFromScaled (257351689/535364000:ℚ) (1995865582995,2010539040432)⟩,⟨powerIntervalFromScaled (579147559973/625000000000:ℚ) (8949510161160,8950925595048), powerIntervalFromScaled (519831305564482093/500000000000000000:ℚ) (10582074174249,10582928511317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1743683999342,1757582242296)⟩,⟨powerIntervalFromScaled (1189914719713/1250000000000:ℚ) (9307580343966,9308532051387), powerIntervalFromScaled (519831305564482093/500000000000000000:ℚ) (10582074174249,10582928511317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3027054723468,3043541802030)⟩,⟨powerIntervalFromScaled (823335819797/1000000000000:ℚ) (7534036148905,7537076508393), powerIntervalFromScaled (476815603840682093/500000000000000000:ℚ) (9331793880641,9332713513561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (1995865582995,2010539040432), powerIntervalFromScaled (10212974/16730125:ℚ) (3376266262067,3392971085167)⟩,⟨powerIntervalFromScaled (100002232407954629/125000000000000000:ℚ) (7225251380025,7228598163542), powerIntervalFromScaled (491131701681376213/500000000000000000:ℚ) (9742694588023,9743056473267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1743683999342,1757582242296), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2718575002752,2734717659259)⟩,⟨powerIntervalFromScaled (108230400231804629/125000000000000000:ℚ) (8107233837709,8109658149397), powerIntervalFromScaled (503740780864026213/500000000000000000:ℚ) (10109007502307,10109163895482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3027054723468,3043541802030), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919)⟩,⟨powerIntervalFromScaled (85831921261054629/125000000000000000:ℚ) (5783494637657,5788008949941), powerIntervalFromScaled (439572244657726213/500000000000000000:ℚ) (8289283575987,8291499956905)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3376266262067,3392971085167), powerIntervalFromScaled (396278647/535364000:ℚ) (5159092519038,5174635947353)⟩,⟨powerIntervalFromScaled (663640730729784377/1000000000000000000:ℚ) (5503309217339,5507994555887), powerIntervalFromScaled (921682258248721379/1000000000000000000:ℚ) (8879904033395,8881407270292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2718575002752,2734717659259), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3933176161566,3949894298106)⟩,⟨powerIntervalFromScaled (786114895654484377/1000000000000000000:ℚ) (7043082077940,7046600877045), powerIntervalFromScaled (987451384180221379/1000000000000000000:ℚ) (9817739099973,9817996427037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6320541071497,6333735458714)⟩,⟨powerIntervalFromScaled (547730779593684377/1000000000000000000:ℚ) (4160939628122,4166141645605), powerIntervalFromScaled (808284612098721379/1000000000000000000:ℚ) (7334258851912,7337499566181)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5159092519038,5174635947353), powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534)⟩,⟨powerIntervalFromScaled (65121764596484929/125000000000000000:ℚ) (3868195823168,3873434477533), powerIntervalFromScaled (214728906141033887/250000000000000000:ℚ) (8012922004154,8015451755696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3933176161566,3949894298106), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5395704526147,5410857819675)⟩,⟨powerIntervalFromScaled (89617307044722429/125000000000000000:ℚ) (6158739936978,6162995069192), powerIntervalFromScaled (245376815077833887/250000000000000000:ℚ) (9731772006045,9732149041108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6320541071497,6333735458714), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449)⟩,⟨powerIntervalFromScaled (51320834547547429/125000000000000000:ℚ) (2734302580403,2739359393612), powerIntervalFromScaled (185692692329558887/250000000000000000:ℚ) (6484617968970,6488621521893)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7360240166767,7370501215534), powerIntervalFromScaled (107041121/107072800:ℚ) (9993492144754,9993521716333)⟩,⟨powerIntervalFromScaled (373765619547403791/1000000000000000000:ℚ) (2384730119398,2389606155686), powerIntervalFromScaled (397268937256820487/500000000000000000:ℚ) (7153273569474,7156689109548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5395704526147,5410857819675), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7113409722031,7124431212989)⟩,⟨powerIntervalFromScaled (660674669881803791/1000000000000000000:ℚ) (5467518222969,5472223966396), powerIntervalFromScaled (495495719287820487/500000000000000000:ℚ) (9869049731850,9869235098516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10957674720782,10962251631644)⟩,⟨powerIntervalFromScaled (276892628016303791/1000000000000000000:ℚ) (1540490631166,1544601925889), powerIntervalFromScaled (341872286851470487/500000000000000000:ℚ) (5747817577439,5752354761125)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993492144754,9993521716333), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11468845741031,11476025138523)⟩,⟨powerIntervalFromScaled (190535153826752573/500000000000000000:ℚ) (2452919203794,2457835926973), powerIntervalFromScaled (624723840696217303/1000000000000000000:ℚ) (5039587215637,5044510439812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7113409722031,7124431212989), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8070011452052,8077880987045)⟩,⟨powerIntervalFromScaled (360442361400652573/500000000000000000:ℚ) (6208181006098,6212399518189), powerIntervalFromScaled (912732082968517303/1000000000000000000:ℚ) (8754578510104,8756237874176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10957674720782,10962251631644), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12330014818630,12341812875937)⟩,⟨powerIntervalFromScaled (147245766956052573/500000000000000000:ℚ) (1685156768875,1689438064980), powerIntervalFromScaled (528305583093417303/1000000000000000000:ℚ) (3947741999639,3952973725636)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11468845741031,11476025138523), powerIntervalFromScaled (151167271/133841000:ℚ) (13055161063828,13071063369731)⟩,⟨powerIntervalFromScaled (315110283547730427/1000000000000000000:ℚ) (1859730674272,1864193633088), powerIntervalFromScaled (145347404183934229/250000000000000000:ℚ) (4538559988005,4543671656605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8070011452052,8077880987045), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9092798339282,9096729856262)⟩,⟨powerIntervalFromScaled (712543634894630427/1000000000000000000:ℚ) (6103825203677,6108120347611), powerIntervalFromScaled (230318261408409229/250000000000000000:ℚ) (8874161829655,8875672275332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12330014818630,12341812875937), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498)⟩,⟨powerIntervalFromScaled (241114796471030427/1000000000000000000:ℚ) (1259314784359,1263038320682), powerIntervalFromScaled (123818177243959229/250000000000000000:ℚ) (3593386567539,3598630908290)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13055161063828,13071063369731), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14753722797960,14779946420438)⟩,⟨powerIntervalFromScaled (31069282326603451/125000000000000000:ℚ) (1316308947663,1320117739194), powerIntervalFromScaled (537827573569058589/1000000000000000000:ℚ) (4051809602653,4057028823183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9092798339282,9096729856262), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10181655552215,10182492552776)⟩,⟨powerIntervalFromScaled (88537455672378451/125000000000000000:ℚ) (6050941741454,6055274752233), powerIntervalFromScaled (934063846023658589/1000000000000000000:ℚ) (9054195732608,9055477664545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15340783887672,15370789351808)⟩,⟨powerIntervalFromScaled (23683745684478451/125000000000000000:ℚ) (886441615813,889507548228), powerIntervalFromScaled (464267334525558589/1000000000000000000:ℚ) (3270449564756,3275662096918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14753722797960,14779946420438), powerIntervalFromScaled (674132563/535364000:ℚ) (16565728900188,16603953606019)⟩,⟨powerIntervalFromScaled (90731941132879471/500000000000000000:ℚ) (832411810768,835365723884), powerIntervalFromScaled (494075938841609063/1000000000000000000:ℚ) (3580745693966,3585989592731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10181655552215,10182492552776), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11333307393265,11339786351491)⟩,⟨powerIntervalFromScaled (353940303859279471/500000000000000000:ℚ) (6045728031093,6050064739568), powerIntervalFromScaled (951282663416109063/1000000000000000000:ℚ) (9298336985678,9299300913702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15340783887672,15370789351808), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578)⟩,⟨powerIntervalFromScaled (69829033154929471/500000000000000000:ℚ) (568440763170,570768073061), powerIntervalFromScaled (435369829870409063/1000000000000000000:ℚ) (2978197248483,2983341886123)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16565728900188,16603953606019), powerIntervalFromScaled (283545721/214145600:ℚ) (18492325681595,18544309755267)⟩,⟨powerIntervalFromScaled (113893981758838327/1000000000000000000:ℚ) (422356529754,424265280245), powerIntervalFromScaled (450171512340141889/1000000000000000000:ℚ) (3126821767708,3132005802389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11333307393265,11339786351491), powerIntervalFromScaled (950273073/856582400:ℚ) (12552308816989,12565344736092)⟩,⟨powerIntervalFromScaled (711790483676338327/1000000000000000000:ℚ) (6094429819633,6098731738888), powerIntervalFromScaled (973413663032441889/1000000000000000000:ℚ) (9615099926766,9615637695812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18711925073639,18765537996786)⟩,⟨powerIntervalFromScaled (91771157606938327/1000000000000000000:ℚ) (308358608719,309891049397), powerIntervalFromScaled (408653884521141889/1000000000000000000:ℚ) (2715766642224,2720815546185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18492325681595,18544309755267), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (203073715920362769/500000000000000000:ℚ) (2691537745591,2696576039000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12552308816989,12565344736092), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (180032990945905897/250000000000000000:ℚ) (6198740451380,6202965999364), powerIntervalFromScaled (500074559150662769/500000000000000000:ℚ) (10002169066979,10002172162448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18711925073639,18765537996786), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (192093746318162769/500000000000000000:ℚ) (2482200912199,2487134273182)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T38Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T38Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4378936073233,4395403481193), powerIntervalFromScaled (829583349/1070728000:ℚ) (5704241537155,5718815664444)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (285940783222312769/500000000000000000:ℚ) (4430849152376,4435991324482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2638880312946,2654908779208)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2953011445098,2969429480909)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5704241537155,5718815664444), powerIntervalFromScaled (461763727/535364000:ℚ) (7222631061128,7233320768817)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (311838055103796209/1000000000000000000:ℚ) (1831666980285,1836102372780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2638880312946,2654908779208), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (39778834652415771/250000000000000000:ℚ) (687380172087,690007620366), powerIntervalFromScaled (618374177524696209/1000000000000000000:ℚ) (4965149453626,4970105342451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2953011445098,2969429480909), powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716)⟩,⟨powerIntervalFromScaled (20585729522390771/250000000000000000:ℚ) (263316712410,264684857431), powerIntervalFromScaled (586961064309496209/1000000000000000000:ℚ) (4602051100787,4607143077345)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7222631061128,7233320768817), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8055556535457,8063477684195)⟩,⟨powerIntervalFromScaled (18551838778141113/250000000000000000:ℚ) (226292054646,227516946032), powerIntervalFromScaled (34386581945240071/125000000000000000:ℚ) (1525925503601,1530018637397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823)⟩,⟨powerIntervalFromScaled (113612059412441113/250000000000000000:ℚ) (3170185074738,3175378684798), powerIntervalFromScaled (78880159704752571/125000000000000000:ℚ) (5113990836373,5118879845925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918)⟩,⟨powerIntervalFromScaled (87404128885066113/250000000000000000:ℚ) (2163647131589,2168371702446), powerIntervalFromScaled (69279409821740071/125000000000000000:ℚ) (4233109854480,4238298248360)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8055556535457,8063477684195), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8490670508495,8496987489273)⟩,⟨powerIntervalFromScaled (146372366617278621/1000000000000000000:ℚ) (608681620629,611114121834), powerIntervalFromScaled (23486539117093903/100000000000000000:ℚ) (1212053463713,1215703518339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4552768157889,4569080694266)⟩,⟨powerIntervalFromScaled (539163046117978621/1000000000000000000:ℚ) (4066472963649,4071690113758), powerIntervalFromScaled (61597073350933903/100000000000000000:ℚ) (4937064369311,4942032170675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984)⟩,⟨powerIntervalFromScaled (418921014546178621/1000000000000000000:ℚ) (2815721829713,2820811278966), powerIntervalFromScaled (51101511497953903/100000000000000000:ℚ) (3760957885070,3766202181549)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8490670508495,8496987489273), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8712916616759,8718374928398)⟩,⟨powerIntervalFromScaled (41890638991594511/250000000000000000:ℚ) (741173508296,743926702355), powerIntervalFromScaled (52352263220865939/250000000000000000:ℚ) (1025528452445,1028861750392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4552768157889,4569080694266), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4711330351810,4727475300992)⟩,⟨powerIntervalFromScaled (141663129676744511/250000000000000000:ℚ) (4371959232827,4377116510987), powerIntervalFromScaled (150799821986015939/250000000000000000:ℚ) (4788666798864,4793693735398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984), powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085)⟩,⟨powerIntervalFromScaled (109589143899419511/250000000000000000:ℚ) (3008004284649,3013157654430), powerIntervalFromScaled (120693183861140939/250000000000000000:ℚ) (3462047526316,3467284141665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8712916616759,8718374928398), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8938298639671,8942859953695)⟩,⟨powerIntervalFromScaled (10206658122018051/62500000000000000:ℚ) (713911604617,716601795454), powerIntervalFromScaled (202984012859015623/1000000000000000000:ℚ) (980018696016,983267667233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4711330351810,4727475300992), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (35544487205049301/62500000000000000:ℚ) (4395121468578,4400272939296), powerIntervalFromScaled (603142639353915623/1000000000000000000:ℚ) (4788011740251,4793038923447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796)⟩,⟨powerIntervalFromScaled (27008007208886801/62500000000000000:ℚ) (2945951196810,2951085908825), powerIntervalFromScaled (474627765969715623/1000000000000000000:ℚ) (3377296478923,3382524356306)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8938298639671,8942859953695), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9166823866465,9170449404905)⟩,⟨powerIntervalFromScaled (78242548923623787/500000000000000000:ℚ) (670891719061,673479441301), powerIntervalFromScaled (48510625171185907/250000000000000000:ℚ) (917773710107,920902429527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5037360160777,5053085257016)⟩,⟨powerIntervalFromScaled (284110756318073787/500000000000000000:ℚ) (4389603410934,4394756281001), powerIntervalFromScaled (150146641527235907/250000000000000000:ℚ) (4758483721824,4763521890923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530)⟩,⟨powerIntervalFromScaled (211557650442373787/500000000000000000:ℚ) (2856879621376,2861984285057), powerIntervalFromScaled (115936682424585907/250000000000000000:ℚ) (3265109053141,3270320689094)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9166823866465,9170449404905), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9398499519378,9401150058118)⟩,⟨powerIntervalFromScaled (18393447262292291/125000000000000000:ℚ) (613382966188,615827503963), powerIntervalFromScaled (182641977205873797/1000000000000000000:ℚ) (840295280216,843265842554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5037360160777,5053085257016), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5204845869815,5220317630446)⟩,⟨powerIntervalFromScaled (70653852608192291/125000000000000000:ℚ) (4355990730117,4361151910294), powerIntervalFromScaled (595588347774673797/1000000000000000000:ℚ) (4700909570035,4705968407557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023)⟩,⟨powerIntervalFromScaled (51420791075979791/125000000000000000:ℚ) (2742063328804,2747123400240), powerIntervalFromScaled (450185873486373797/1000000000000000000:ℚ) (3126967067152,3132151135343)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9398499519378,9401150058118), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9633332755018,9634968627086)⟩,⟨powerIntervalFromScaled (16918583813073919/125000000000000000:ℚ) (543072290966,545331211913), powerIntervalFromScaled (168847038517239909/1000000000000000000:ℚ) (749463919226,752235986269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5204845869815,5220317630446), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5375323997390,5390512778314)⟩,⟨powerIntervalFromScaled (69974281922723919/125000000000000000:ℚ) (4295096535663,4300271827775), powerIntervalFromScaled (588212403473539909/1000000000000000000:ℚ) (4616349091199,4621436460424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7007772217189,7019107375754)⟩,⟨powerIntervalFromScaled (49616849454723919/125000000000000000:ℚ) (2603070413649,2608067302933), powerIntervalFromScaled (434008600554739909/1000000000000000000:ℚ) (2964643398084,2969783924666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9633332755018,9634968627086), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871330665695,9871911764488)⟩,⟨powerIntervalFromScaled (60574977231618773/500000000000000000:ℚ) (462114290771,464143216540), powerIntervalFromScaled (19091469589732871/125000000000000000:ℚ) (647581369186,650111938121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5375323997390,5390512778314), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5548803324058,5563678958911)⟩,⟨powerIntervalFromScaled (275986617510468773/500000000000000000:ℚ) (4207967396672,4213160737208), powerIntervalFromScaled (72316579060082871/125000000000000000:ℚ) (4506109796311,4511231042006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7007772217189,7019107375754), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957)⟩,⟨powerIntervalFromScaled (189940598708168773/500000000000000000:ℚ) (2441777871471,2446688133605), powerIntervalFromScaled (51910976312595371/125000000000000000:ℚ) (2780221547255,2785297185035)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871330665695,9871911764488), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10355198057274,10356848567565)⟩,⟨powerIntervalFromScaled (40067955089267907/500000000000000000:ℚ) (253099703844,254429109861), powerIntervalFromScaled (27605380573644219/200000000000000000:ℚ) (558795787553,561097290882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5548803324058,5563678958911), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5904800191644,5918956970364)⟩,⟨powerIntervalFromScaled (261962534949317907/500000000000000000:ℚ) (3900152520160,3905388668558), powerIntervalFromScaled (114055927406384219/200000000000000000:ℚ) (4412781869903,4417928795764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7822958057975,7831693435919)⟩,⟨powerIntervalFromScaled (166325711671567907/500000000000000000:ℚ) (2012424978897,2017027568950), powerIntervalFromScaled (79550624310104219/200000000000000000:ℚ) (2610891082723,2615891802817)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10355198057274,10356848567565), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (989449201641863/25000000000000000:ℚ) (90577702183,91186879615), powerIntervalFromScaled (46085097136412769/500000000000000000:ℚ) (310313577493,311852925385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5904800191644,5918956970364), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (12411681412436863/25000000000000000:ℚ) (3606017881249,3611262600357), powerIntervalFromScaled (268604990417912769/500000000000000000:ℚ) (4045034111029,4050254262715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7822958057975,7831693435919), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (7126270739659363/25000000000000000:ℚ) (1607046290122,1611238099047), powerIntervalFromScaled (172697097101362769/500000000000000000:ℚ) (2125690246340,2130385659576)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11880720433506,11890073093075)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24526923723/400000000000:ℚ) (171383126514,172379054106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7045702410792,7056925768689)⟩,⟨powerIntervalFromScaled (4219974231311/10000000000000:ℚ) (2845891791642,2850992476759), powerIntervalFromScaled (256134379944582093/500000000000000000:ℚ) (3774404993505,3779648818877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9601278887448,9603054798862)⟩,⟨powerIntervalFromScaled (836922600569/5000000000000:ℚ) (740026698051,742777271022), powerIntervalFromScaled (150094782726332093/500000000000000000:ℚ) (1732859862479,1737193253338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11880720433506,11890073093075), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (3111040844173787/500000000000000000:ℚ) (6117872412,6182714786), powerIntervalFromScaled (19793746436232871/125000000000000000:ℚ) (682569301230,685185217538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7045702410792,7056925768689), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321)⟩,⟨powerIntervalFromScaled (43960687131029629/125000000000000000:ℚ) (2182323112749,2187061680485), powerIntervalFromScaled (238639860291526213/500000000000000000:ℚ) (3404818594018,3410049637641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9601278887448,9603054798862), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265)⟩,⟨powerIntervalFromScaled (6190658356729629/125000000000000000:ℚ) (125561743547,126347394338), powerIntervalFromScaled (110861036458726213/500000000000000000:ℚ) (1114529445222,1118019434813)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13520785384006,13539421279960)⟩,⟨powerIntervalFromScaled (20037238171494511/250000000000000000:ℚ) (253159708958,254489344191), powerIntervalFromScaled (172837802530915623/1000000000000000000:ℚ) (775404951289,778235233127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8297330124266,8304372690758)⟩,⟨powerIntervalFromScaled (350667056389284377/1000000000000000000:ℚ) (2173123712678,2177855414447), powerIntervalFromScaled (107302147946455489/250000000000000000:ℚ) (2917004411740,2922129785307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11572200301940,11579918763736)⟩,⟨powerIntervalFromScaled (23112449091484377/1000000000000000000:ℚ) (41375539501,41700339351), powerIntervalFromScaled (31654025041380489/250000000000000000:ℚ) (492795266795,494913564430)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13520785384006,13539421279960), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13805357299059,13825700291478)⟩,⟨powerIntervalFromScaled (11560548186851873/100000000000000000:ℚ) (431633055792,433570307089), powerIntervalFromScaled (16761107386443903/100000000000000000:ℚ) (741486130748,744240038880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8297330124266,8304372690758), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8516817662898,8523034975676)⟩,⟨powerIntervalFromScaled (36265545771576097/100000000000000000:ℚ) (2282180681838,2286990268537), powerIntervalFromScaled (40674004410548127/100000000000000000:ℚ) (2697260150450,2702300977810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11572200301940,11579918763736), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11919850219757,11929412793778)⟩,⟨powerIntervalFromScaled (2201767590556097/100000000000000000:ℚ) (38551929643,38858477570), powerIntervalFromScaled (7925302633808127/100000000000000000:ℚ) (249048177979,250362060099)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13805357299059,13825700291478), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14093152817497,14115249650635)⟩,⟨powerIntervalFromScaled (121226845450478621/1000000000000000000:ℚ) (462541569298,464571759258), powerIntervalFromScaled (176207358048762577/1000000000000000000:ℚ) (797522196778,800401131809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8516817662898,8523034975676), powerIntervalFromScaled (355453673/377904000:ℚ) (8739434633185,8744788762882)⟩,⟨powerIntervalFromScaled (360838730726537423/1000000000000000000:ℚ) (2265546762392,2270344958999), powerIntervalFromScaled (407627118165621379/1000000000000000000:ℚ) (2705833064352,2710877655532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11919850219757,11929412793778), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899)⟩,⟨powerIntervalFromScaled (6859332524837423/1000000000000000000:ℚ) (7051519396,7124815297), powerIntervalFromScaled (67323862479721379/1000000000000000000:ℚ) (196375085369,197477936567)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14093152817497,14115249650635), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14238261234560,14261252639880)⟩,⟨powerIntervalFromScaled (34424410357654523/250000000000000000:ℚ) (556855169258,559151451563), powerIntervalFromScaled (21012628207840071/125000000000000000:ℚ) (744645423270,747406537120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8739434633185,8744788762882), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8851918954590,8856827127695)⟩,⟨powerIntervalFromScaled (46542690694472429/125000000000000000:ℚ) (2371506604964,2376374431691), powerIntervalFromScaled (99418544250145477/250000000000000000:ℚ) (2610136296093,2615136647926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12451826815247,12464300934269)⟩,⟨powerIntervalFromScaled (1449268112297429/125000000000000000:ℚ) (15147099039,15287878922), powerIntervalFromScaled (11076942984670477/250000000000000000:ℚ) (106766304114,107459176442)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14238261234560,14261252639880), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14384177714869,14408075525406)⟩,⟨powerIntervalFromScaled (139299595874240109/1000000000000000000:ℚ) (566316714801,568638361701), powerIntervalFromScaled (170536503544277007/1000000000000000000:ℚ) (760412107613,763208897579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8851918954590,8856827127695), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8965188384596,8969640949348)⟩,⟨powerIntervalFromScaled (373306954061522993/1000000000000000000:ℚ) (2380468636059,2385342038133), powerIntervalFromScaled (399334632122759891/1000000000000000000:ℚ) (2626026263451,2631034302466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12451826815247,12464300934269), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12631959897662,12645443775875)⟩,⟨powerIntervalFromScaled (5726671408822993/1000000000000000000:ℚ) (5421423624,5479828038), powerIntervalFromScaled (39343846057059891/1000000000000000000:ℚ) (89798286669,90403335414)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14384177714869,14408075525406), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14530902973546,14555719071012)⟩,⟨powerIntervalFromScaled (35094433865409051/250000000000000000:ℚ) (572712542574,575051207296), powerIntervalFromScaled (172451797934496449/1000000000000000000:ℚ) (772883751350,775708430362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8965188384596,8969640949348), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9079243831235,9083231079841)⟩,⟨powerIntervalFromScaled (374797001182603551/1000000000000000000:ℚ) (2394321458257,2399203383691), powerIntervalFromScaled (100380299391415949/250000000000000000:ℚ) (2646996975737,2652014950193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12631959897662,12645443775875), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12813499682836,12828013139624)⟩,⟨powerIntervalFromScaled (318795204303551/1000000000000000000:ℚ) (80712687,82072745), powerIntervalFromScaled (8711011564765949/250000000000000000:ℚ) (75237415756,75763452170)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14530902973546,14555719071012), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14678437723026,14704184037667)⟩,⟨powerIntervalFromScaled (28185555949758619/200000000000000000:ℚ) (575984222104,578331552487), powerIntervalFromScaled (173842241245120011/1000000000000000000:ℚ) (781977519286,784822352301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9079243831235,9083231079841), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9194086198362,9197598367208)⟩,⟨powerIntervalFromScaled (376816325800779989/1000000000000000000:ℚ) (2413135080981,2418028399197), powerIntervalFromScaled (80847626896461381/200000000000000000:ℚ) (2673127052756,2678157075834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12813499682836,12828013139624), powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6162509864441381/200000000000000000:ℚ) (62899750803,63355693084)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14678437723026,14704184037667), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14826782673081,14853471183527)⟩,⟨powerIntervalFromScaled (17618197092022609/125000000000000000:ℚ) (576090176641,578437787220), powerIntervalFromScaled (43675827363737687/250000000000000000:ℚ) (787625763785,790483038539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9194086198362,9197598367208), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9309716385700,9312743655556)⟩,⟨powerIntervalFromScaled (94842360835537313/250000000000000000:ℚ) (2436987903552,2441895365644), powerIntervalFromScaled (50936196966277391/125000000000000000:ℚ) (2704503260003,2709547269891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13180806322469,13197438864524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3406675529464891/125000000000000000:ℚ) (52601849295,52996644770)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14826782673081,14853471183527), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14975938530844,15003581263965)⟩,⟨powerIntervalFromScaled (140427094661118721/1000000000000000000:ℚ) (573005893862,575345336667), powerIntervalFromScaled (87515306326951351/500000000000000000:ℚ) (789776074704,792638070857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9309716385700,9312743655556), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9426135288879,9428667785105)⟩,⟨powerIntervalFromScaled (191230367616048649/500000000000000000:ℚ) (2465966919110,2470891117179), powerIntervalFromScaled (411279534076981279/1000000000000000000:ℚ) (2741220640926,2746280360090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13180806322469,13197438864524), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24170540400081279/1000000000000000000:ℚ) (44163242705,44505791007)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14975938530844,15003581263965), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15125906000827,15154515031588)⟩,⟨powerIntervalFromScaled (34842103644091529/250000000000000000:ℚ) (566724293565,569047028004), powerIntervalFromScaled (3496397730369247/20000000000000000:ℚ) (788391439041,791250395934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9426135288879,9428667785105), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9543343799480,9545371592230)⟩,⟨powerIntervalFromScaled (7721889148346753/20000000000000000:ℚ) (2500167863607,2505111189202), powerIntervalFromScaled (103902977405033471/250000000000000000:ℚ) (2783382601904,2788459495587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13553760565367,13572592875190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5391943760008471/250000000000000000:ℚ) (37409841473,37708923824)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15125906000827,15154515031588), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (34441430903691113/250000000000000000:ℚ) (557256262016,559553624208), powerIntervalFromScaled (87033492300832809/500000000000000000:ℚ) (783450511747,786298595012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9543343799480,9545371592230), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (195137374037567191/500000000000000000:ℚ) (2539695312441,2544659914150), powerIntervalFromScaled (105122624129983887/250000000000000000:ℚ) (2831100952707,2836196186706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13553760565367,13572592875190), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9835958528832809/500000000000000000:ℚ) (32717585333,32985452819)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15428278582537,15458856625142)⟩,⟨powerIntervalFromScaled (67807654429009183/500000000000000000:ℚ) (544631369738,546894541729), powerIntervalFromScaled (172767871333496209/1000000000000000000:ℚ) (774948002802,777777270040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9780133189268,9781121565702)⟩,⟨powerIntervalFromScaled (395005634610503791/1000000000000000000:ℚ) (2584662727673,2589650467906), powerIntervalFromScaled (212959494564490817/500000000000000000:ℚ) (2884495905446,2889610303209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13932376099832,13953489787130)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22231187532296209/1000000000000000000:ℚ) (39097689422,39407787635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15428278582537,15458856625142), powerIntervalFromScaled (616963241/503872000:ℚ) (15580685090386,15612265942675)⟩,⟨powerIntervalFromScaled (66456775868497831/500000000000000000:ℚ) (528898798077,531118777398), powerIntervalFromScaled (34183723129400161/200000000000000000:ℚ) (762895189561,765697555325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9780133189268,9781121565702), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9899715831733,9900169385912)⟩,⟨powerIntervalFromScaled (80058208005859839/200000000000000000:ℚ) (2635192459077,2640204870083), powerIntervalFromScaled (215950493794952169/500000000000000000:ℚ) (2943696035189,2948830034286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13932376099832,13953489787130), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4860331437080161/200000000000000000:ℚ) (44512637533,44857392191)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15580685090386,15612265942675), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15887942011340,15921565328167)⟩,⟨powerIntervalFromScaled (110519886291594803/1000000000000000000:ℚ) (404254848480,406107139513), powerIntervalFromScaled (184021724907342527/1000000000000000000:ℚ) (849557710531,852547699478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9899715831733,9900169385912), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10140614800179,10141261390772)⟩,⟨powerIntervalFromScaled (394008668832157473/1000000000000000000:ℚ) (2575165934837,2580148881940), powerIntervalFromScaled (457577039573705197/1000000000000000000:ℚ) (3202027497716,3207227600179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45428662560542527/1000000000000000000:ℚ) (110723193854,111435966354)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15887942011340,15921565328167), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16198462071755,16234177295263)⟩,⟨powerIntervalFromScaled (101038575294313803/1000000000000000000:ℚ) (354744087041,356435869155), powerIntervalFromScaled (44426043596585317/250000000000000000:ℚ) (807409412144,810309812150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10140614800179,10141261390772), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10384198679617,10385986442478)⟩,⟨powerIntervalFromScaled (101778727723039683/250000000000000000:ℚ) (2700881919854,2705924342034), powerIntervalFromScaled (473694145821786197/1000000000000000000:ℚ) (3367624002612,3372850691469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11845407569410317/250000000000000000:ℚ) (117724188963,118471679397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16198462071755,16234177295263), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16512250755999,16550107704709)⟩,⟨powerIntervalFromScaled (44642157992579513/500000000000000000:ℚ) (296262772370,297752078058), powerIntervalFromScaled (6765090870075339/40000000000000000:ℚ) (751276460788,754052636556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10384198679617,10385986442478), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10630927494169,10633897886727)⟩,⟨powerIntervalFromScaled (16899748401852661/40000000000000000:ℚ) (2850768250293,2855870708569), powerIntervalFromScaled (246071011614320487/500000000000000000:ℚ) (3560348270938,3565591322325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176), powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1892907733895339/40000000000000000:ℚ) (117510950076,118257392046)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16512250755999,16550107704709), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17149655739298,17191947088724)⟩,⟨powerIntervalFromScaled (27152020428282697/1000000000000000000:ℚ) (52317058363,52710124120), powerIntervalFromScaled (95260943683297427/500000000000000000:ℚ) (893619383806,896699837533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10630927494169,10633897886727), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11133845528216,11139307257210)⟩,⟨powerIntervalFromScaled (207371047892402573/500000000000000000:ℚ) (2774901541412,2779975053960), powerIntervalFromScaled (560980305754717303/1000000000000000000:ℚ) (4308358386638,4313530709541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93842302537017303/1000000000000000000:ℚ) (318547570263,320115818146)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17149655739298,17191947088724), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (162496335019069573/1000000000000000000:ℚ) (708758317527,711436433536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11133845528216,11139307257210), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11649419556080,11657543536291)⟩,⟨powerIntervalFromScaled (456462266891730427/1000000000000000000:ℚ) (3190670802235,3195868641172), powerIntervalFromScaled (153722409504309229/250000000000000000:ℚ) (4924447685482,4929420764329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29154652133809229/250000000000000000:ℚ) (437153999193,439108077142)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18463926254473,18515700552134)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15627644319596549/125000000000000000:ℚ) (483779215883,485871541385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11649419556080,11657543536291), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12177699381637,12188659862542)⟩,⟨powerIntervalFromScaled (63460364300303451/125000000000000000:ℚ) (3725288582231,3730533795823), powerIntervalFromScaled (678401724343858589/1000000000000000000:ℚ) (5682511742252,5687089973048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17814117245138,17861147165849)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147964481485658589/1000000000000000000:ℚ) (618349408787,620806605939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18463926254473,18515700552134), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19140876234115,19197704917463)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123055593190309063/1000000000000000000:ℚ) (472740191121,474800389537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12177699381637,12188659862542), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12718733990095,12732708511752)⟩,⟨powerIntervalFromScaled (284294195846229471/500000000000000000:ℚ) (4393732375054,4398884198969), powerIntervalFromScaled (751678280473909063/1000000000000000000:ℚ) (6598202039182,6602112363234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17814117245138,17861147165849), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (188036494123809063/1000000000000000000:ℚ) (876689620206,879735690308)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19140876234115,19197704917463), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19831091383140,19893186899110)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (192656778947441889/1000000000000000000:ℚ) (908242418459,911352202005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12718733990095,12732708511752), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13272571577476,13289740927823)⟩,⟨powerIntervalFromScaled (639350864503238327/1000000000000000000:ℚ) (5212375814872,5217217218317), powerIntervalFromScaled (834871003349441889/1000000000000000000:ℚ) (7688279066838,7691159568200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19604430783933,19664784338005)⟩,⟨powerIntervalFromScaled (1846523485038327/1000000000000000000:ℚ) (1042593550,1056303825), powerIntervalFromScaled (236981304298441889/1000000000000000000:ℚ) (1227991619536,1231666743645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19831091383140,19893186899110), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (136135430843112769/500000000000000000:ℚ) (1503179452367,1507243827160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13272571577476,13289740927823), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (180032990945905897/250000000000000000:ℚ) (6198740451380,6202965999364), powerIntervalFromScaled (464061421126312769/500000000000000000:ℚ) (8970433572741,8971822462408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19604430783933,19664784338005), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (147468460803462769/500000000000000000:ℚ) (1688870429137,1693155849240)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T38Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T38Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T38Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T38Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T38Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T38Pack4Fast.wy smallRowParametersB9T38Pack4Fast.wz smallRowParametersB9T38Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9017676273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7537428273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-657123/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8731520273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2760056273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-30037/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9193514273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3164050273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-137679/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9165913273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4787417273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-334649/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T35Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T36Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB9T37Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB9T38Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
