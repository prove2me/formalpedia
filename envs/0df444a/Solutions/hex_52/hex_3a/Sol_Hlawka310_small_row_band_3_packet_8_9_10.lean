-- Prove2me | solution 1 for Hlawka310.small_row_band_3_packet_8_9_10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:17:00.566145+00:00
-- url     : https://prove2.me/submissions/5fd2951a-a22f-4090-bc11-5ced65ea2092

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

def smallRowParametersB3T8Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(6982846273129/8000000000000:ℚ),(4627030273129/8000000000000:ℚ),(-54703/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (915142267526012221/1000000000000000000:ℚ) (8778254177164,8779962074860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (409375663/1284873600:ℚ) (864927799150,874877484001)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (881732690196712221/1000000000000000000:ℚ) (8311387585722,8313682940017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (881732690196712221/1000000000000000000:ℚ) (8311387585722,8313682940017)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561), powerIntervalFromScaled (7463809213/25697472000:ℚ) (709528874838,718355419939)⟩,⟨powerIntervalFromScaled (31928992439145313/40000000000000000:ℚ) (7180829631792,7184380831430), powerIntervalFromScaled (891268808587589741/1000000000000000000:ℚ) (8443813215585,8445945819144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (864927799150,874877484001), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1210145509707,1222146868491)⟩,⟨powerIntervalFromScaled (29913826644937313/40000000000000000:ℚ) (6524823674477,6528984194726), powerIntervalFromScaled (848939949707889741/1000000000000000000:ℚ) (7861146284289,7863971141185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1444956003357,1458077259574)⟩,⟨powerIntervalFromScaled (28970105080605313/40000000000000000:ℚ) (6224590328260,6228997456344), powerIntervalFromScaled (831454184631089741/1000000000000000000:ℚ) (7624365955633,7627453980379)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (709528874838,718355419939), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936)⟩,⟨powerIntervalFromScaled (414076455661390123/500000000000000000:ℚ) (7579922648115,7583058856853), powerIntervalFromScaled (918502550067227763/1000000000000000000:ℚ) (8825660252185,8827306394576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1210145509707,1222146868491), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1617630529539,1631458985891)⟩,⟨powerIntervalFromScaled (385345446913640123/500000000000000000:ℚ) (6819811221893,6823709360505), powerIntervalFromScaled (868440886580327763/1000000000000000000:ℚ) (8127927510720,8130443127412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1444956003357,1458077259574), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1921723361097,1936591888799)⟩,⟨powerIntervalFromScaled (370088801768240123/500000000000000000:ℚ) (6426748588762,6430991980321), powerIntervalFromScaled (844959837215327763/1000000000000000000:ℚ) (7807047143767,7809933077925)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1240040842762,1252195878528)⟩,⟨powerIntervalFromScaled (431436666808278549/500000000000000000:ℚ) (8051471112570,8054076707897), powerIntervalFromScaled (1816732483968699/2000000000000000:ℚ) (8682908105320,8684739051120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1617630529539,1631458985891), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1845102471647,1859731732232)⟩,⟨powerIntervalFromScaled (401059874123078549/500000000000000000:ℚ) (7232377574796,7235876995647), powerIntervalFromScaled (1702355781848899/2000000000000000:ℚ) (7891617575392,7894407785907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1921723361097,1936591888799), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2187384006973,2202974625845)⟩,⟨powerIntervalFromScaled (383897729442428549/500000000000000000:ℚ) (6782193954993,6786126629269), powerIntervalFromScaled (1641537215537299/2000000000000000:ℚ) (7480812733550,7484054991027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1240040842762,1252195878528), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284)⟩,⟨powerIntervalFromScaled (216296999308217389/250000000000000000:ℚ) (8083229180165,8085797531494), powerIntervalFromScaled (910108989479839759/1000000000000000000:ℚ) (8707398675738,8709198163739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1845102471647,1859731732232), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2088579602903,2103920370590)⟩,⟨powerIntervalFromScaled (200329251025567389/250000000000000000:ℚ) (7221743940856,7225254087950), powerIntervalFromScaled (849602826591339759/1000000000000000000:ℚ) (7870167936895,7872982554341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2187384006973,2202974625845), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2471439143791,2487634685157)⟩,⟨powerIntervalFromScaled (190736393161392389/250000000000000000:ℚ) (6719333750518,6723323440102), powerIntervalFromScaled (815374673058739759/1000000000000000000:ℚ) (7408680863863,7411999073486)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626)⟩,⟨powerIntervalFromScaled (863413003499410653/1000000000000000000:ℚ) (8058872018041,8061468950686), powerIntervalFromScaled (453898352167074833/500000000000000000:ℚ) (8674909257022,8676750454933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2088579602903,2103920370590), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2348192297483,2364145253020)⟩,⟨powerIntervalFromScaled (796603752960010653/1000000000000000000:ℚ) (7159410319031,7162982871823), powerIntervalFromScaled (422072285054774833/500000000000000000:ℚ) (7795980472821,7798878832363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2471439143791,2487634685157), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2774036354741,2790708197183)⟩,⟨powerIntervalFromScaled (753947458543710653/1000000000000000000:ℚ) (6603204308929,6607297016666), powerIntervalFromScaled (402929308010374833/500000000000000000:ℚ) (7281970676527,7285419764958)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681)⟩,⟨powerIntervalFromScaled (214390198768214921/250000000000000000:ℚ) (7978732299210,7981422493265), powerIntervalFromScaled (901444452730734721/1000000000000000000:ℚ) (8585855156166,8587809749482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2348192297483,2364145253020), powerIntervalFromScaled (404486717/755808000:ℚ) (2624064759695,2640520971338)⟩,⟨powerIntervalFromScaled (196999244926789921/250000000000000000:ℚ) (7046030694887,7049714678285), powerIntervalFromScaled (834823560610434721/1000000000000000000:ℚ) (7669811599105,7672849953659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2774036354741,2790708197183), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3095316338253,3112324869755)⟩,⟨powerIntervalFromScaled (185204147466364921/250000000000000000:ℚ) (6434903132358,6439139718137), powerIntervalFromScaled (792239154884634721/1000000000000000000:ℚ) (7101841883823,7105471352793)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217)⟩,⟨powerIntervalFromScaled (204780562396723941/250000000000000000:ℚ) (7458772687762,7462038263091), powerIntervalFromScaled (36133137492300621/40000000000000000:ℚ) (8612236663084,8614157806919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2624064759695,2640520971338), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3225058463818,3242157774150)⟩,⟨powerIntervalFromScaled (186154176023398941/250000000000000000:ℚ) (6483467178472,6487662914114), powerIntervalFromScaled (33356835827732621/40000000000000000:ℚ) (7657628128225,7660679838302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3095316338253,3112324869755), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3794456856545,3811678037311)⟩,⟨powerIntervalFromScaled (171916169444373941/250000000000000000:ℚ) (5768033288207,5772773646754), powerIntervalFromScaled (31471829513500621/40000000000000000:ℚ) (7030252413646,7033951689394)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131)⟩,⟨powerIntervalFromScaled (195874829551588359/250000000000000000:ℚ) (6987012134116,6990753047394), powerIntervalFromScaled (216607830745602397/250000000000000000:ℚ) (8100304565406,8102852814765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3225058463818,3242157774150), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3892451708991,3909651780570)⟩,⟨powerIntervalFromScaled (176208192940613359/250000000000000000:ℚ) (5980878826698,5985470294150), powerIntervalFromScaled (198003603738202397/250000000000000000:ℚ) (7098881617717,7102513994646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3794456856545,3811678037311), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4569871465867,4586624840602)⟩,⟨powerIntervalFromScaled (159283866439813359/250000000000000000:ℚ) (5156105777037,5161207314521), powerIntervalFromScaled (183768643920027397/250000000000000000:ℚ) (6361744038561,6366041129350)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (408546530665162769/500000000000000000:ℚ) (7431636240496,7434930392108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3892451708991,3909651780570), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5429671167650,5445188324385)⟩,⟨powerIntervalFromScaled (284862352345668081/500000000000000000:ℚ) (4374755730973,4380158666129), powerIntervalFromScaled (369222414550562769/500000000000000000:ℚ) (6404652097760,6408913853413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4569871465867,4586624840602), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (335351426706762769/500000000000000000:ℚ) (5560180774382,5565055223193)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8470227211576,8476801223298)⟩,⟨powerIntervalFromScaled (1400049388351/5000000000000:ℚ) (1540388701731,1544696428571), powerIntervalFromScaled (182062388954851059/250000000000000000:ℚ) (6275134786312,6279501882338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5429671167650,5445188324385), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9333663905055,9336671986394)⟩,⟨powerIntervalFromScaled (970114006803/5000000000000:ℚ) (898486070704,901724130434), powerIntervalFromScaled (160895100431601059/250000000000000000:ℚ) (5232930599854,5237992491082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371)⟩,⟨powerIntervalFromScaled (404529036629/10000000000000:ℚ) (89729546949,90363202952), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8470227211576,8476801223298), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (21531877034794687/40000000000000000:ℚ) (4024770316697,4030242686246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9333663905055,9336671986394), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14351692043082,14376055510886)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18078130260878687/40000000000000000:ℚ) (3112903051211,3118331398846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (484102085081234721/1000000000000000000:ℚ) (3443658126729,3449143238183)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16684381069847,16724525688810)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288912499816312221/1000000000000000000:ℚ) (1612890877531,1617290302656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14351692043082,14376055510886), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17290113333981,17334617448171)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (349921675752412221/1000000000000000000:ℚ) (2137335262256,2142264592297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20047832411690,20113404146038)⟩,⟨powerIntervalFromScaled (30939650803576073/250000000000000000:ℚ) (464038975961,466170955722), powerIntervalFromScaled (627800345539112221/1000000000000000000:ℚ) (5045475370336,5050630992212)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16684381069847,16724525688810), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29630270239382899/62500000000000000:ℚ) (3339451368172,3344923941323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17290113333981,17334617448171), powerIntervalFromScaled (720253777/513949440:ℚ) (20520302731854,20589671373859)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32426597647526649/62500000000000000:ℚ) (3812664400212,3818156973116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20047832411690,20113404146038), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23771852351619,23868689684554)⟩,⟨powerIntervalFromScaled (53210485233510311/200000000000000000:ℚ) (1428889957942,1433046619032), powerIntervalFromScaled (52920462089370399/62500000000000000:ℚ) (7831057678621,7833916573951)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21897766654702,21978494719320)⟩,⟨powerIntervalFromScaled (1213519897032977/7812500000000000:ℚ) (647985460565,650638145125), powerIntervalFromScaled (230436992858653021/500000000000000000:ℚ) (3203609429479,3209058343130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20520302731854,20589671373859), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22245777672051,22329441611731)⟩,⟨powerIntervalFromScaled (780136526405551/3906250000000000:ℚ) (937486104645,940805034003), powerIntervalFromScaled (247984337479203021/500000000000000000:ℚ) (3568412246329,3573906187268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23771852351619,23868689684554), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25760448283862,25875143983083)⟩,⟨powerIntervalFromScaled (16402184773010033/31250000000000000:ℚ) (3878113732241,3883601905837), powerIntervalFromScaled (425269456046803021/500000000000000000:ℚ) (7882913545920,7885713670997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21897766654702,21978494719320), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111)⟩,⟨powerIntervalFromScaled (42711457871769451/200000000000000000:ℚ) (1034504604179,1038014384016), powerIntervalFromScaled (539217581404288921/1000000000000000000:ℚ) (4034889731017,4040360712477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22245777672051,22329441611731), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24045329193432,24144577146252)⟩,⟨powerIntervalFromScaled (49671678218749451/200000000000000000:ℚ) (1291452068134,1295404488277), powerIntervalFromScaled (563645438618388921/1000000000000000000:ℚ) (4306330955320,4311750861386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25760448283862,25875143983083), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27833993700250,27968085179563)⟩,⟨powerIntervalFromScaled (119965090454969451/200000000000000000:ℚ) (4718578923967,4723872892163), powerIntervalFromScaled (945996241949488921/1000000000000000000:ℚ) (9216581882894,9217704486581)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24787571847218,24893436235645)⟩,⟨powerIntervalFromScaled (6764917163300879/20000000000000000:ℚ) (2033362808512,2038204088180), powerIntervalFromScaled (514256544392023051/1000000000000000000:ℚ) (3763427048496,3768921826992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24045329193432,24144577146252), powerIntervalFromScaled (31592668639/20557977600:ℚ) (24972994289775,25080528115453)⟩,⟨powerIntervalFromScaled (7249203953286879/20000000000000000:ℚ) (2250817518991,2255834336411), powerIntervalFromScaled (532965732372823051/1000000000000000000:ℚ) (3966332260477,3971811900066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27833993700250,27968085179563), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28902748710458,29047126800456)⟩,⟨powerIntervalFromScaled (14826532966922879/20000000000000000:ℚ) (6441414709628,6445645849776), powerIntervalFromScaled (929625600873123051/1000000000000000000:ℚ) (8983162115212,8984600367027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24787571847218,24893436235645), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369)⟩,⟨powerIntervalFromScaled (5753347330071963/15625000000000000:ℚ) (2303519607442,2308574120812), powerIntervalFromScaled (549641074381833171/1000000000000000000:ℚ) (4150024167342,4155476710995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (24972994289775,25080528115453), powerIntervalFromScaled (80372930377/51394944000:ℚ) (25919309890804,26035464370636)⟩,⟨powerIntervalFromScaled (12086139793134551/31250000000000000:ℚ) (2475975368278,2481140851011), powerIntervalFromScaled (562373391508533171/1000000000000000000:ℚ) (4292057171749,4297480414323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28902748710458,29047126800456), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29992891016563,30147954567266)⟩,⟨powerIntervalFromScaled (12183311178884463/15625000000000000:ℚ) (6937698301167,6941486213103), powerIntervalFromScaled (973622411171533171/1000000000000000000:ℚ) (9614797054213,9615360933789)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26819958630363,26944469913450)⟩,⟨powerIntervalFromScaled (397672924418013659/1000000000000000000:ℚ) (2579348779494,2584572092455), powerIntervalFromScaled (584538149864735229/1000000000000000000:ℚ) (4542922525030,4548277014280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (25919309890804,26035464370636), powerIntervalFromScaled (163528378313/102789888000:ℚ) (26884318383310,27009432382528)⟩,⟨powerIntervalFromScaled (410289350675413659/1000000000000000000:ℚ) (2700489371186,2705772594209), powerIntervalFromScaled (591034396772535229/1000000000000000000:ℚ) (4617306438870,4622636514865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29992891016563,30147954567266), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31104469003381,31270621563043)⟩,⟨powerIntervalFromScaled (817647463251313659/1000000000000000000:ℚ) (7439047150506,7442333512637), powerIntervalFromScaled (1017153314824035229/1000000000000000000:ℚ) (10252694486953,10253077049421)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26819958630363,26944469913450), powerIntervalFromScaled (3231915337/2015488000:ℚ) (27341345704073,27470760572472)⟩,⟨powerIntervalFromScaled (463815693185790817/1000000000000000000:ℚ) (3233702817425,3239157701536), powerIntervalFromScaled (565768981656104643/1000000000000000000:ℚ) (4330193176692,4335607347356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (26884318383310,27009432382528), powerIntervalFromScaled (65967854837/41115955200:ℚ) (27373845535919,27503567630953)⟩,⟨powerIntervalFromScaled (470251668480490817/1000000000000000000:ℚ) (3299854768904,3305321312810), powerIntervalFromScaled (569049687504204643/1000000000000000000:ℚ) (4367141124013,4372546027217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31104469003381,31270621563043), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31668311299790,31840161146021)⟩,⟨powerIntervalFromScaled (892266730487590817/1000000000000000000:ℚ) (8457709711575,8459825055995), powerIntervalFromScaled (1002709039011004643/1000000000000000000:ℚ) (10039774598353,10039834186456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3231915337/2015488000:ℚ) (27341345704073,27470760572472), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (239377285203537231/500000000000000000:ℚ) (3387904902852,3393383900887), powerIntervalFromScaled (291119672210085753/500000000000000000:ℚ) (4516693144704,4522055810623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (27373845535919,27503567630953), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (241002276795837231/500000000000000000:ℚ) (3421754601522,3427237473177), powerIntervalFromScaled (291119672210085753/500000000000000000:ℚ) (4516693144704,4522055810623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31668311299790,31840161146021), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (455725564989387231/500000000000000000:ℚ) (8726274590924,8728049762973), powerIntervalFromScaled (511754779948885753/500000000000000000:ℚ) (10346840306033,10347367796018)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T8Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T8Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (51813019/171316480:ℚ) (773693729652,783001654273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (1017471559/3212184000:ℚ) (854170933288,864047404634)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2167528402938,2183070521725)⟩,⟨powerIntervalFromScaled (59668426565210311/200000000000000000:ℚ) (1690836917807,1695329496548), powerIntervalFromScaled (35781892223270399/62500000000000000:ℚ) (4406223462909,4411618055599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (773693729652,783001654273), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1380453479153,1393286295821)⟩,⟨powerIntervalFromScaled (75464111083290311/200000000000000000:ℚ) (2387717727602,2392828743441), powerIntervalFromScaled (39866815750582899/62500000000000000:ℚ) (5164831939507,5169929059277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (854170933288,864047404634), powerIntervalFromScaled (536919011/1284873600:ℚ) (1545409309080,1558953065096)⟩,⟨powerIntervalFromScaled (72150775697790311/200000000000000000:ℚ) (2235264153531,2240269495761), powerIntervalFromScaled (39363833227857899/62500000000000000:ℚ) (5069360987932,5074505236438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2167528402938,2183070521725), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156)⟩,⟨powerIntervalFromScaled (101047331385876073/250000000000000000:ℚ) (2641696292439,2646951476217), powerIntervalFromScaled (655087090641512221/1000000000000000000:ℚ) (5370991431796,5375977861678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1380453479153,1393286295821), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342)⟩,⟨powerIntervalFromScaled (123526207256226073/250000000000000000:ℚ) (3548723775900,3554216762082), powerIntervalFromScaled (733794583020012221/1000000000000000000:ℚ) (6345472096449,6349782474572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1545409309080,1558953065096), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (116487106143851073/250000000000000000:ℚ) (3255576590603,3261035551746), powerIntervalFromScaled (717299000027312221/1000000000000000000:ℚ) (6136967909454,6141442982337)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364)⟩,⟨powerIntervalFromScaled (20369805497445313/40000000000000000:ℚ) (3709658074394,3715154162477), powerIntervalFromScaled (628025857218589741/1000000000000000000:ℚ) (5048138859473,5053293221447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2176341208350,2191904958342), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2647045251187,2663537051137)⟩,⟨powerIntervalFromScaled (24148265914353313/40000000000000000:ℚ) (4763512915230,4768789819496), powerIntervalFromScaled (717798608787889741/1000000000000000000:ℚ) (6143250219979,6147720483181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2998175219741,3015099188142)⟩,⟨powerIntervalFromScaled (22742017366333313/40000000000000000:ℚ) (4361511967947,4366918313308), powerIntervalFromScaled (689702749345389741/1000000000000000000:ℚ) (5793171656736,5797895032330)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794)⟩,⟨powerIntervalFromScaled (272785783718490123/500000000000000000:ℚ) (4104950643231,4110410980373), powerIntervalFromScaled (604535642661135819/1000000000000000000:ℚ) (4773128105111,4778401275591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2647045251187,2663537051137), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2900871180685,2917695682941)⟩,⟨powerIntervalFromScaled (321033612061140123/500000000000000000:ℚ) (5214860650264,5219932018972), powerIntervalFromScaled (698923645603235819/1000000000000000000:ℚ) (5907341117149,5911985324670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2998175219741,3015099188142), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3290182383620,3307317997284)⟩,⟨powerIntervalFromScaled (301552496343990123/500000000000000000:ℚ) (4756538430206,4761818024694), powerIntervalFromScaled (663810648747835819/1000000000000000000:ℚ) (5476421894975,5481347125240)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531)⟩,⟨powerIntervalFromScaled (272679195815262803/500000000000000000:ℚ) (4102593863360,4108054587750), powerIntervalFromScaled (602910917779427763/1000000000000000000:ℚ) (4754289378699,4759569837446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2900871180685,2917695682941), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3167112893464,3184174736033)⟩,⟨powerIntervalFromScaled (321863087040162803/500000000000000000:ℚ) (5234672427403,5239733400137), powerIntervalFromScaled (699368319482527763/1000000000000000000:ℚ) (5912864860843,5917505154053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3290182383620,3307317997284), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3596687533756,3613914974790)⟩,⟨powerIntervalFromScaled (300376075102312803/500000000000000000:ℚ) (4729295269084,4734585225450), powerIntervalFromScaled (660437199189027763/1000000000000000000:ℚ) (5435573709233,5440523013408)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150)⟩,⟨powerIntervalFromScaled (270856486427178549/500000000000000000:ℚ) (4062358689488,4067825712290), powerIntervalFromScaled (1195729361582499/2000000000000000:ℚ) (4695930161681,4701232489190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3167112893464,3184174736033), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3445841935001,3463040121878)⟩,⟨powerIntervalFromScaled (320894454640778549/500000000000000000:ℚ) (5211539266107,5216612366687), powerIntervalFromScaled (1392459309063899/2000000000000000:ℚ) (5873911623189,5878579355288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3596687533756,3613914974790), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3917775418063,3934968148751)⟩,⟨powerIntervalFromScaled (297298053297128549/500000000000000000:ℚ) (4658252532969,4663568405150), powerIntervalFromScaled (1306544381005499/2000000000000000:ℚ) (5349139480977,5354138210988)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879)⟩,⟨powerIntervalFromScaled (133663807243342389/250000000000000000:ℚ) (3984822167722,3990299645161), powerIntervalFromScaled (589420272711839759/1000000000000000000:ℚ) (4598788231441,4604124553551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3445841935001,3463040121878), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3737127417331,3754355484501)⟩,⟨powerIntervalFromScaled (159068373177792389/250000000000000000:ℚ) (5145858452738,5150965149903), powerIntervalFromScaled (689528880255939759/1000000000000000000:ℚ) (5791025725251,5795750556954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3917775418063,3934968148751), powerIntervalFromScaled (574496653/856582400:ℚ) (4253527862063,4270552825844)⟩,⟨powerIntervalFromScaled (146163439644217389/250000000000000000:ℚ) (4544242901963,4549596973617), powerIntervalFromScaled (642335531949739759/1000000000000000000:ℚ) (5218063251599,5223132947383)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844)⟩,⟨powerIntervalFromScaled (524207044677610653/1000000000000000000:ℚ) (3870918714141,3876407452544), powerIntervalFromScaled (288801746887174833/500000000000000000:ℚ) (4463945923440,4469324342995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3737127417331,3754355484501), powerIntervalFromScaled (263954041/403097600:ℚ) (4041036191315,4058182361838)⟩,⟨powerIntervalFromScaled (627200042078210653/1000000000000000000:ℚ) (5038387453519,5043546417947), powerIntervalFromScaled (339644894333374833/500000000000000000:ℚ) (5665101674533,5669909858907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4253527862063,4270552825844), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4604023978519,4620741787555)⟩,⟨powerIntervalFromScaled (570944099506510653/1000000000000000000:ℚ) (4388521988742,4393921315728), powerIntervalFromScaled (313824872096774833/500000000000000000:ℚ) (5043696887538,5048853349517)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687)⟩,⟨powerIntervalFromScaled (127598148243064921/250000000000000000:ℚ) (3721947657495,3727443548225), powerIntervalFromScaled (562443049448734721/1000000000000000000:ℚ) (4292838419399,4298261481186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (4041036191315,4058182361838), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4357633000826,4374580330093)⟩,⟨powerIntervalFromScaled (153647760957914921/250000000000000000:ℚ) (4890248570268,4895473957131), powerIntervalFromScaled (665539171227234721/1000000000000000000:ℚ) (5497389928867,5502302624820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4604023978519,4620741787555), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494)⟩,⟨powerIntervalFromScaled (138372132572889921/250000000000000000:ℚ) (4192782620935,4198227095858), powerIntervalFromScaled (609240392506834721/1000000000000000000:ℚ) (4827813837661,4833065224505)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6092145502241,6106270143272)⟩,⟨powerIntervalFromScaled (114551366795348941/250000000000000000:ℚ) (3176388620248,3181831769854), powerIntervalFromScaled (22249112445820621/40000000000000000:ℚ) (4223310654616,4228748970114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4357633000826,4374580330093), powerIntervalFromScaled (12425395711/17131648000:ℚ) (5029139985034,5045318801078)⟩,⟨powerIntervalFromScaled (141075150350198941/250000000000000000:ℚ) (4313688515432,4319106674067), powerIntervalFromScaled (26422562863208621/40000000000000000:ℚ) (5437108203623,5442056611701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5744728601624,5759627875253)⟩,⟨powerIntervalFromScaled (123217423495823941/250000000000000000:ℚ) (3535695791016,3541188055823), powerIntervalFromScaled (23975733447344621/40000000000000000:ℚ) (4713584584618,4718880410119)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6092145502241,6106270143272), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311)⟩,⟨powerIntervalFromScaled (102950115797088359/250000000000000000:ℚ) (2715117501902,2720407402629), powerIntervalFromScaled (126326427777627397/250000000000000000:ℚ) (3667564649487,3673060951660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (5029139985034,5045318801078), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5752129122796,5767012896306)⟩,⟨powerIntervalFromScaled (129774165047213359/250000000000000000:ℚ) (3815592266560,3821084678287), powerIntervalFromScaled (152901565707802397/250000000000000000:ℚ) (4855388673621,4860628725000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5744728601624,5759627875253), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6580260784975,6593142113284)⟩,⟨powerIntervalFromScaled (109120934622763359/250000000000000000:ℚ) (2957596969229,2962980873295), powerIntervalFromScaled (135011850293052397/250000000000000000:ℚ) (4044017674775,4049487371647)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (222455532463162769/500000000000000000:ℚ) (3041888261145,3047297758295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5752129122796,5767012896306), powerIntervalFromScaled (927505853/1070728000:ℚ) (7354349213647,7364917274613)⟩,⟨powerIntervalFromScaled (188875904834268081/500000000000000000:ℚ) (2391729045887,2396842641629), powerIntervalFromScaled (276238543860312769/500000000000000000:ℚ) (4181528455731,4186975117755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6580260784975,6593142113284), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (234831960751362769/500000000000000000:ℚ) (3293795891654,3299261450621)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7354349213647,7364917274613), powerIntervalFromScaled (796751069/755808000:ℚ) (11189245246937,11195149681546)⟩,⟨powerIntervalFromScaled (40875159227/5000000000000:ℚ) (8559286295,8650022458), powerIntervalFromScaled (112778149281676059/250000000000000000:ℚ) (3104398191604,3109824410288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117), powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249457519365334721/1000000000000000000:ℚ) (1299859496103,1303825015713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11189245246937,11195149681546), powerIntervalFromScaled (9834744761/8565824000:ℚ) (13421068900552,13439621733325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (158224963691234721/1000000000000000000:ℚ) (665806110838,668504671005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15457333919102,15488970219281)⟩,⟨powerIntervalFromScaled (9831859907478549/500000000000000000:ℚ) (31086351351,31355460993), powerIntervalFromScaled (363159812286834721/1000000000000000000:ℚ) (2257204567885,2262226051064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (1898162316837313/40000000000000000:ℚ) (113450247595,114211412768), powerIntervalFromScaled (403914732273527763/1000000000000000000:ℚ) (2639059454756,2644313335517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9834744761/8565824000:ℚ) (13421068900552,13439621733325), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15869251386082,15903694309956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (324444868546627763/1000000000000000000:ℚ) (1912623993892,1917353022691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15457333919102,15488970219281), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (6416549795309313/40000000000000000:ℚ) (679384380148,682117414501), powerIntervalFromScaled (569063238069327763/1000000000000000000:ℚ) (4367293940990,4372698804893)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012)⟩,⟨powerIntervalFromScaled (12941233454603707/62500000000000000:ℚ) (988584511758,992005738711), powerIntervalFromScaled (410739292536512221/1000000000000000000:ℚ) (2704842335690,2710127558171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15869251386082,15903694309956), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17175178592160,17218847690456)⟩,⟨powerIntervalFromScaled (8008849720416207/62500000000000000:ℚ) (488388359620,490594750628), powerIntervalFromScaled (338344699980912221/1000000000000000000:ℚ) (2034236016351,2039078068030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (1041916289/755808000:ℚ) (19813785681521,19877495989656)⟩,⟨powerIntervalFromScaled (23187903752509957/62500000000000000:ℚ) (2329234148298,2334306397875), powerIntervalFromScaled (604209529900912221/1000000000000000000:ℚ) (4769344910329,4774619553357)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073)⟩,⟨powerIntervalFromScaled (29018878354520681/100000000000000000:ℚ) (1623371821315,1627784094062), powerIntervalFromScaled (200702366214857383/500000000000000000:ℚ) (2614995709013,2620237516132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17175178592160,17218847690456), powerIntervalFromScaled (134919822691/102789888000:ℚ) (17848718321669,17897331796290)⟩,⟨powerIntervalFromScaled (21832219004710681/100000000000000000:ℚ) (1068600057919,1072173607502), powerIntervalFromScaled (166424580125707383/500000000000000000:ℚ) (1985868564223,1990667003205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19813785681521,19877495989656), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20595766892985,20665746786147)⟩,⟨powerIntervalFromScaled (48218289898320681/100000000000000000:ℚ) (3423615240273,3429098310309), powerIntervalFromScaled (304845329618557383/500000000000000000:ℚ) (4833057947113,4838307196267)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166)⟩,⟨powerIntervalFromScaled (77707754775351073/250000000000000000:ℚ) (1795861642516,1800471284267), powerIntervalFromScaled (426230653490309283/1000000000000000000:ℚ) (2856070627061,2861418931958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134919822691/102789888000:ℚ) (17848718321669,17897331796290), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18536018667001,18589801454273)⟩,⟨powerIntervalFromScaled (60696789256501073/250000000000000000:ℚ) (1249105964946,1252991151052), powerIntervalFromScaled (361716084801009283/1000000000000000000:ℚ) (2244030577718,2249042407580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20595766892985,20665746786147), powerIntervalFromScaled (122414859/85658240:ℚ) (21393824480619,21470347734385)⟩,⟨powerIntervalFromScaled (129373003539401073/250000000000000000:ℚ) (3798272490316,3803765806638), powerIntervalFromScaled (649770712812209283/1000000000000000000:ℚ) (5307061144808,5312083184408)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857)⟩,⟨powerIntervalFromScaled (82539229329543119/250000000000000000:ℚ) (1962309640310,1967086201401), powerIntervalFromScaled (28109898522514149/62500000000000000:ℚ) (3090713331598,3096136051589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18536018667001,18589801454273), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19237111399186,19296291441718)⟩,⟨powerIntervalFromScaled (66533682001993119/250000000000000000:ℚ) (1429539545017,1433697122930), powerIntervalFromScaled (24342973071645399/62500000000000000:ℚ) (2501710642693,2506891114987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21393824480619,21470347734385), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22207995791002,22291339742317)⟩,⟨powerIntervalFromScaled (137978827342443119/250000000000000000:ℚ) (4175281810761,4180729667235), powerIntervalFromScaled (43062024950389149/62500000000000000:ℚ) (5784405956535,5789135272567)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505)⟩,⟨powerIntervalFromScaled (23275850261859343/62500000000000000:ℚ) (2342227501133,2347308551085), powerIntervalFromScaled (438018564195909101/1000000000000000000:ℚ) (2972892087255,2978280898811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19237111399186,19296291441718), powerIntervalFromScaled (281913135067/205579776000:ℚ) (19592839706467,19654804783704)⟩,⟨powerIntervalFromScaled (19538296080796843/62500000000000000:ℚ) (1811008957599,1815634712424), powerIntervalFromScaled (379945909915809101/1000000000000000000:ℚ) (2412170780968,2417297368184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22207995791002,22291339742317), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22621135606533,22707995007939)⟩,⟨powerIntervalFromScaled (38106323529646843/62500000000000000:ℚ) (4833180459676,4838429658787), powerIntervalFromScaled (685264932339309101/1000000000000000000:ℚ) (5738478706366,5743238822264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606)⟩,⟨powerIntervalFromScaled (381540159360405591/1000000000000000000:ℚ) (2427058718195,2432194604243), powerIntervalFromScaled (448327342284820163/1000000000000000000:ℚ) (3076273255010,3081692185106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281913135067/205579776000:ℚ) (19592839706467,19654804783704), powerIntervalFromScaled (71081958251/51394944000:ℚ) (19952027806874,20016836013939)⟩,⟨powerIntervalFromScaled (323925039753505591/1000000000000000000:ℚ) (1908122565584,1912847193496), powerIntervalFromScaled (392503814118120163/1000000000000000000:ℚ) (2530231496273,2535428118763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22621135606533,22707995007939), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23038317600242,23128763100148)⟩,⟨powerIntervalFromScaled (626754629760105591/1000000000000000000:ℚ) (5033130428707,5038291862658), powerIntervalFromScaled (703696522739020163/1000000000000000000:ℚ) (5966715908497,5971317638763)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680)⟩,⟨powerIntervalFromScaled (48791421782146709/125000000000000000:ℚ) (2509679041889,2514864075020), powerIntervalFromScaled (458301981837308923/1000000000000000000:ℚ) (3177371845078,3182815208930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (19952027806874,20016836013939), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20314679538658,20382389335506)⟩,⟨powerIntervalFromScaled (41869021699084209/125000000000000000:ℚ) (2004333709421,2009149003771), powerIntervalFromScaled (404778645619908923/1000000000000000000:ℚ) (2647358197666,2652616166048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23038317600242,23128763100148), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23459546283030,23553648961950)⟩,⟨powerIntervalFromScaled (80447644116184209/125000000000000000:ℚ) (5232939575472,5238001461969), powerIntervalFromScaled (721904608264308923/1000000000000000000:ℚ) (6194958655939,6199388968438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494)⟩,⟨powerIntervalFromScaled (199392850669715411/500000000000000000:ℚ) (2589961871479,2595190767144), powerIntervalFromScaled (233970380102813397/500000000000000000:ℚ) (3276052946550,3281515525360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20314679538658,20382389335506), powerIntervalFromScaled (144578614439/102789888000:ℚ) (20680798711808,20751468920903)⟩,⟨powerIntervalFromScaled (172846337961665411/500000000000000000:ℚ) (2099485102610,2104383273476), powerIntervalFromScaled (208384386773263397/500000000000000000:ℚ) (2763390123209,2768701228511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23459546283030,23553648961950), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23884826132389,23982657500170)⟩,⟨powerIntervalFromScaled (330089675180265411/500000000000000000:ℚ) (5432455509341,5437406632456), powerIntervalFromScaled (369943815736613397/500000000000000000:ℚ) (6423049145932,6427295619956)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367)⟩,⟨powerIntervalFromScaled (203450813213449953/500000000000000000:ℚ) (2667786853143,2673054718538), powerIntervalFromScaled (59655249031344063/125000000000000000:ℚ) (3372187584666,3377664612706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (20680798711808,20751468920903), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21050389108505,21124078912515)⟩,⟨powerIntervalFromScaled (178072558200949953/500000000000000000:ℚ) (2193427249884,2198400919458), powerIntervalFromScaled (53559075458194063/125000000000000000:ℚ) (2878173583193,2883530090744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23884826132389,23982657500170), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24314161592939,24415793586014)⟩,⟨powerIntervalFromScaled (338273929229999953/500000000000000000:ℚ) (5631530869381,5636360573937), powerIntervalFromScaled (94705508876931563/125000000000000000:ℚ) (6650834403069,6654885223747)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483)⟩,⟨powerIntervalFromScaled (82935533460770311/200000000000000000:ℚ) (2743039599350,2748341920182), powerIntervalFromScaled (486204028750382341/1000000000000000000:ℚ) (3465652468418,3471139619649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21050389108505,21124078912515), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21423454483548,21500223423086)⟩,⟨powerIntervalFromScaled (73261619169810311/200000000000000000:ℚ) (2286017885143,2291060081984), powerIntervalFromScaled (439888576810682341/1000000000000000000:ℚ) (2991561497127,2996956139617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24314161592939,24415793586014), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24747557076940,24853062055631)⟩,⟨powerIntervalFromScaled (138537068858490311/200000000000000000:ℚ) (5830023036958,5834721222577), powerIntervalFromScaled (775172440065182341/1000000000000000000:ℚ) (6878166017062,6882009969477)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178)⟩,⟨powerIntervalFromScaled (21105618620414253/50000000000000000:ℚ) (2815611440425,2820944067214), powerIntervalFromScaled (247412627451553021/500000000000000000:ℚ) (3556329765303,3561823139606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21423454483548,21500223423086), powerIntervalFromScaled (296401322689/205579776000:ℚ) (21799998564780,21879906536170)⟩,⟨powerIntervalFromScaled (18809012247664253/50000000000000000:ℚ) (2377121482608,2382225634940), powerIntervalFromScaled (225507583701153021/500000000000000000:ℚ) (3103412986495,3108838956314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24747557076940,24853062055631), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25185016964789,25294467710647)⟩,⟨powerIntervalFromScaled (35429525214624253/50000000000000000:ℚ) (6027793876486,6032350991362), powerIntervalFromScaled (396235642425003021/500000000000000000:ℚ) (7104899905117,7108526368168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236)⟩,⟨powerIntervalFromScaled (53650539950021907/125000000000000000:ℚ) (2885399204255,2890758338238), powerIntervalFromScaled (251552044462976631/500000000000000000:ℚ) (3644106900041,3649603009077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (21799998564780,21879906536170), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22180025053497,22263132306575)⟩,⟨powerIntervalFromScaled (48220027881821907/125000000000000000:ℚ) (2466608829551,2471768757762), powerIntervalFromScaled (230925441029926631/500000000000000000:ℚ) (3213593015051,3219043956018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25185016964789,25294467710647), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25626545605519,25740015318700)⟩,⟨powerIntervalFromScaled (90532757881934407/125000000000000000:ℚ) (6224709500896,6229116535311), powerIntervalFromScaled (404769591636176631/500000000000000000:ℚ) (7330896096052,7334295036081)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22767515583638,22855629153345)⟩,⟨powerIntervalFromScaled (225195256068702217/500000000000000000:ℚ) (3097098874065,3102523237829), powerIntervalFromScaled (4929666975528551/10000000000000000:ℚ) (3536718413390,3542210737409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22180025053497,22263132306575), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22371345350159,22456074947649)⟩,⟨powerIntervalFromScaled (204742557066902217/500000000000000000:ℚ) (2692714363719,2697993989341), powerIntervalFromScaled (4530112769832551/10000000000000000:ℚ) (3123617488551,3129048468859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25626545605519,25740015318700), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25848837058827,25964343835834)⟩,⟨powerIntervalFromScaled (377068584668002217/500000000000000000:ℚ) (6605646030139,6609736602997), powerIntervalFromScaled (8038381658017551/10000000000000000:ℚ) (7255157567745,7258633931776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22767515583638,22855629153345), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22946697143342,23036351985171)⟩,⟨powerIntervalFromScaled (453795770012929873/1000000000000000000:ℚ) (3131569538707,3137002437444), powerIntervalFromScaled (248364422323178971/500000000000000000:ℚ) (3576452175803,3581946459935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22371345350159,22456074947649), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22563537624856,22649904760802)⟩,⟨powerIntervalFromScaled (414178746665029873/1000000000000000000:ℚ) (2738191238531,2743491433328), powerIntervalFromScaled (229042061104728971/500000000000000000:ℚ) (3175152579227,3180595458854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25848837058827,25964343835834), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26072147317271,26189709613951)⟩,⟨powerIntervalFromScaled (761927917531829873/1000000000000000000:ℚ) (6706167504258,6710169025029), powerIntervalFromScaled (406032303762178971/500000000000000000:ℚ) (7364526804142,7367890990185)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22946697143342,23036351985171), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23126624069181,23217833261404)⟩,⟨powerIntervalFromScaled (57139335453034707/125000000000000000:ℚ) (3165283230098,3170723928244), powerIntervalFromScaled (500404399695339621/1000000000000000000:ℚ) (3615408092655,3620903658634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22563537624856,22649904760802), powerIntervalFromScaled (604876135063/411159552000:ℚ) (22756602332961,22844622244992)⟩,⟨powerIntervalFromScaled (52349841471959707/125000000000000000:ℚ) (2783191469037,2788510906875), powerIntervalFromScaled (463083298054139621/1000000000000000000:ℚ) (3226202082925,3231655518186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26072147317271,26189709613951), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26296476915868,26416113239672)⟩,⟨powerIntervalFromScaled (96207462627147207/125000000000000000:ℚ) (6806406423828,6810316904700), powerIntervalFromScaled (820232397522139621/1000000000000000000:ℚ) (7473632124643,7476881989685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23126624069181,23217833261404), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506)⟩,⟨powerIntervalFromScaled (14385846390391283/31250000000000000:ℚ) (3198228779778,3203676581549), powerIntervalFromScaled (503993177435967881/1000000000000000000:ℚ) (3653574132943,3659070346976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (22756602332961,22844622244992), powerIntervalFromScaled (607290833/411159552:ℚ) (22950539928264,23040227897461)⟩,⟨powerIntervalFromScaled (13229528464703783/31250000000000000:ℚ) (2827700910843,2833038312757), powerIntervalFromScaled (468008630031467881/1000000000000000000:ℚ) (3276751205145,3282213903944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26296476915868,26416113239672), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26521826387764,26643555297590)⟩,⟨powerIntervalFromScaled (12145818268144079/15625000000000000:ℚ) (6906347405787,6910164925154), powerIntervalFromScaled (828341370044367881/1000000000000000000:ℚ) (7582457534004,7585591004929)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23488715439734,23583072703712)⟩,⟨powerIntervalFromScaled (463492805742141371/1000000000000000000:ℚ) (3230395319568,3235849568005), powerIntervalFromScaled (507494994364388921/1000000000000000000:ℚ) (3690938560886,3696434832707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (22950539928264,23040227897461), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23145350862981,23236722213746)⟩,⟨powerIntervalFromScaled (427817126912941371/1000000000000000000:ℚ) (2871705733436,2877059867019), powerIntervalFromScaled (472859945367788921/1000000000000000000:ℚ) (3326785456554,3332256177767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26521826387764,26643555297590), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26748196264245,26872036370284)⟩,⟨powerIntervalFromScaled (784945772862941371/1000000000000000000:ℚ) (7005975286708,7009697988716), powerIntervalFromScaled (836391361021588921/1000000000000000000:ℚ) (7690987254362,7694002327512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23488715439734,23583072703712), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23670880591865,23766831645045)⟩,⟨powerIntervalFromScaled (116637920517613689/250000000000000000:ℚ) (3261772277598,3267232353602), powerIntervalFromScaled (63863708588063683/125000000000000000:ℚ) (3727489932087,3732985713984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23145350862981,23236722213746), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23341035587767,23434105687694)⟩,⟨powerIntervalFromScaled (108053806098788689/250000000000000000:ℚ) (2915192412809,2920562091595), powerIntervalFromScaled (59704634121176183/125000000000000000:ℚ) (3376290646102,3381768198945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26748196264245,26872036370284), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26975587074753,27101557038331)⟩,⟨powerIntervalFromScaled (198124941130388689/250000000000000000:ℚ) (7105275118054,7108901212149), powerIntervalFromScaled (105547776004138683/125000000000000000:ℚ) (7799205720649,7802100461380)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23670880591865,23766831645045), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23853792524980,23951350581316)⟩,⟨powerIntervalFromScaled (58690443714956747/125000000000000000:ℚ) (3292349374588,3297814695947), powerIntervalFromScaled (128559255093626091/250000000000000000:ℚ) (3763217089868,3768711875718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23341035587767,23434105687694), powerIntervalFromScaled (614534926811/411159552000:ℚ) (23537594551725,23632378811469)⟩,⟨powerIntervalFromScaled (54567381163731747/125000000000000000:ℚ) (2958147724502,2963531807327), powerIntervalFromScaled (120584960847451091/250000000000000000:ℚ) (3425252874486,3430736117878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26975587074753,27101557038331), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27203999346899,27332117880326)⟩,⟨powerIntervalFromScaled (99999274751056747/125000000000000000:ℚ) (7204232161641,7207759922113), powerIntervalFromScaled (213078437568876091/250000000000000000:ℚ) (7907097576208,7909870118446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23853792524980,23951350581316), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140)⟩,⟨powerIntervalFromScaled (29525515402941433/62500000000000000:ℚ) (3322116620313,3327586640727), powerIntervalFromScaled (129369217739153937/250000000000000000:ℚ) (3798109161842,3803602486135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (23537594551725,23632378811469), powerIntervalFromScaled (51412468729/34263296000:ℚ) (23735028202420,23831542075573)⟩,⟨powerIntervalFromScaled (27549278070097683/62500000000000000:ℚ) (3000558737007,3005956127366), powerIntervalFromScaled (121742022199978937/250000000000000000:ℚ) (3473658527985,3479146369898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27203999346899,27332117880326), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27433433606475,27563719472891)⟩,⟨powerIntervalFromScaled (50464308039935183/62500000000000000:ℚ) (7302831885283,7306259650802), powerIntervalFromScaled (215046457132928937/250000000000000000:ℚ) (8014647668571,8017296214359)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24221858136764,24322669975940)⟩,⟨powerIntervalFromScaled (237602805749291349/500000000000000000:ℚ) (3351064310314,3356538518404), powerIntervalFromScaled (520629043666767079/1000000000000000000:ℚ) (3832155556673,3837646993520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (23735028202420,23831542075573), powerIntervalFromScaled (123872864537/82231910400:ℚ) (23933336985892,24031595968850)⟩,⟨powerIntervalFromScaled (222481636370091349/500000000000000000:ℚ) (3042412805545,3047822450938), powerIntervalFromScaled (491521642957767079/1000000000000000000:ℚ) (3521494272598,3526985669395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27433433606475,27563719472891), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27663890377471,27796362390693)⟩,⟨powerIntervalFromScaled (407401906572841349/500000000000000000:ℚ) (7401059958625,7404386131778), powerIntervalFromScaled (867998285142067079/1000000000000000000:ℚ) (8121841045433,8124363864478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24221858136764,24322669975940), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24407012513993,24509471199953)⟩,⟨powerIntervalFromScaled (238957742790818809/500000000000000000:ℚ) (3379183022779,3384660941098), powerIntervalFromScaled (523693363324151681/1000000000000000000:ℚ) (3865345961003,3870835123148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (23933336985892,24031595968850), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24132521346662,24232540978502)⟩,⟨powerIntervalFromScaled (224531685247218809/500000000000000000:ℚ) (3083697566170,3089118457439), powerIntervalFromScaled (496000341179051681/1000000000000000000:ℚ) (3568747048488,3574241004257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27663890377471,27796362390693), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27895370182085,28030047206458)⟩,⟨powerIntervalFromScaled (411059354826168809/500000000000000000:ℚ) (7498902249135,7502125295956), powerIntervalFromScaled (875750963974651681/1000000000000000000:ℚ) (8228662950762,8231058379979)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24407012513993,24509471199953), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24592915069339,24697033950244)⟩,⟨powerIntervalFromScaled (480537710838849013/1000000000000000000:ℚ) (3406463615630,3411944799660), powerIntervalFromScaled (263334828161825553/500000000000000000:ℚ) (3897670336583,3903156874403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24132521346662,24232540978502), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24332581727746,24434377590101)⟩,⟨powerIntervalFromScaled (453088594105749013/1000000000000000000:ℚ) (3124400930186,3129832100841), powerIntervalFromScaled (250202010154675553/500000000000000000:ℚ) (3615404064723,3620899630602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27895370182085,28030047206458), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28127873540737,28264774490985)⟩,⟨powerIntervalFromScaled (829373477648049013/1000000000000000000:ℚ) (7596344818264,7599463267765), powerIntervalFromScaled (441721855198875553/500000000000000000:ℚ) (8335098821082,8337365264128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24592915069339,24697033950244), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708)⟩,⟨powerIntervalFromScaled (96614426164509451/200000000000000000:ℚ) (3432897223783,3438381260931), powerIntervalFromScaled (132389437651735183/250000000000000000:ℚ) (3929118917550,3934602518049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24332581727746,24434377590101), powerIntervalFromScaled (39163026031/25697472000:ℚ) (24533518570667,24637106287599)⟩,⟨powerIntervalFromScaled (91407759332649451/200000000000000000:ℚ) (3164511078855,3169951604391), powerIntervalFromScaled (126183129674010183/250000000000000000:ℚ) (3661452794270,3666949067758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28127873540737,28264774490985), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28361400972082,28500544813158)⟩,⟨powerIntervalFromScaled (167313595592469451/200000000000000000:ℚ) (7693373917753,7696386361449), powerIntervalFromScaled (222769092812985183/250000000000000000:ℚ) (8441134281882,8443270208698)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25155115264449,25264295151948)⟩,⟨powerIntervalFromScaled (117284235264806097/250000000000000000:ℚ) (3288366461006,3293831123219), powerIntervalFromScaled (551342436022323051/1000000000000000000:ℚ) (4168914869350,4174363928921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (24533518570667,24637106287599), powerIntervalFromScaled (21047927079/13705318400:ℚ) (24938023400703,25045241868075)⟩,⟨powerIntervalFromScaled (111133045797131097/250000000000000000:ℚ) (3038082411578,3043490829097), powerIntervalFromScaled (529437107635023051/1000000000000000000:ℚ) (3927803615858,3933287346758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28361400972082,28500544813158), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28831530118727,28975216836499)⟩,⟨powerIntervalFromScaled (206830105832506097/250000000000000000:ℚ) (7568728412539,7571876696524), powerIntervalFromScaled (922434604477423051/1000000000000000000:ℚ) (8881236212044,8882809473027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25155115264449,25264295151948), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25533662610499,25646283851773)⟩,⟨powerIntervalFromScaled (9468776095320879/20000000000000000:ℚ) (3332771706481,3338243311926), powerIntervalFromScaled (556828748919711177/1000000000000000000:ℚ) (4230017289651,4235454207786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (24938023400703,25045241868075), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25346039339470,25456951559608)⟩,⟨powerIntervalFromScaled (9034592367828879/20000000000000000:ℚ) (3110639802879,3116067587366), powerIntervalFromScaled (537895519703211177/1000000000000000000:ℚ) (4020360790393,4025833752925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28831530118727,28975216836499), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29305761736452,29454067789811)⟩,⟨powerIntervalFromScaled (16821605803876879/20000000000000000:ℚ) (7754429938571,7757374740649), powerIntervalFromScaled (937607142723511177/1000000000000000000:ℚ) (9096727448941,9098013244190)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25533662610499,25646283851773), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25915210922014,26031327704088)⟩,⟨powerIntervalFromScaled (7459160374724609/15625000000000000:ℚ) (3373685715939,3379162936461), powerIntervalFromScaled (561959724853733171/1000000000000000000:ℚ) (4287418635264,4292842946857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25346039339470,25456951559608), powerIntervalFromScaled (320548302059/205579776000:ℚ) (25757569866437,25872239176702)⟩,⟨powerIntervalFromScaled (14331998027483593/31250000000000000:ℚ) (3180652404248,3186096479649), powerIntervalFromScaled (546050872115133171/1000000000000000000:ℚ) (4110251208100,4115710666916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29305761736452,29454067789811), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29784099912254,29937102156679)⟩,⟨powerIntervalFromScaled (26706130518052343/31250000000000000:ℚ) (7938232792838,7940969661768), powerIntervalFromScaled (952537170112833171/1000000000000000000:ℚ) (9310378689786,9311371959085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25915210922014,26031327704088), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834)⟩,⟨powerIntervalFromScaled (7515283384440713/15625000000000000:ℚ) (3411052500303,3416534201538), powerIntervalFromScaled (566734050716203821/1000000000000000000:ℚ) (4341051557661,4346463053419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (25757569866437,25872239176702), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26172618438172,26291108509041)⟩,⟨powerIntervalFromScaled (14537938470203301/31250000000000000:ℚ) (3248039167598,3253496748704), powerIntervalFromScaled (553901932736903821/1000000000000000000:ℚ) (4197385267471,4202828834931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29784099912254,29937102156679), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30266548706093,30424324391363)⟩,⟨powerIntervalFromScaled (13560422431690713/15625000000000000:ℚ) (8120036438423,8122561391624), powerIntervalFromScaled (967223520969103821/1000000000000000000:ℚ) (9522082560493,9522778759214)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26687321296746,26810592768220)⟩,⟨powerIntervalFromScaled (2421066300897527/5000000000000000:ℚ) (3444820321035,3450305545509), powerIntervalFromScaled (571150435341735229/1000000000000000000:ℚ) (4390852766812,4396251476509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26172618438172,26291108509041), powerIntervalFromScaled (325377697933/205579776000:ℚ) (26591188488665,26713563321837)⟩,⟨powerIntervalFromScaled (2357494061528027/5000000000000000:ℚ) (3312722913044,3318191493748), powerIntervalFromScaled (561447490703435229/1000000000000000000:ℚ) (4281677060659,4287102685108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30266548706093,30424324391363), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30753112151265,30915738919208)⟩,⟨powerIntervalFromScaled (4404459195488527/5000000000000000:ℚ) (8299743023244,8302052538909), powerIntervalFromScaled (981665050440535229/1000000000000000000:ℚ) (9731734332495,9732129423867)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26687321296746,26810592768220), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27077888746925,27204819886952)⟩,⟨powerIntervalFromScaled (487090491269613659/1000000000000000000:ℚ) (3474941647644,3480429597688), powerIntervalFromScaled (14380190219718239/25000000000000000:ℚ) (4436762983690,4442149159243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (26591188488665,26713563321837), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27013283429637,27139607356169)⟩,⟨powerIntervalFromScaled (477477210461513659/1000000000000000000:ℚ) (3374630222000,3380107563363), powerIntervalFromScaled (14217158892760739/25000000000000000:ℚ) (4363044273949,4368450227816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30753112151265,30915738919208), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31243794254783,31411350137048)⟩,⟨powerIntervalFromScaled (893669576721513659/1000000000000000000:ℚ) (8477257295648,8479348304789), powerIntervalFromScaled (24896515844958239/25000000000000000:ℚ) (9939231841987,9939322289304)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27077888746925,27204819886952), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27471467936912,27602113972451)⟩,⟨powerIntervalFromScaled (489608704841990817/1000000000000000000:ℚ) (3501373123660,3506863144149), powerIntervalFromScaled (578904321654004643/1000000000000000000:ℚ) (4478726899990,4484100998359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27013283429637,27139607356169), powerIntervalFromScaled (110069031269/68526592000:ℚ) (27438906650855,27569244329315)⟩,⟨powerIntervalFromScaled (483148173113190817/1000000000000000000:ℚ) (3433691341326,3439175459474), powerIntervalFromScaled (575617357340404643/1000000000000000000:ℚ) (4441408097665,4446792965414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31243794254783,31411350137048), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31738598997736,31911162413600)⟩,⟨powerIntervalFromScaled (906199255627790817/1000000000000000000:ℚ) (8652486526071,8654356404507), powerIntervalFromScaled (1009809165768904643/1000000000000000000:ℚ) (10144258173504,10144475414742)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27471467936912,27602113972451), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (245883396845487231/500000000000000000:ℚ) (3524075540677,3529567101592), powerIntervalFromScaled (291119672210085753/500000000000000000:ℚ) (4516693144704,4522055810623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (27438906650855,27569244329315), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (244255332542637231/500000000000000000:ℚ) (3489840097538,3495329251383), powerIntervalFromScaled (291119672210085753/500000000000000000:ℚ) (4516693144704,4522055810623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31738598997736,31911162413600), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (459239949886687231/500000000000000000:ℚ) (8825340434188,8826986994476), powerIntervalFromScaled (511754779948885753/500000000000000000:ℚ) (10346840306033,10347367796018)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T8Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T8Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T8Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T8Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T8Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T8Pack4Fast.wy smallRowParametersB3T8Pack4Fast.wz smallRowParametersB3T8Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T9Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7136543273129/8000000000000:ℚ),(3217671273129/8000000000000:ℚ),(55511/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1016120634210,1027036109666), powerIntervalFromScaled (44982853/535364000:ℚ) (49912734284,51164340844)⟩,⟨powerIntervalFromScaled (2495636714087231/500000000000000000:ℚ) (4145332952,4193814283), powerIntervalFromScaled (310554062375953021/500000000000000000:ℚ) (4966639225933,4971831184471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (3978399/2141456000:ℚ) (14310612,15239415)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280853425188003021/500000000000000000:ℚ) (4284583886647,4290008847863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (12240313/401523000:ℚ) (5700798425,5903300137)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280853425188003021/500000000000000000:ℚ) (4284583886647,4290008847863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (49912734284,51164340844), powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357)⟩,⟨powerIntervalFromScaled (98418277812570311/200000000000000000:ℚ) (3527494235583,3532986009515), powerIntervalFromScaled (876956365019712221/1000000000000000000:ℚ) (8245311838033,8247687225776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (14310612,15239415), powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561)⟩,⟨powerIntervalFromScaled (94367338828490311/200000000000000000:ℚ) (3316211962539,3321681082622), powerIntervalFromScaled (871838499874112221/1000000000000000000:ℚ) (8174698508137,8177158552477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5700798425,5903300137), powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143)⟩,⟨powerIntervalFromScaled (89011619216850311/200000000000000000:ℚ) (3043365592275,3048775506592), powerIntervalFromScaled (871269851092812221/1000000000000000000:ℚ) (8166864607819,8169333988123)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357), powerIntervalFromScaled (257351689/1070728000:ℚ) (473166976962,479960998677)⟩,⟨powerIntervalFromScaled (32882570124193313/40000000000000000:ℚ) (7498172335888,7501396159121), powerIntervalFromScaled (911298602836089741/1000000000000000000:ℚ) (8724128785718,8725906725062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561), powerIntervalFromScaled (7463809213/25697472000:ℚ) (709528874838,718355419939)⟩,⟨powerIntervalFromScaled (31928992439145313/40000000000000000:ℚ) (7180829631792,7184380831430), powerIntervalFromScaled (891268808587589741/1000000000000000000:ℚ) (8443813215585,8445945819144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1089234350064,1100577834247)⟩,⟨powerIntervalFromScaled (30400102781913313/40000000000000000:ℚ) (6681280267878,6685304046933), powerIntervalFromScaled (864722423211089741/1000000000000000000:ℚ) (8076838118444,8079413979813)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (473166976962,479960998677), powerIntervalFromScaled (584166857/2141456000:ℚ) (620399446960,628511349428)⟩,⟨powerIntervalFromScaled (435492828736790123/500000000000000000:ℚ) (8162950358633,8165424399503), powerIntervalFromScaled (916311473025735819/1000000000000000000:ℚ) (8794739798562,8796426263829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (709528874838,718355419939), powerIntervalFromScaled (16410832111/51394944000:ℚ) (868980116689,878957218833)⟩,⟨powerIntervalFromScaled (422970535266540123/500000000000000000:ℚ) (7820373336935,7823244277730), powerIntervalFromScaled (892675283238135819/1000000000000000000:ℚ) (8463401092072,8465509358094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1089234350064,1100577834247), powerIntervalFromScaled (497627963/1284873600:ℚ) (1313454259204,1325972476622)⟩,⟨powerIntervalFromScaled (400619772377090123/500000000000000000:ℚ) (7220718132001,7224229312603), powerIntervalFromScaled (854704735715535819/1000000000000000000:ℚ) (7939714652086,7942449818623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (584166857/2141456000:ℚ) (620399446960,628511349428), powerIntervalFromScaled (5106487/16730125:ℚ) (789029636408,798448823714)⟩,⟨powerIntervalFromScaled (441149382656112803/500000000000000000:ℚ) (8319229838355,8321515641695), powerIntervalFromScaled (927415492855027763/1000000000000000000:ℚ) (8951796280038,8953276263036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (868980116689,878957218833), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936)⟩,⟨powerIntervalFromScaled (428229883295012803/500000000000000000:ℚ) (7963683518152,7966391091501), powerIntervalFromScaled (902557425882127763/1000000000000000000:ℚ) (8601437035356,8603371886777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1313454259204,1325972476622), powerIntervalFromScaled (674132563/1606092000:ℚ) (1560149648676,1573752774491)⟩,⟨powerIntervalFromScaled (402384185117262803/500000000000000000:ℚ) (7267498253648,7270962082456), powerIntervalFromScaled (858110011630627763/1000000000000000000:ℚ) (7986242345440,7988923850575)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (789029636408,798448823714), powerIntervalFromScaled (144618763/428291200:ℚ) (979397410533,990088683218)⟩,⟨powerIntervalFromScaled (444542026573778549/500000000000000000:ℚ) (8413415048944,8415585287385), powerIntervalFromScaled (1868075960475099/2000000000000000:ℚ) (9045887299897,9047241608772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1240040842762,1252195878528)⟩,⟨powerIntervalFromScaled (431436666808278549/500000000000000000:ℚ) (8051471112570,8054076707897), powerIntervalFromScaled (1816732483968699/2000000000000000:ℚ) (8682908105320,8684739051120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1560149648676,1573752774491), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1829575266921,1844154242154)⟩,⟨powerIntervalFromScaled (401838748626978549/500000000000000000:ℚ) (7253026714939,7256505240244), powerIntervalFromScaled (1713851958021499/2000000000000000:ℚ) (7970054569216,7972754790040)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (979397410533,990088683218), powerIntervalFromScaled (1515651109/4282912000:ℚ) (1082830783265,1094137725742)⟩,⟨powerIntervalFromScaled (225573817146767389/250000000000000000:ℚ) (8597765960518,8599705466902), powerIntervalFromScaled (18517491598784439/20000000000000000:ℚ) (8929948404967,8931457359040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1240040842762,1252195878528), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1343822322036,1356485075084)⟩,⟨powerIntervalFromScaled (219015133413217389/250000000000000000:ℚ) (8232937672338,8235327960551), powerIntervalFromScaled (17996204734326439/20000000000000000:ℚ) (8562992121956,8564975605883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1829575266921,1844154242154), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1972886965965,1987907254326)⟩,⟨powerIntervalFromScaled (203229578932167389/250000000000000000:ℚ) (7375906629453,7379259003664), powerIntervalFromScaled (16817135886008439/20000000000000000:ℚ) (7751402191376,7754350364719)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515651109/4282912000:ℚ) (1082830783265,1094137725742), powerIntervalFromScaled (396278647/1070728000:ℚ) (1191812771618,1203718180384)⟩,⟨powerIntervalFromScaled (902278479603167501/1000000000000000000:ℚ) (8597530875913,8599470680307), powerIntervalFromScaled (925829995429539759/1000000000000000000:ℚ) (8929316516238,8930826307034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1343822322036,1356485075084), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284)⟩,⟨powerIntervalFromScaled (876129253713167501/1000000000000000000:ℚ) (8233886695855,8236275842274), powerIntervalFromScaled (899730841552439759/1000000000000000000:ℚ) (8561881862699,8563866747277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1972886965965,1987907254326), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2121969429476,2137397030746)⟩,⟨powerIntervalFromScaled (808910594566967501/1000000000000000000:ℚ) (7322532918452,7325940465309), powerIntervalFromScaled (836824377159539759/1000000000000000000:ℚ) (7696839117246,7699847741268)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1191812771618,1203718180384), powerIntervalFromScaled (862020773/2141456000:ℚ) (1426561019664,1439601422528)⟩,⟨powerIntervalFromScaled (889058136009210653/1000000000000000000:ℚ) (8413054654321,8415225337973), powerIntervalFromScaled (466910626619024833/500000000000000000:ℚ) (9042803112682,9044161564213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626)⟩,⟨powerIntervalFromScaled (863413003499410653/1000000000000000000:ℚ) (8058872018041,8061468950686), powerIntervalFromScaled (453898352167074833/500000000000000000:ℚ) (8674909257022,8676750454933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2121969429476,2137397030746), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2437556154352,2453687934640)⟩,⟨powerIntervalFromScaled (787649484798010653/1000000000000000000:ℚ) (7041465196481,7045153610194), powerIntervalFromScaled (420402793726124833/500000000000000000:ℚ) (7750708534326,7753657479778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1426561019664,1439601422528), powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438)⟩,⟨powerIntervalFromScaled (220562693024289921/250000000000000000:ℚ) (8318564861569,8320851475202), powerIntervalFromScaled (926986688392334721/1000000000000000000:ℚ) (8945714751753,8947202807071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681)⟩,⟨powerIntervalFromScaled (214390198768214921/250000000000000000:ℚ) (7978732299210,7981422493265), powerIntervalFromScaled (901444452730734721/1000000000000000000:ℚ) (8585855156166,8587809749482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2437556154352,2453687934640), powerIntervalFromScaled (882523/1606092:ℚ) (2776546898165,2793222021536)⟩,⟨powerIntervalFromScaled (193181718671839921/250000000000000000:ℚ) (6846302301720,6850175933579), powerIntervalFromScaled (825887174923534721/1000000000000000000:ℚ) (7549468306450,7552637308548)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438), powerIntervalFromScaled (107041121/214145600:ℚ) (2267361642924,2283139146310)⟩,⟨powerIntervalFromScaled (210129641719398941/250000000000000000:ℚ) (7746820869855,7749774140948), powerIntervalFromScaled (37117468242680621/40000000000000000:ℚ) (8959190175039,8960660335449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217)⟩,⟨powerIntervalFromScaled (204780562396723941/250000000000000000:ℚ) (7458772687762,7462038263091), powerIntervalFromScaled (36133137492300621/40000000000000000:ℚ) (8612236663084,8614157806919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2776546898165,2793222021536), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3525531814727,3542749218156)⟩,⟨powerIntervalFromScaled (178639389923248941/250000000000000000:ℚ) (6102532354243,6107033619997), powerIntervalFromScaled (32746907273852621/40000000000000000:ℚ) (7452757868779,7456029790787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2267361642924,2283139146310), powerIntervalFromScaled (151167271/267682000:ℚ) (2943978360554,2960848781646)⟩,⟨powerIntervalFromScaled (199928267913713359/250000000000000000:ℚ) (7200512261109,7204043754893), powerIntervalFromScaled (221946024260552397/250000000000000000:ℚ) (8395344398233,8397536931724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131)⟩,⟨powerIntervalFromScaled (195874829551588359/250000000000000000:ℚ) (6987012134116,6990753047394), powerIntervalFromScaled (216607830745602397/250000000000000000:ℚ) (8100304565406,8102852814765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3525531814727,3542749218156), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4370413474921,4387350467373)⟩,⟨powerIntervalFromScaled (164265725770538359/250000000000000000:ℚ) (5394813149776,5399786019665), powerIntervalFromScaled (190491769965477397/250000000000000000:ℚ) (6706674027069,6710675093390)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2943978360554,2960848781646), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (416646081972412769/500000000000000000:ℚ) (7649145651796,7652206643297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (408546530665162769/500000000000000000:ℚ) (7431636240496,7434930392108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4370413474921,4387350467373), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (345324326254062769/500000000000000000:ℚ) (5804850655491,5809566085588)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37080867374218687/40000000000000000:ℚ) (8946211033247,8947698430057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37080867374218687/40000000000000000:ℚ) (8946211033247,8947698430057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30000000758678687/40000000000000000:ℚ) (6552463277553,6556600044314)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (89889427/66920500:ℚ) (18748144677826,18803547461366)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (496814677071912221/1000000000000000000:ℚ) (3577360345019,3582854666221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16684381069847,16724525688810)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288912499816312221/1000000000000000000:ℚ) (1612890877531,1617290302656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22316968235669,22401235939030)⟩,⟨powerIntervalFromScaled (71926331995201073/250000000000000000:ℚ) (1602997467951,1607384672265), powerIntervalFromScaled (856583524838312221/1000000000000000000:ℚ) (7965374584490,7968080207001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (89889427/66920500:ℚ) (18748144677826,18803547461366), powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277)⟩,⟨powerIntervalFromScaled (27216730556230311/200000000000000000:ℚ) (533509415997,535848953918), powerIntervalFromScaled (46900405512639149/62500000000000000:ℚ) (6557682321792,6561814583762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16684381069847,16724525688810), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29630270239382899/62500000000000000:ℚ) (3339451368172,3344923941323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22316968235669,22401235939030), powerIntervalFromScaled (79676453/50190375:ℚ) (26761555001310,26885519979533)⟩,⟨powerIntervalFromScaled (98593201713090311/200000000000000000:ℚ) (3536711149675,3542203473276), powerIntervalFromScaled (71775651432989149/62500000000000000:ℚ) (12251235675077,12254955494262)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277), powerIntervalFromScaled (1646621269/1070728000:ℚ) (25010824849855,25118700082811)⟩,⟨powerIntervalFromScaled (3354522925964227/7812500000000000:ℚ) (2887124364278,2892484121338), powerIntervalFromScaled (387447261033203021/500000000000000000:ℚ) (6874542592833,6878389931399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21897766654702,21978494719320)⟩,⟨powerIntervalFromScaled (1213519897032977/7812500000000000:ℚ) (647985460565,650638145125), powerIntervalFromScaled (230436992858653021/500000000000000000:ℚ) (3203609429479,3209058343130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26761555001310,26885519979533), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29144914961860,29291650152525)⟩,⟨powerIntervalFromScaled (3218125694161801/3906250000000000:ℚ) (7521987797861,7525186233853), powerIntervalFromScaled (596094764518903021/500000000000000000:ℚ) (12942574644777,12947567041185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (1646621269/1070728000:ℚ) (25010824849855,25118700082811), powerIntervalFromScaled (429021187/267682000:ℚ) (27311835475014,27440971536610)⟩,⟨powerIntervalFromScaled (104972621774829451/200000000000000000:ℚ) (3878039858893,3883528038389), powerIntervalFromScaled (893284877654188921/1000000000000000000:ℚ) (8471895375179,8473993066206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21897766654702,21978494719320), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111)⟩,⟨powerIntervalFromScaled (42711457871769451/200000000000000000:ℚ) (1034504604179,1038014384016), powerIntervalFromScaled (539217581404288921/1000000000000000000:ℚ) (4034889731017,4040360712477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29144914961860,29291650152525), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31636408376242,31807934583958)⟩,⟨powerIntervalFromScaled (187654424014929451/200000000000000000:ℚ) (9106209627998,9107482597849), powerIntervalFromScaled (1329981182388988921/1000000000000000000:ℚ) (15195577977222,15205087431826)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27311835475014,27440971536610), powerIntervalFromScaled (1785548227/1070728000:ℚ) (29720551586078,29872927819995)⟩,⟨powerIntervalFromScaled (9697509248503213/15625000000000000:ℚ) (4961146404128,4966340825137), powerIntervalFromScaled (1012205702827023051/1000000000000000000:ℚ) (10179602658410,10179873595819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369)⟩,⟨powerIntervalFromScaled (8430488257709551/31250000000000000:ℚ) (1458370350902,1462568178862), powerIntervalFromScaled (615727040764423051/1000000000000000000:ℚ) (4903537038878,4908756737912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31636408376242,31807934583958), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34236578079803,34434968903959)⟩,⟨powerIntervalFromScaled (16454654406671963/15625000000000000:ℚ) (10788675986034,10789900584794), powerIntervalFromScaled (1468409811223423051/1000000000000000000:ℚ) (17571680383730,17586496615519)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (29720551586078,29872927819995), powerIntervalFromScaled (3640559933/2141456000:ℚ) (30965474049578,31130229562381)⟩,⟨powerIntervalFromScaled (790413520202813659/1000000000000000000:ℚ) (7077806103745,7081459130529), powerIntervalFromScaled (1003114114757835229/1000000000000000000:ℚ) (10045726313483,10045794838434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26819958630363,26944469913450)⟩,⟨powerIntervalFromScaled (397672924418013659/1000000000000000000:ℚ) (2579348779494,2584572092455), powerIntervalFromScaled (584538149864735229/1000000000000000000:ℚ) (4542922525030,4548277014280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34236578079803,34434968903959), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35577581340019,35790198160408)⟩,⟨powerIntervalFromScaled (1242016169575313659/1000000000000000000:ℚ) (13743962011067,13750498625715), powerIntervalFromScaled (1469110974560535229/1000000000000000000:ℚ) (17583992977100,17598838022135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/2141456000:ℚ) (30965474049578,31130229562381), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (420583702478787231/500000000000000000:ℚ) (7755610203429,7758553690856), powerIntervalFromScaled (1060210933394104643/1000000000000000000:ℚ) (10895767546274,10897165232450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26819958630363,26944469913450), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (213307931518037231/500000000000000000:ℚ) (2859864459527,2865214190464), powerIntervalFromScaled (618940717916504643/1000000000000000000:ℚ) (4941191764877,4946395055246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35577581340019,35790198160408), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (651189067000837231/500000000000000000:ℚ) (14735082154897,14743625040519), powerIntervalFromScaled (1536025893118604643/1000000000000000000:ℚ) (18771572569683,18789256139793)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T9Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T9Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1016120634210,1027036109666), powerIntervalFromScaled (221487453/428291200:ℚ) (2438514557529,2454648171503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (208396225182153021/500000000000000000:ℚ) (2763620819646,2768932023243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (461763727/1070728000:ℚ) (1653274630304,1667237979632)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2438514557529,2454648171503), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3398951199151,3416134065561)⟩,⟨powerIntervalFromScaled (35007155688490311/200000000000000000:ℚ) (772302274876,775260718064), powerIntervalFromScaled (29461685576351649/62500000000000000:ℚ) (3311568252856,3317036653849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2167528402938,2183070521725)⟩,⟨powerIntervalFromScaled (59668426565210311/200000000000000000:ℚ) (1690836917807,1695329496548), powerIntervalFromScaled (35781892223270399/62500000000000000:ℚ) (4406223462909,4411618055599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1653274630304,1667237979632), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2594910946331,2611320652934)⟩,⟨powerIntervalFromScaled (51103423941030311/200000000000000000:ℚ) (1346521933538,1350558693345), powerIntervalFromScaled (34369435121507899/62500000000000000:ℚ) (4153018976151,4158470976008)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3398951199151,3416134065561), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3943186626563,3960371222368)⟩,⟨powerIntervalFromScaled (79314550655576073/250000000000000000:ℚ) (1850693031697,1855360106934), powerIntervalFromScaled (229300430353657383/500000000000000000:ℚ) (3180417233735,3185861258296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2167528402938,2183070521725), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2599757866747,2616175410758)⟩,⟨powerIntervalFromScaled (112919445945826073/250000000000000000:ℚ) (3110115304666,3115542958294), powerIntervalFromScaled (290871570164307383/500000000000000000:ℚ) (4511037824395,4516402223540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2594910946331,2611320652934), powerIntervalFromScaled (499341369/856582400:ℚ) (3150973695664,3168024223767)⟩,⟨powerIntervalFromScaled (99123225620601073/250000000000000000:ℚ) (2568109561643,2573326891423), powerIntervalFromScaled (269502442994657383/500000000000000000:ℚ) (4032551161574,4038022467187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3943186626563,3960371222368), powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172)⟩,⟨powerIntervalFromScaled (21365655468828707/62500000000000000:ℚ) (2065284858801,2070153998804), powerIntervalFromScaled (477521268279012221/1000000000000000000:ℚ) (3375087805825,3380565205590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2599757866747,2616175410758), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156)⟩,⟨powerIntervalFromScaled (30468153600178707/62500000000000000:ℚ) (3479135467071,3484623765605), powerIntervalFromScaled (611864144260612221/1000000000000000000:ℚ) (4858397380370,4863636180764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3150973695664,3168024223767), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922)⟩,⟨powerIntervalFromScaled (26149237745391207/62500000000000000:ℚ) (2779179403893,2784497170473), powerIntervalFromScaled (556742561368912221/1000000000000000000:ℚ) (4229055203449,4234492323015)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4840748229544,4857187478988)⟩,⟨powerIntervalFromScaled (15373664202949313/40000000000000000:ℚ) (2453290869147,2458442808040), powerIntervalFromScaled (225888850223562207/500000000000000000:ℚ) (3111126355448,3116554261208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3327150959102,3344304491540)⟩,⟨powerIntervalFromScaled (21425196152741313/40000000000000000:ℚ) (3995501531183,4000977701426), powerIntervalFromScaled (298718762128312207/500000000000000000:ℚ) (4691000720752,4696304846068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4093703101553,4110823991100)⟩,⟨powerIntervalFromScaled (18359118154501313/40000000000000000:ℚ) (3184260906653,3189705758898), powerIntervalFromScaled (264179134085612207/500000000000000000:ℚ) (3916047899910,3921532767057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4840748229544,4857187478988), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5161787142354,5177762754372)⟩,⟨powerIntervalFromScaled (385373239118803277/1000000000000000000:ℚ) (2462973546695,2468131304817), powerIntervalFromScaled (451357906668489741/1000000000000000000:ℚ) (3106879193357,3112306036680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3327150959102,3344304491540), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364)⟩,⟨powerIntervalFromScaled (542334299019603277/1000000000000000000:ℚ) (4069207423482,4074673416032), powerIntervalFromScaled (602717633712689741/1000000000000000000:ℚ) (4752049829709,4757331147485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4093703101553,4110823991100), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4437251688599,4454131791531)⟩,⟨powerIntervalFromScaled (457736335402903277/1000000000000000000:ℚ) (3171610813914,3177052915961), powerIntervalFromScaled (526062419467589741/1000000000000000000:ℚ) (3891068388857,3896555495300)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5161787142354,5177762754372), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5493829835191,5509227922661)⟩,⟨powerIntervalFromScaled (191457000075140123/500000000000000000:ℚ) (2439911817638,2445055621819), powerIntervalFromScaled (447449456486535819/1000000000000000000:ℚ) (3067425507922,3072842065888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794)⟩,⟨powerIntervalFromScaled (272785783718490123/500000000000000000:ℚ) (4104950643231,4110410980373), powerIntervalFromScaled (604535642661135819/1000000000000000000:ℚ) (4773128105111,4778401275591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4437251688599,4454131791531), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4795584799706,4812081447958)⟩,⟨powerIntervalFromScaled (226314323810290123/500000000000000000:ℚ) (3119741292529,3125171326752), powerIntervalFromScaled (519903001862035819/1000000000000000000:ℚ) (3824305028593,3829796940856)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5493829835191,5509227922661), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5663991697678,5679057171261)⟩,⟨powerIntervalFromScaled (197118965278762803/500000000000000000:ℚ) (2546675561562,2551881277043), powerIntervalFromScaled (427453234199400487/1000000000000000000:ℚ) (2868117066724,2873469873738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4006751039057,4023911946723)⟩,⟨powerIntervalFromScaled (279876226505662803/500000000000000000:ℚ) (4262695111753,4268124994688), powerIntervalFromScaled (590291697946900487/1000000000000000000:ℚ) (4608782795737,4614115760517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4795584799706,4812081447958), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4980319179755,4996568697777)⟩,⟨powerIntervalFromScaled (231243388952962803/500000000000000000:ℚ) (3220097008987,3225549245765), powerIntervalFromScaled (497277737747900487/1000000000000000000:ℚ) (3582261132852,3587755648152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5663991697678,5679057171261), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5836921284076,5851624309092)⟩,⟨powerIntervalFromScaled (97562266137583271/250000000000000000:ℚ) (2508901401134,2514085990836), powerIntervalFromScaled (423056267783227763/1000000000000000000:ℚ) (2824868243991,2830204533989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4006751039057,4023911946723), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531)⟩,⟨powerIntervalFromScaled (139656559851608271/250000000000000000:ℚ) (4250098071083,4255530710477), powerIntervalFromScaled (588780333645327763/1000000000000000000:ℚ) (4591453047996,4596791813486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4980319179755,4996568697777), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5168777754393,5184742212606)⟩,⟨powerIntervalFromScaled (114234318549733271/250000000000000000:ℚ) (3163478180012,3168918474210), powerIntervalFromScaled (491423519575527763/1000000000000000000:ℚ) (3520461270434,3525952600761)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5836921284076,5851624309092), powerIntervalFromScaled (5402789353/6852659200:ℚ) (6012624045387,6026934342887)⟩,⟨powerIntervalFromScaled (192699743590328549/500000000000000000:ℚ) (2463220063831,2468377969365), powerIntervalFromScaled (16711882328310557/40000000000000000:ℚ) (2773414940595,2778730290796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4297486231157,4314479848409)⟩,⟨powerIntervalFromScaled (278322468314228549/500000000000000000:ℚ) (4227965531728,4233402879044), powerIntervalFromScaled (23456516941130557/40000000000000000:ℚ) (4564349591254,4569697233100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5168777754393,5184742212606), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5360969584316,5376610319542)⟩,⟨powerIntervalFromScaled (225215944757578549/500000000000000000:ℚ) (3097516995951,3102941466663), powerIntervalFromScaled (19384456447042557/40000000000000000:ℚ) (3448983511155,3454469135684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (6012624045387,6026934342887), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6191105367577,6204992218952)⟩,⟨powerIntervalFromScaled (189845904190585329/500000000000000000:ℚ) (2409800553062,2414925647218), powerIntervalFromScaled (823357078679299/2000000000000000:ℚ) (2713936297629,2719225663516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4297486231157,4314479848409), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150)⟩,⟨powerIntervalFromScaled (276905540830685329/500000000000000000:ℚ) (4196373632024,4201817399586), powerIntervalFromScaled (1166384641525299/2000000000000000:ℚ) (4527560720345,4532920025945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5360969584316,5376610319542), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5556903597109,5572181221936)⟩,⟨powerIntervalFromScaled (221486454041385329/500000000000000000:ℚ) (3022435599936,3027839503918), powerIntervalFromScaled (953687970893499/2000000000000000:ℚ) (3368055746873,3373532238895)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6191105367577,6204992218952), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6372370573232,6385802824714)⟩,⟨powerIntervalFromScaled (93282189672467389/250000000000000000:ℚ) (2348839972574,2353925459758), powerIntervalFromScaled (8094075684696439/20000000000000000:ℚ) (2646638750592,2651896366143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4599094054384,4615817070579)⟩,⟨powerIntervalFromScaled (137531833525842389/250000000000000000:ℚ) (4155420449437,4160872010905), powerIntervalFromScaled (11582430398966439/20000000000000000:ℚ) (4481196389463,4486569758778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5556903597109,5572181221936), powerIntervalFromScaled (2647017413/3426329600:ℚ) (5756588591407,5771463003282)⟩,⟨powerIntervalFromScaled (108640685208267389/250000000000000000:ℚ) (2938489057124,2943866664314), powerIntervalFromScaled (9362479225632439/20000000000000000:ℚ) (3277937865576,3283400767781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6372370573232,6385802824714), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6556424923147,6569370990206)⟩,⟨powerIntervalFromScaled (365713198620967501/1000000000000000000:ℚ) (2280564399912,2285602718124), powerIntervalFromScaled (396876016432839759/1000000000000000000:ℚ) (2571756843362,2576976122804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4599094054384,4615817070579), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879)⟩,⟨powerIntervalFromScaled (545596485453667501/1000000000000000000:ℚ) (4105226154314,4110686446054), powerIntervalFromScaled (574203668317639759/1000000000000000000:ℚ) (4425388379905,4430777727247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2647017413/3426329600:ℚ) (5756588591407,5771463003282), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5960033240853,5974463630914)⟩,⟨powerIntervalFromScaled (425203934550167501/1000000000000000000:ℚ) (2845966592506,2851311062716), powerIntervalFromScaled (458454214615339759/1000000000000000000:ℚ) (3178922885352,3184366586252)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6556424923147,6569370990206), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6932921799119,6944799042068)⟩,⟨powerIntervalFromScaled (338538374055210653/1000000000000000000:ℚ) (2035947357255,2040790920321), powerIntervalFromScaled (198680019042574833/500000000000000000:ℚ) (2576367139907,2581588872739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844)⟩,⟨powerIntervalFromScaled (524207044677610653/1000000000000000000:ℚ) (3870918714141,3876407452544), powerIntervalFromScaled (288801746887174833/500000000000000000:ℚ) (4463945923440,4469324342995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5960033240853,5974463630914), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6378235597320,6391652734622)⟩,⟨powerIntervalFromScaled (393853004799810653/1000000000000000000:ℚ) (2543022496946,2548226206151), powerIntervalFromScaled (228499603157274833/500000000000000000:ℚ) (3164108270210,3169548705589)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6932921799119,6944799042068), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7320636902825,7331313919921)⟩,⟨powerIntervalFromScaled (79729421212214921/250000000000000000:ℚ) (1864935698205,1869617291839), powerIntervalFromScaled (376350610446834721/1000000000000000000:ℚ) (2378703633592,2383808815205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687)⟩,⟨powerIntervalFromScaled (127598148243064921/250000000000000000:ℚ) (3721947657495,3727443548225), powerIntervalFromScaled (562443049448734721/1000000000000000000:ℚ) (4292838419399,4298261481186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6378235597320,6391652734622), powerIntervalFromScaled (536919011/642436800:ℚ) (6811577695200,6823810078780)⟩,⟨powerIntervalFromScaled (92417017240739921/250000000000000000:ℚ) (2316897099497,2321960893003), powerIntervalFromScaled (431819230626734721/1000000000000000000:ℚ) (2911268432479,2916636748541)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7320636902825,7331313919921), powerIntervalFromScaled (814772927/856582400:ℚ) (8984467217880,8988964265730)⟩,⟨powerIntervalFromScaled (42484013733898941/250000000000000000:ℚ) (739464342765,742345147295), powerIntervalFromScaled (95614142763027397/250000000000000000:ℚ) (2435629887492,2440771065057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311)⟩,⟨powerIntervalFromScaled (96208748719373941/250000000000000000:ℚ) (2457920190936,2463074919132), powerIntervalFromScaled (143605175204327397/250000000000000000:ℚ) (4427846558676,4433235224251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6811577695200,6823810078780), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8697623960916,8703296954173)⟩,⟨powerIntervalFromScaled (49625696522823941/250000000000000000:ℚ) (929136599353,932438423064), powerIntervalFromScaled (108340622953652397/250000000000000000:ℚ) (2926570439683,2931944025283)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8984467217880,8988964265730), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (15579523780468081/500000000000000000:ℚ) (61142993448,61610047725), powerIntervalFromScaled (114621639106112769/500000000000000000:ℚ) (1148064744080,1151780688758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (222455532463162769/500000000000000000:ℚ) (3041888261145,3047297758295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8697623960916,8703296954173), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (15579523780468081/500000000000000000:ℚ) (61142993448,61610047725), powerIntervalFromScaled (128963801954312769/500000000000000000:ℚ) (1365229682656,1369294320064)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15051159005506,15080078612308)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (950794653077/2500000000000:ℚ) (2415641639274,2420770406588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15818737575209,15852833574629)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4575933574629/10000000000000:ℚ) (3170155132207,3175596912953)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15051159005506,15080078612308), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17441374586583,17486983136184)⟩,⟨powerIntervalFromScaled (118914411009978549/500000000000000000:ℚ) (1211799892330,1215624070036), powerIntervalFromScaled (562961103977134721/1000000000000000000:ℚ) (4298650077704,4304071787972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117), powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249457519365334721/1000000000000000000:ℚ) (1299859496103,1303825015713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15818737575209,15852833574629), powerIntervalFromScaled (574496653/428291200:ℚ) (18692956232881,18747936446933)⟩,⟨powerIntervalFromScaled (157293339495128549/500000000000000000:ℚ) (1827837849463,1832481284176), powerIntervalFromScaled (689056435052034721/1000000000000000000:ℚ) (5785195983096,5789924764547)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17441374586583,17486983136184), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18706745252384,18761830974704)⟩,⟨powerIntervalFromScaled (211297125537340123/500000000000000000:ℚ) (2820336022694,2825670524819), powerIntervalFromScaled (610258535021427763/1000000000000000000:ℚ) (4839674403798,4844920943727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15469800595433,15501521083520)⟩,⟨powerIntervalFromScaled (55615248682390123/500000000000000000:ℚ) (396681240610,398597071012), powerIntervalFromScaled (284227545903027763/1000000000000000000:ℚ) (1574604206010,1578955828789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18692956232881,18747936446933), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20225794533088,20292790302203)⟩,⟨powerIntervalFromScaled (273876207852240123/500000000000000000:ℚ) (4129085984084,4134542239445), powerIntervalFromScaled (763354467771327763/1000000000000000000:ℚ) (6724626288127,6728611210989)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18706745252384,18761830974704), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19357085200880,19417201081019)⟩,⟨powerIntervalFromScaled (518444039794403277/1000000000000000000:ℚ) (3808545159278,3814037953261), powerIntervalFromScaled (621772837724789741/1000000000000000000:ℚ) (4974451965772,4979640406189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15469800595433,15501521083520), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16058282277645,16094030173999)⟩,⟨powerIntervalFromScaled (194749574099303277/1000000000000000000:ℚ) (903436050140,906684512123), powerIntervalFromScaled (289455747022789741/1000000000000000000:ℚ) (1617349415569,1621754318409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20225794533088,20292790302203), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21016282471752,21089692326015)⟩,⟨powerIntervalFromScaled (670348967864803277/1000000000000000000:ℚ) (5555870226031,5560747334441), powerIntervalFromScaled (789021962224389741/1000000000000000000:ℚ) (7059502746133,7063173630673)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19357085200880,19417201081019), powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426)⟩,⟨powerIntervalFromScaled (22015554922421313/40000000000000000:ℚ) (4158323812389,4163774841082), powerIntervalFromScaled (328960765251762207/500000000000000000:ℚ) (5405175830490,5410142752619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16058282277645,16094030173999), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (8820343229481313/40000000000000000:ℚ) (1084362654944,1087965132566), powerIntervalFromScaled (159651845691712207/500000000000000000:ℚ) (1868253634165,1872938586578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21016282471752,21089692326015), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919)⟩,⟨powerIntervalFromScaled (28652344005909313/40000000000000000:ℚ) (6124520237889,6129004812251), powerIntervalFromScaled (419880510226412207/500000000000000000:ℚ) (7736562974087,7739527644740)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20693197303047,20763968306325)⟩,⟨powerIntervalFromScaled (581091838724277249/1000000000000000000:ℚ) (4503618268595,4508984925614), powerIntervalFromScaled (692856761567812221/1000000000000000000:ℚ) (5832143246675,5836839972418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17270278274805,17314638026071)⟩,⟨powerIntervalFromScaled (245012337119277249/1000000000000000000:ℚ) (1265965101297,1269877308306), powerIntervalFromScaled (347923733542412221/1000000000000000000:ℚ) (2119426465986,2124341178995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919), powerIntervalFromScaled (443741869/302323200:ℚ) (22645584054342,22732652616275)⟩,⟨powerIntervalFromScaled (761455721907777249/1000000000000000000:ℚ) (6700061121679,6704068116561), powerIntervalFromScaled (889725192562812221/1000000000000000000:ℚ) (8422332078477,8424491294010)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20693197303047,20763968306325), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21034624633514,21108185009035)⟩,⟨powerIntervalFromScaled (314909405690439559/500000000000000000:ℚ) (5069331179004,5074475441808), powerIntervalFromScaled (345917945266448657/500000000000000000:ℚ) (5819520029257,5824225429772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17270278274805,17314638026071), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17580594709595,17627225260259)⟩,⟨powerIntervalFromScaled (143763454278339559/500000000000000000:ℚ) (1601536877135,1605922269539), powerIntervalFromScaled (171869957827648657/500000000000000000:ℚ) (2082080687149,2086964189167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22645584054342,22732652616275), powerIntervalFromScaled (76085769667/51394944000:ℚ) (23063004161404,23153662994567)⟩,⟨powerIntervalFromScaled (412528743255189559/500000000000000000:ℚ) (7538326054956,7541507009336), powerIntervalFromScaled (448191844543048657/500000000000000000:ℚ) (8515117267801,8517160953102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21034624633514,21108185009035), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21379017637315,21455418188618)⟩,⟨powerIntervalFromScaled (40292432516866207/62500000000000000:ℚ) (5246061310036,5251116255928), powerIntervalFromScaled (11061205008074043/15625000000000000:ℚ) (6019378112673,6023941430036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17580594709595,17627225260259), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012)⟩,⟨powerIntervalFromScaled (18704745492372457/62500000000000000:ℚ) (1698619473359,1703121053989), powerIntervalFromScaled (348295569586073/976562500000000:ℚ) (2198040328937,2203017548921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (23063004161404,23153662994567), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23484471222063,23578791432326)⟩,⟨powerIntervalFromScaled (52969804566178707/62500000000000000:ℚ) (7841789600511,7844636374850), powerIntervalFromScaled (14378975701367793/15625000000000000:ℚ) (8850407900737,8852021653714)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21379017637315,21455418188618), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21726379255444,21805671066679)⟩,⟨powerIntervalFromScaled (659220702007135683/1000000000000000000:ℚ) (5420867463459,5425825322817), powerIntervalFromScaled (361841543645157383/500000000000000000:ℚ) (6217398666363,6221811440724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18210030891085,18261346555921)⟩,⟨powerIntervalFromScaled (310703390989735683/1000000000000000000:ℚ) (1794778170409,1799386652310), powerIntervalFromScaled (184625318107257383/500000000000000000:ℚ) (2313053563963,2318114703003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23484471222063,23578791432326), powerIntervalFromScaled (77385073541/51394944000:ℚ) (23909989711865,24008042834262)⟩,⟨powerIntervalFromScaled (869766060481935683/1000000000000000000:ℚ) (8146159441423,8148653442907), powerIntervalFromScaled (471960132024307383/500000000000000000:ℚ) (9186875890286,9188039158874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21726379255444,21805671066679), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22076712409524,22158946843845)⟩,⟨powerIntervalFromScaled (67344225637550681/100000000000000000:ℚ) (5593584530449,5598438200484), powerIntervalFromScaled (739131671511864557/1000000000000000000:ℚ) (6413407863329,6417662355765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18210030891085,18261346555921), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073)⟩,⟨powerIntervalFromScaled (32180741993960681/100000000000000000:ℚ) (1889820221281,1894526791806), powerIntervalFromScaled (381525738934664557/1000000000000000000:ℚ) (2426923921579,2432059724048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (23909989711865,24008042834262), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24339564073510,24441422069504)⟩,⟨powerIntervalFromScaled (89180330201760681/100000000000000000:ℚ) (8451255360835,8453378725653), powerIntervalFromScaled (967379194077764557/1000000000000000000:ℚ) (9524334723565,9525027723966)⟩⟩])

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (77/128:ℚ) (3370239907409,3387411903071)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22076712409524,22158946843845), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22252994220325,22336719314125)⟩,⟨powerIntervalFromScaled (697986188054986401/1000000000000000000:ℚ) (5895701415024,5900353845596), powerIntervalFromScaled (736407870786209283/1000000000000000000:ℚ) (6378707740148,6382990912628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18689823326320,18744779575285)⟩,⟨powerIntervalFromScaled (343230641344886401/1000000000000000000:ℚ) (2077549281041,2082428928290), powerIntervalFromScaled (377213896902209283/1000000000000000000:ℚ) (2386725973598,2391836350033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24339564073510,24441422069504), powerIntervalFromScaled (156719102893/102789888000:ℚ) (24555873585763,24659661136625)⟩,⟨powerIntervalFromScaled (924271354453586401/1000000000000000000:ℚ) (8907235142909,8908774131095), powerIntervalFromScaled (968702053036209283/1000000000000000000:ℚ) (9543479730910,9544145511259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3370239907409,3387411903071), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22252994220325,22336719314125), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22430020002082,22515248700061)⟩,⟨powerIntervalFromScaled (704969913315098723/1000000000000000000:ℚ) (5982588970166,5987179195016), powerIntervalFromScaled (743776285887494479/1000000000000000000:ℚ) (6472716902171,6476921727423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18689823326320,18744779575285), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18851225799852,18907419916425)⟩,⟨powerIntervalFromScaled (348652823914598723/1000000000000000000:ℚ) (2125956176063,2130876244666), powerIntervalFromScaled (382993407523894479/1000000000000000000:ℚ) (2440655383755,2445799642908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156719102893/102789888000:ℚ) (24555873585763,24659661136625), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24773198717366,24878933972152)⟩,⟨powerIntervalFromScaled (935257849858898723/1000000000000000000:ℚ) (9063253223269,9064584177119), powerIntervalFromScaled (980144813096594479/1000000000000000000:ℚ) (9709595990332,9710023197881)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (79/128:ℚ) (3560349565092,3577572710393)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22430020002082,22515248700061), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22607790114673,22694535395962)⟩,⟨powerIntervalFromScaled (711872703229891783/1000000000000000000:ℚ) (6068867619086,6073394211191), powerIntervalFromScaled (5867687889885009/7812500000000000:ℚ) (6566128190964,6570253149802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18851225799852,18907419916425), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19013364749428,19070808964529)⟩,⟨powerIntervalFromScaled (353993283006891783/1000000000000000000:ℚ) (2173980252530,2178938795205), powerIntervalFromScaled (12146606461311911/31250000000000000:ℚ) (2494199580715,2499375719226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24773198717366,24878933972152), powerIntervalFromScaled (158018406767/102789888000:ℚ) (24991540014647,25099241174965)⟩,⟨powerIntervalFromScaled (946190574758291783/1000000000000000000:ℚ) (9219364236211,9220483023781), powerIntervalFromScaled (30985457118924411/31250000000000000:ℚ) (9875850317195,9876034511410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3560349565092,3577572710393), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22607790114673,22694535395962), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22786304916811,22874579794879)⟩,⟨powerIntervalFromScaled (179673584081601073/250000000000000000:ℚ) (6154518650321,6158980262509), powerIntervalFromScaled (189567729845510063/250000000000000000:ℚ) (6658922055242,6662965712810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19013364749428,19070808964529), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166)⟩,⟨powerIntervalFromScaled (89812949950476073/250000000000000000:ℚ) (2221601021580,2226596149851), powerIntervalFromScaled (98576913502685063/250000000000000000:ℚ) (2547337437916,2552543516064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158018406767/102789888000:ℚ) (24991540014647,25099241174965), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25210898021974,25320583341819)⟩,⟨powerIntervalFromScaled (239267331580951073/250000000000000000:ℚ) (9375547441652,9376450020867), powerIntervalFromScaled (250717818519010063/250000000000000000:ℚ) (10042158158149,10042221324672)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (81/128:ℚ) (3756026133808,3773252381829)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22786304916811,22874579794879), powerIntervalFromScaled (101246242197/68526592000:ℚ) (22965564766059,23055382288614)⟩,⟨powerIntervalFromScaled (725434593834625499/1000000000000000000:ℚ) (6239523670198,6243919034325), powerIntervalFromScaled (47837290864745399/62500000000000000:ℚ) (6751079259814,6755040264785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19339853615591,19399834866455)⟩,⟨powerIntervalFromScaled (364428158163825499/1000000000000000000:ℚ) (2268798513552,2273828397203), powerIntervalFromScaled (24990119476251649/62500000000000000:ℚ) (2600048330313,2605282471451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25210898021974,25320583341819), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25431273281770,25542961067363)⟩,⟨powerIntervalFromScaled (967893904350925499/1000000000000000000:ℚ) (9531782381335,9532464799593), powerIntervalFromScaled (63384658231926649/62500000000000000:ℚ) (10208373123522,10208687905400)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3756026133808,3773252381829), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (22965564766059,23055382288614), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23145570018833,23236943267731)⟩,⟨powerIntervalFromScaled (146418651924853157/200000000000000000:ℚ) (6323864596676,6328192522807), powerIntervalFromScaled (48277563480606603/62500000000000000:ℚ) (6842580879575,6846457963345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19339853615591,19399834866455), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19504204298275,19565472559073)⟩,⟨powerIntervalFromScaled (73904428915493157/200000000000000000:ℚ) (2315553260727,2320616127220), powerIntervalFromScaled (25330871551494103/62500000000000000:ℚ) (2652312118406,2657572508357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25431273281770,25542961067363), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25652666334532,25766374944155)⟩,⟨powerIntervalFromScaled (195732822239073157/200000000000000000:ℚ) (9688048871732,9688507265509), powerIntervalFromScaled (64086511458256603/62500000000000000:ℚ) (10374658665141,10375229224590)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (83/128:ℚ) (3957289134652,3974468885436)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23145570018833,23236943267731), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23326321030413,23419263121560)⟩,⟨powerIntervalFromScaled (184667530035391929/250000000000000000:ℚ) (6407523653461,6411783029023), powerIntervalFromScaled (97425471275112569/125000000000000000:ℚ) (6933408293750,6937200269621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19504204298275,19565472559073), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19669292989214,19731860636265)⟩,⟨powerIntervalFromScaled (93633387021441929/250000000000000000:ℚ) (2361846281207,2366940415070), powerIntervalFromScaled (51332940208925069/125000000000000000:ℚ) (2704109133292,2709394019722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25652666334532,25766374944155), powerIntervalFromScaled (32123402903/20557977600:ℚ) (25875077718841,25990825562682)⟩,⟨powerIntervalFromScaled (247344937927866929/250000000000000000:ℚ) (9844326997262,9844557591709), powerIntervalFromScaled (129570001789137569/125000000000000000:ℚ) (10540994306203,10541824713409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3957289134652,3974468885436), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23326321030413,23419263121560), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23507818154951,23602342238212)⟩,⟨powerIntervalFromScaled (186291241087293119/250000000000000000:ℚ) (6490483364373,6494673153323), powerIntervalFromScaled (196571171348907153/250000000000000000:ℚ) (7023543180399,7027248942756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19669292989214,19731860636265), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857)⟩,⟨powerIntervalFromScaled (94865540057318119/250000000000000000:ℚ) (2407659063857,2412782806044), powerIntervalFromScaled (103987603240032153/250000000000000000:ℚ) (2755420162678,2760727854438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (25875077718841,25990825562682), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26098507971378,26216313511368)⟩,⟨powerIntervalFromScaled (250010158297993119/250000000000000000:ℚ) (10000596212307,10000597103776), powerIntervalFromScaled (261920453177807153/250000000000000000:ℚ) (10707359829128,10708454062627)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (85/128:ℚ) (4164157678435,4181239807277)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23507818154951,23602342238212), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23690061745477,23786181004578)⟩,⟨powerIntervalFromScaled (751577583668279987/1000000000000000000:ℚ) (6572726547981,6576845789952), powerIntervalFromScaled (793083532003209101/1000000000000000000:ℚ) (7112967511153,7116586034633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20001685913546,20066889606265)⟩,⟨powerIntervalFromScaled (384307774988779987/1000000000000000000:ℚ) (2452973554228,2458125301452), powerIntervalFromScaled (421154392171909101/1000000000000000000:ℚ) (2806226437758,2811555304205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26098507971378,26216313511368), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26322957626941,26442839376597)⟩,⟨powerIntervalFromScaled (1010646565310979987/1000000000000000000:ℚ) (10156603816228,10156839792332), powerIntervalFromScaled (1058749369205109101/1000000000000000000:ℚ) (10873735269496,10875097216562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4164157678435,4181239807277), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23690061745477,23786181004578), powerIntervalFromScaled (51552616151/34263296000:ℚ) (23873052153907,23970779806346)⟩,⟨powerIntervalFromScaled (47369235745115593/62500000000000000:ℚ) (6654236312457,6658284121902), powerIntervalFromScaled (159960016679032697/200000000000000000:ℚ) (7201663546199,7205193884854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20001685913546,20066889606265), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505)⟩,⟨powerIntervalFromScaled (24316886795546843/62500000000000000:ℚ) (2497772141370,2502950345408), powerIntervalFromScaled (85255047082212697/200000000000000000:ℚ) (2856509620911,2861858091203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26322957626941,26442839376597), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26548427218455,26670403742722)⟩,⟨powerIntervalFromScaled (63824835004265593/62500000000000000:ℚ) (10312561341211,10313035913240), powerIntervalFromScaled (213952495406552697/200000000000000000:ℚ) (11040100910218,11041734367252)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (23873052153907,23970779806346), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24056789731049,24156139028004)⟩,⟨powerIntervalFromScaled (764155325281044877/1000000000000000000:ℚ) (6734996050664,6738971615997), powerIntervalFromScaled (806434115524620163/1000000000000000000:ℚ) (7289613829459,7293055115909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20337035410996,20404925086203)⟩,⟨powerIntervalFromScaled (393749200143944877/1000000000000000000:ℚ) (2542037645482,2547240812462), powerIntervalFromScaled (431312721344520163/1000000000000000000:ℚ) (2906251794139,2911618356513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26548427218455,26670403742722), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26774917276989,26899007192087)⟩,⟨powerIntervalFromScaled (1031692831735844877/1000000000000000000:ℚ) (10468449968108,10469166560335), powerIntervalFromScaled (1080720931932920163/1000000000000000000:ℚ) (11206437275952,11208345948883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24056789731049,24156139028004), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24241274826615,24342259052849)⟩,⟨powerIntervalFromScaled (770320042211705591/1000000000000000000:ℚ) (6814989435447,6818892018174), powerIntervalFromScaled (203246351716946301/250000000000000000:ℚ) (7376801183975,7380152628561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20337035410996,20404925086203), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606)⟩,⟨powerIntervalFromScaled (398344610206405591/1000000000000000000:ℚ) (2585753306323,2590979995983), powerIntervalFromScaled (109066657785871301/250000000000000000:ℚ) (2955435448206,2960818649229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26774917276989,26899007192087), powerIntervalFromScaled (819326371/513949440:ℚ) (27002428331768,27128650305035)⟩,⟨powerIntervalFromScaled (1042132796805705591/1000000000000000000:ℚ) (10624251115373,10625213065486), powerIntervalFromScaled (272906133021596301/250000000000000000:ℚ) (11372725127723,11374912632409)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24241274826615,24342259052849), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24426507789224,24529140262998)⟩,⟨powerIntervalFromScaled (776401723425138863/1000000000000000000:ℚ) (6894200415148,6898029348993), powerIntervalFromScaled (819453738369108923/1000000000000000000:ℚ) (7463208707514,7466469597437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20675344483435,20745970363593)⟩,⟨powerIntervalFromScaled (402856222115538863/1000000000000000000:ℚ) (2628902772331,2634151597268), powerIntervalFromScaled (441136748428608923/1000000000000000000:ℚ) (3004043472421,3009441916231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27002428331768,27128650305035), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27230960910189,27359333659926)⟩,⟨powerIntervalFromScaled (1052517073940438863/1000000000000000000:ℚ) (10779946433809,10781156993337), powerIntervalFromScaled (1102473078061908923/1000000000000000000:ℚ) (11538945457793,11541415320426)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24426507789224,24529140262998), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24612488966412,24716783039390)⟩,⟨powerIntervalFromScaled (97800021478459209/125000000000000000:ℚ) (6972613209278,6976367899306), powerIntervalFromScaled (165167778677155599/200000000000000000:ℚ) (7548819768324,7551989466781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20675344483435,20745970363593), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680)⟩,⟨powerIntervalFromScaled (50910480156096709/125000000000000000:ℚ) (2671470090411,2676739715300), powerIntervalFromScaled (89184571842955599/200000000000000000:ℚ) (3052059145015,3057471492536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27230960910189,27359333659926), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27460515537830,27591057833152)⟩,⟨powerIntervalFromScaled (132855685490521709/125000000000000000:ℚ) (10935517801494,10936980136244), powerIntervalFromScaled (222653274552395599/200000000000000000:ℚ) (11705079484698,11707835142218)⟩⟩])

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (181/256:ℚ) (4762101244299,4778639166879)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24612488966412,24716783039390), powerIntervalFromScaled (209556646793/137053184000:ℚ) (24705760243782,24810890133651)⟩,⟨powerIntervalFromScaled (794676536431422049/1000000000000000000:ℚ) (7133972297203,7137570085266), powerIntervalFromScaled (411355447410663397/500000000000000000:ℚ) (7506841121863,7510055717225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680), powerIntervalFromScaled (34211119339/24185856000:ℚ) (20931020303242,21003731466493)⟩,⟨powerIntervalFromScaled (417988619072122049/1000000000000000000:ℚ) (2775283761707,2780599897250), powerIntervalFromScaled (220997514052763397/500000000000000000:ℚ) (3012636075967,3018037091577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27460515537830,27591057833152), powerIntervalFromScaled (66195761617/41115955200:ℚ) (27575676283859,27707310406229)⟩,⟨powerIntervalFromScaled (1079479193573222049/1000000000000000000:ℚ) (11187549390275,11189426624665), powerIntervalFromScaled (556176461039563397/500000000000000000:ℚ) (11690990069176,11693721351374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4762101244299,4778639166879), powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975)⟩ ![
    ⟨⟨powerIntervalFromScaled (209556646793/137053184000:ℚ) (24705760243782,24810890133651), powerIntervalFromScaled (104964222407/68526592000:ℚ) (24799218704635,24905187761798)⟩,⟨powerIntervalFromScaled (31905692808442889/40000000000000000:ℚ) (7173130730163,7176689615907), powerIntervalFromScaled (825811380961446069/1000000000000000000:ℚ) (7548450217714,7551620312934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34211119339/24185856000:ℚ) (20931020303242,21003731466493), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21016616112496,21090028704038)⟩,⟨powerIntervalFromScaled (16806733046282889/40000000000000000:ℚ) (2796576750347,2801901701517), powerIntervalFromScaled (444295475185446069/1000000000000000000:ℚ) (3035705463343,3041113202967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (27575676283859,27707310406229), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27691092738469,27823823399152)⟩,⟨powerIntervalFromScaled (43385356968750889/40000000000000000:ℚ) (11266023501233,11268031666429), powerIntervalFromScaled (1117674944696846069/1000000000000000000:ℚ) (11773154922352,11776028710747)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975), powerIntervalFromScaled (183/256:ℚ) (4875417437008,4891811289751)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (24799218704635,24905187761798), powerIntervalFromScaled (42060048567/27410636800:ℚ) (24892864392111,24999675971121)⟩,⟨powerIntervalFromScaled (800587203129569481/1000000000000000000:ℚ) (7212080895330,7215600769373), powerIntervalFromScaled (207222733844087721/250000000000000000:ℚ) (7589851072206,7592976550498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21016616112496,21090028704038), powerIntervalFromScaled (583819816889/411159552000:ℚ) (21102397266740,21176514460879)⟩,⟨powerIntervalFromScaled (422326943915669481/1000000000000000000:ℚ) (2817714895497,2823048358676), powerIntervalFromScaled (111643696088037721/250000000000000000:ℚ) (3058618251023,3064032409864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27691092738469,27823823399152), powerIntervalFromScaled (110759370653/68526592000:ℚ) (27806764966854,27940596883423)⟩,⟨powerIntervalFromScaled (1089774606512969481/1000000000000000000:ℚ) (11344457501314,11346597348424), powerIntervalFromScaled (280745756651637721/250000000000000000:ℚ) (11855286859888,11858303955748)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4875417437008,4891811289751), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (42060048567/27410636800:ℚ) (24892864392111,24999675971121), powerIntervalFromScaled (26334005107/17131648000:ℚ) (24986697349283,25094354808838)⟩,⟨powerIntervalFromScaled (401755580634315411/500000000000000000:ℚ) (7250820908923,7254301670543), powerIntervalFromScaled (51996845745615303/62500000000000000:ℚ) (7631041714919,7634122468593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (583819816889/411159552000:ℚ) (21102397266740,21176514460879), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494)⟩,⟨powerIntervalFromScaled (212232224365765411/500000000000000000:ℚ) (2838696336280,2844038014147), powerIntervalFromScaled (28052058112215303/62500000000000000:ℚ) (3081372497729,3086792777692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (27806764966854,27940596883423), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27922693034095,28057630930424)⟩,⟨powerIntervalFromScaled (547450609371465411/500000000000000000:ℚ) (11422849200824,11425121470349), powerIntervalFromScaled (70517321505527803/62500000000000000:ℚ) (11937383621862,11940544815513)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (185/256:ℚ) (4990154281766,5006389735575)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (24986697349283,25094354808838), powerIntervalFromScaled (211043838877/137053184000:ℚ) (25080717619160,25189224322096)⟩,⟨powerIntervalFromScaled (32256566833489713/40000000000000000:ℚ) (7289348903157,7292790460240), powerIntervalFromScaled (104373393077956563/125000000000000000:ℚ) (7672020191472,7675056121875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494), powerIntervalFromScaled (117210121003/82231910400:ℚ) (21274515794455,21350051734278)⟩,⟨powerIntervalFromScaled (17063232684589713/40000000000000000:ℚ) (2859519234485,2864868835969), powerIntervalFromScaled (56383735730231563/125000000000000000:ℚ) (3103966284662,3109392394303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27922693034095,28057630930424), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28038877005164,28174925611415)⟩,⟨powerIntervalFromScaled (44000549572737713/40000000000000000:ℚ) (11501196423173,11503601845038), powerIntervalFromScaled (141694659194444063/125000000000000000:ℚ) (12019442961444,12022749032293)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4990154281766,5006389735575), powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780)⟩ ![
    ⟨⟨powerIntervalFromScaled (211043838877/137053184000:ℚ) (25080717619160,25189224322096), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25174925244682,25284284557971)⟩,⟨powerIntervalFromScaled (40464810408536059/50000000000000000:ℚ) (7327663026144,7331065295123), powerIntervalFromScaled (419001873798314973/500000000000000000:ℚ) (7712784563418,7715775580881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117210121003/82231910400:ℚ) (21274515794455,21350051734278), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21360853259863,21437103351545)⟩,⟨powerIntervalFromScaled (21433801285011059/50000000000000000:ℚ) (2880181774330,2885539014551), powerIntervalFromScaled (226642813477014973/500000000000000000:ℚ) (3126397715280,3131829369751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28038877005164,28174925611415), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28155316944920,28292480997539)⟩,⟨powerIntervalFromScaled (55255607338556059/50000000000000000:ℚ) (11579497004751,11582036298327), powerIntervalFromScaled (569411695776714973/500000000000000000:ℚ) (12101462644782,12104914361347)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25174925244682,25284284557971), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25363902734100,25474977385517)⟩,⟨powerIntervalFromScaled (402778884844649953/500000000000000000:ℚ) (7277976185382,7281429346550), powerIntervalFromScaled (170108699465572103/200000000000000000:ℚ) (7882975994043,7885776048037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21360853259863,21437103351545), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367)⟩,⟨powerIntervalFromScaled (212075285603699953/500000000000000000:ℚ) (2835612245413,2840952730354), powerIntervalFromScaled (92844607722572103/200000000000000000:ℚ) (3237877003041,3243332682187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28155316944920,28292480997539), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28388964989391,28528374169158)⟩,⟨powerIntervalFromScaled (551798469856549953/500000000000000000:ℚ) (11556209013989,11558708408633), powerIntervalFromScaled (231176635138392103/200000000000000000:ℚ) (12368384589900,12372316025877)⟩⟩])

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25363902734100,25474977385517), powerIntervalFromScaled (106451414491/68526592000:ℚ) (25553630159759,25666433666657)⟩,⟨powerIntervalFromScaled (811137171241656277/1000000000000000000:ℚ) (7352170556309,7355547537976), powerIntervalFromScaled (856509601167782341/1000000000000000000:ℚ) (7964364457570,7967071245442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21708058867556,21787197528826)⟩,⟨powerIntervalFromScaled (428155380136956277/1000000000000000000:ℚ) (2875042831990,2880398193140), powerIntervalFromScaled (468585987384682341/1000000000000000000:ℚ) (3282693097269,3288156808138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28388964989391,28528374169158), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28623637684207,28765311012044)⟩,⟨powerIntervalFromScaled (1113643396770756277/1000000000000000000:ℚ) (11710896423823,11713662152318), powerIntervalFromScaled (1166397335706482341/1000000000000000000:ℚ) (12533812975849,12538046067253)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (25553630159759,25666433666657), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25744107862838,25858653775444)⟩,⟨powerIntervalFromScaled (163326440194890311/200000000000000000:ℚ) (7425477534161,7428778150699), powerIntervalFromScaled (862391276523370831/1000000000000000000:ℚ) (8044862132541,8047475455035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21708058867556,21787197528826), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483)⟩,⟨powerIntervalFromScaled (86415014350830311/200000000000000000:ℚ) (2913803419596,2919172616914), powerIntervalFromScaled (472863693227270831/1000000000000000000:ℚ) (3326824203824,3332294930812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28623637684207,28765311012044), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28859335544328,29003292091075)⟩,⟨powerIntervalFromScaled (224726590683850311/200000000000000000:ℚ) (11865355664652,11868390387774), powerIntervalFromScaled (1176855108086470831/1000000000000000000:ℚ) (12699046867647,12703584524733)⟩⟩])

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25744107862838,25858653775444), powerIntervalFromScaled (107195010533/68526592000:ℚ) (25935336183481,26051638084810)⟩,⟨powerIntervalFromScaled (822042675915224299/1000000000000000000:ℚ) (7497883130359,7501107261193), powerIntervalFromScaled (434094161133153021/500000000000000000:ℚ) (8124454176064,8126973903723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22058235858209,22140314437606)⟩,⟨powerIntervalFromScaled (435909465441224299/1000000000000000000:ℚ) (2951880604745,2957262644406), powerIntervalFromScaled (238527978772953021/500000000000000000:ℚ) (3370256096578,3375732874990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28859335544328,29003292091075), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29096059082989,29242317969258)⟩,⟨powerIntervalFromScaled (1133565444064224299/1000000000000000000:ℚ) (12019570079305,12022876375235), powerIntervalFromScaled (593628155355553021/500000000000000000:ℚ) (12864068944220,12868913990970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (25935336183481,26051638084810), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26127315460803,26245386966570)⟩,⟨powerIntervalFromScaled (41368420747329253/50000000000000000:ℚ) (7569373598938,7572521187629), powerIntervalFromScaled (873900539305268557/1000000000000000000:ℚ) (8203125987615,8205552059881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22058235858209,22140314437606), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178)⟩,⟨powerIntervalFromScaled (21982919120969253/50000000000000000:ℚ) (2989261319550,2994655253056), powerIntervalFromScaled (481162583766068557/1000000000000000000:ℚ) (3412974878668,3418456793830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29096059082989,29242317969258), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29333808811712,29482389207742)⟩,⟨powerIntervalFromScaled (57172035244869253/50000000000000000:ℚ) (12173523203784,12177103568565), powerIntervalFromScaled (1197600763422468557/1000000000000000000:ℚ) (13028862077358,13034017251917)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26127315460803,26245386966570), powerIntervalFromScaled (4317544263/2741063680:ℚ) (26320046032899,26439900791434)⟩,⟨powerIntervalFromScaled (52038077423079019/62500000000000000:ℚ) (7639935433602,7643006486929), powerIntervalFromScaled (439763865272876631/500000000000000000:ℚ) (8280863206146,8283195630450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22411387135345,22496457258907)⟩,⟨powerIntervalFromScaled (27707602857035269/62500000000000000:ℚ) (3025932825760,3031337749040), powerIntervalFromScaled (242591688646526631/500000000000000000:ℚ) (3454966976777,3460453163137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29333808811712,29482389207742), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29572585240317,29723506365834)⟩,⟨powerIntervalFromScaled (72078660866260269/62500000000000000:ℚ) (12327198763681,12331055611679), powerIntervalFromScaled (603944143992876631/500000000000000000:ℚ) (13193409328201,13198877283317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (4317544263/2741063680:ℚ) (26320046032899,26439900791434), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26513528236846,26635179929010)⟩,⟨powerIntervalFromScaled (104720621233309407/125000000000000000:ℚ) (7709555364915,7712549951950), powerIntervalFromScaled (442534850425111791/500000000000000000:ℚ) (8357651707296,8359890558143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22411387135345,22496457258907), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236)⟩,⟨powerIntervalFromScaled (55862385013884407/125000000000000000:ℚ) (3061882709120,3067297761621), powerIntervalFromScaled (244559072736411791/500000000000000000:ℚ) (3496219135733,3501708775949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29572585240317,29723506365834), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29812388876938,29965670001007)⟩,⟨powerIntervalFromScaled (145377361326034407/125000000000000000:ℚ) (12480580670708,12484716335075), powerIntervalFromScaled (609059354024961791/500000000000000000:ℚ) (13357693943836,13363477247302)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26513528236846,26635179929010), powerIntervalFromScaled (108682202617/68526592000:ℚ) (26707762408716,26831224747814)⟩,⟨powerIntervalFromScaled (421417716234352217/500000000000000000:ℚ) (7778220357590,7781138608770), powerIntervalFromScaled (8905262569997551/10000000000000000:ℚ) (8433477600716,8435623018768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22767515583638,22855629153345)⟩,⟨powerIntervalFromScaled (225195256068702217/500000000000000000:ℚ) (3097098874065,3102523237829), powerIntervalFromScaled (4929666975528551/10000000000000000:ℚ) (3536718413390,3542210737409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29812388876938,29965670001007), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30053220228030,30208880668917)⟩,⟨powerIntervalFromScaled (586360748238952217/500000000000000000:ℚ) (12633653019376,12638069752509), powerIntervalFromScaled (12282918491100551/10000000000000000:ℚ) (13521699354014,13527800489116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (108682202617/68526592000:ℚ) (26707762408716,26831224747814), powerIntervalFromScaled (3207470607/2015488000:ℚ) (26902748883575,27028035615274)⟩,⟨powerIntervalFromScaled (847820452520729873/1000000000000000000:ℚ) (7845917607909,7848759714104), powerIntervalFromScaled (447948603828328971/500000000000000000:ℚ) (8508327227508,8510379418661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22767515583638,22855629153345), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22946697143342,23036351985171)⟩,⟨powerIntervalFromScaled (453795770012929873/1000000000000000000:ℚ) (3131569538707,3137002437444), powerIntervalFromScaled (248364422323178971/500000000000000000:ℚ) (3576452175803,3581946459935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30053220228030,30208880668917), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30295079798384,30453138923415)⟩,⟨powerIntervalFromScaled (1182366234452129873/1000000000000000000:ℚ) (12786400083757,12791100057769), powerIntervalFromScaled (619203769235378971/500000000000000000:ℚ) (13685409167989,13691830533954)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (26902748883575,27028035615274), powerIntervalFromScaled (109425798659/68526592000:ℚ) (27098487995496,27225612897741)⟩,⟨powerIntervalFromScaled (106589982205947207/125000000000000000:ℚ) (7912634541220,7915400752801), powerIntervalFromScaled (901182363329039621/1000000000000000000:ℚ) (8582187157766,8584146392225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22946697143342,23036351985171), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23126624069181,23217833261404)⟩,⟨powerIntervalFromScaled (57139335453034707/125000000000000000:ℚ) (3165283230098,3170723928244), powerIntervalFromScaled (500404399695339621/1000000000000000000:ℚ) (3615408092655,3620903658634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30295079798384,30453138923415), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30537968091139,30698445316557)⟩,⟨powerIntervalFromScaled (148994118641059707/125000000000000000:ℚ) (12938806314378,12943791621562), powerIntervalFromScaled (1248465605210639621/1000000000000000000:ℚ) (13848807171459,13855551083904)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (109425798659/68526592000:ℚ) (27098487995496,27225612897741), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27294980077561,27423956960491)⟩,⟨powerIntervalFromScaled (13398960580062829/15625000000000000:ℚ) (7978358809579,7981049435476), powerIntervalFromScaled (906381536334467881/1000000000000000000:ℚ) (8655044188204,8656910799552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23126624069181,23217833261404), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506)⟩,⟨powerIntervalFromScaled (14385846390391283/31250000000000000:ℚ) (3198228779778,3203676581549), powerIntervalFromScaled (503993177435967881/1000000000000000000:ℚ) (3653574132943,3659070346976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30537968091139,30698445316557), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30781885607791,30944800398621)⟩,⟨powerIntervalFromScaled (37546296459010033/31250000000000000:ℚ) (13090856335223,13096128988523), powerIntervalFromScaled (1258465880147467881/1000000000000000000:ℚ) (14011877323605,14018946014988)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27294980077561,27423956960491), powerIntervalFromScaled (110169394701/68526592000:ℚ) (27492225461869,27623068167736)⟩,⟨powerIntervalFromScaled (862261141842641371/1000000000000000000:ℚ) (8043078289446,8045693696207), powerIntervalFromScaled (911494540766788921/1000000000000000000:ℚ) (8726885339898,8728659724163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23488715439734,23583072703712)⟩,⟨powerIntervalFromScaled (463492805742141371/1000000000000000000:ℚ) (3230395319568,3235849568005), powerIntervalFromScaled (507494994364388921/1000000000000000000:ℚ) (3690938560886,3696434832707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30781885607791,30944800398621), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31026832848207,31192204718115)⟩,⟨powerIntervalFromScaled (1210951694865641371/1000000000000000000:ℚ) (13242534940818,13248096874298), powerIntervalFromScaled (1268408195804688921/1000000000000000000:ℚ) (14174603754236,14181999374313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (110169394701/68526592000:ℚ) (27492225461869,27623068167736), powerIntervalFromScaled (55270596361/34263296000:ℚ) (27690224479545,27822946882628)⟩,⟨powerIntervalFromScaled (216725671070988689/250000000000000000:ℚ) (8106781079506,8109321690354), powerIntervalFromScaled (114565149057851183/125000000000000000:ℚ) (8797697856115,8799380470828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23488715439734,23583072703712), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23670880591865,23766831645045)⟩,⟨powerIntervalFromScaled (116637920517613689/250000000000000000:ℚ) (3261772277598,3267232353602), powerIntervalFromScaled (63863708588063683/125000000000000000:ℚ) (3727489932087,3732985713984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31026832848207,31192204718115), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31272810310634,31440658821794)⟩,⟨powerIntervalFromScaled (305090855729438689/250000000000000000:ℚ) (13393827093433,13399680162748), powerIntervalFromScaled (159786548297426183/125000000000000000:ℚ) (14336970761037,14344695377316)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (27690224479545,27822946882628), powerIntervalFromScaled (110912990743/68526592000:ℚ) (27888977460738,28023593467266)⟩,⟨powerIntervalFromScaled (108932242310956747/125000000000000000:ℚ) (8169455498575,8171921792454), powerIntervalFromScaled (230365327242376091/250000000000000000:ℚ) (8867469200212,8869060563470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23670880591865,23766831645045), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23853792524980,23951350581316)⟩,⟨powerIntervalFromScaled (58690443714956747/125000000000000000:ℚ) (3292349374588,3297814695947), powerIntervalFromScaled (128559255093626091/250000000000000000:ℚ) (3763217089868,3768711875718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31272810310634,31440658821794), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31519818491713,31690163254665)⟩,⟨powerIntervalFromScaled (153714565199569247/125000000000000000:ℚ) (13544717920363,13550863903236), powerIntervalFromScaled (322029571927351091/250000000000000000:ℚ) (14498962806877,14507018405076)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (110912990743/68526592000:ℚ) (27888977460738,28023593467266), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28088484734636,28225008282705)⟩,⟨powerIntervalFromScaled (54745421251428933/62500000000000000:ℚ) (8231090083574,8233482594200), powerIntervalFromScaled (231578677378278937/250000000000000000:ℚ) (8936187053650,8937687743170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23853792524980,23951350581316), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140)⟩,⟨powerIntervalFromScaled (29525515402941433/62500000000000000:ℚ) (3322116620313,3327586640727), powerIntervalFromScaled (129369217739153937/250000000000000000:ℚ) (3798109161842,3803602486135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31519818491713,31690163254665), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31767857886488,31940718560008)⟩,⟨powerIntervalFromScaled (77438177695022683/62500000000000000:ℚ) (13695192711305,13701633308000), powerIntervalFromScaled (324471434310853937/250000000000000000:ℚ) (14660564517239,14668953001749)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28088484734636,28225008282705), powerIntervalFromScaled (56014192403/34263296000:ℚ) (28489763472509,28630144045009)⟩,⟨powerIntervalFromScaled (432289072684418809/500000000000000000:ℚ) (8074857904931,8077436091689), powerIntervalFromScaled (951376450573667079/1000000000000000000:ℚ) (9293711853455,9294728207629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24407012513993,24509471199953)⟩,⟨powerIntervalFromScaled (229737415452818809/500000000000000000:ℚ) (3189327788945,3194773721692), powerIntervalFromScaled (539309166068067079/1000000000000000000:ℚ) (4035896830633,4041367671874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31767857886488,31940718560008), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32267032289388,32444983952629)⟩,⟨powerIntervalFromScaled (616257730277018809/500000000000000000:ℚ) (13589976931405,13596211264580), powerIntervalFromScaled (1332860441335667079/1000000000000000000:ℚ) (15243871385840,15253483429591)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (56014192403/34263296000:ℚ) (28489763472509,28630144045009), powerIntervalFromScaled (7048248803/4282912000:ℚ) (28894063307594,29038357037299)⟩,⟨powerIntervalFromScaled (174551394227909451/200000000000000000:ℚ) (8187356749598,8189801684964), powerIntervalFromScaled (480400982514575553/500000000000000000:ℚ) (9429328714050,9430155941374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24407012513993,24509471199953), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708)⟩,⟨powerIntervalFromScaled (92896375057589451/200000000000000000:ℚ) (3240530270539,3245986450861), powerIntervalFromScaled (272751060985025553/500000000000000000:ℚ) (4104182836580,4109643300104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32267032289388,32444983952629), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32770337448174,32953459311694)⟩,⟨powerIntervalFromScaled (250096770565489451/200000000000000000:ℚ) (13881668874504,13888478005658), powerIntervalFromScaled (676156096234325553/500000000000000000:ℚ) (15571407895166,15581721734346)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (28894063307594,29038357037299), powerIntervalFromScaled (11351557689/6852659200:ℚ) (29301386839269,29449650111009)⟩,⟨powerIntervalFromScaled (220146664220306097/250000000000000000:ℚ) (8295517984521,8297832632386), powerIntervalFromScaled (969877931928423051/1000000000000000000:ℚ) (9560507884954,9561149406842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25155115264449,25264295151948)⟩,⟨powerIntervalFromScaled (117284235264806097/250000000000000000:ℚ) (3288366461006,3293831123219), powerIntervalFromScaled (551342436022323051/1000000000000000000:ℚ) (4168914869350,4174363928921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32770337448174,32953459311694), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33277777266838,33466148922275)⟩,⟨powerIntervalFromScaled (317053517734806097/250000000000000000:ℚ) (14171420777974,14178809976288), powerIntervalFromScaled (1371527813055023051/1000000000000000000:ℚ) (15897137367548,15908159369486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (11351557689/6852659200:ℚ) (29301386839269,29449650111009), powerIntervalFromScaled (28564793233/17131648000:ℚ) (29711736652040,29864026101451)⟩,⟨powerIntervalFromScaled (17761319244960879/20000000000000000:ℚ) (8399261543908,8401449249456), powerIntervalFromScaled (978602973887511177/1000000000000000000:ℚ) (9687159532739,9687619212166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25155115264449,25264295151948), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25533662610499,25646283851773)⟩,⟨powerIntervalFromScaled (9468776095320879/20000000000000000:ℚ) (3332771706481,3338243311926), powerIntervalFromScaled (556828748919711177/1000000000000000000:ℚ) (4230017289651,4235454207786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33277777266838,33466148922275), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33789355624856,33983057042849)⟩,⟨powerIntervalFromScaled (25714100100098879/20000000000000000:ℚ) (14459123199004,14467097144362), powerIntervalFromScaled (1390506068027311177/1000000000000000000:ℚ) (16220943340337,16232679236688)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (29711736652040,29864026101451), powerIntervalFromScaled (57501384487/34263296000:ℚ) (30125115315728,30281487828008)⟩,⟨powerIntervalFromScaled (27974802129264843/31250000000000000:ℚ) (8498510671310,8500575145331), powerIntervalFromScaled (986975737245733171/1000000000000000000:ℚ) (9809197095637,9809479221652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25533662610499,25646283851773), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25915210922014,26031327704088)⟩,⟨powerIntervalFromScaled (7459160374724609/15625000000000000:ℚ) (3373685715939,3379162936461), powerIntervalFromScaled (561959724853733171/1000000000000000000:ℚ) (4287418635264,4292842946857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33789355624856,33983057042849), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34305076377519,34504187905646)⟩,⟨powerIntervalFromScaled (40717361419314843/31250000000000000:ℚ) (14744669022551,14753231813287), powerIntervalFromScaled (1409245745009533171/1000000000000000000:ℚ) (16542711678708,16555166572964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (57501384487/34263296000:ℚ) (30125115315728,30281487828008), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30541525385642,30702038094325)⟩,⟨powerIntervalFromScaled (7046629499809419/7812500000000000:ℚ) (8593191877213,8595137180314), powerIntervalFromScaled (994994891265303821/1000000000000000000:ℚ) (9926537239823,9926646511960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25915210922014,26031327704088), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834)⟩,⟨powerIntervalFromScaled (7515283384440713/15625000000000000:ℚ) (3411052500303,3416534201538), powerIntervalFromScaled (566734050716203821/1000000000000000000:ℚ) (4341051557661,4346463053419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34305076377519,34504187905646), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34824943356253,35029545716999)⟩,⟨powerIntervalFromScaled (41248896317334551/31250000000000000:ℚ) (15027953398078,15037108558752), powerIntervalFromScaled (1427745653532703821/1000000000000000000:ℚ) (16862330513546,16875508888589)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30541525385642,30702038094325), powerIntervalFromScaled (1172335571/685265920:ℚ) (31383449893892,31552415383279)⟩,⟨powerIntervalFromScaled (872510900159213659/1000000000000000000:ℚ) (8183964820422,8186413807285), powerIntervalFromScaled (1045332696847635229/1000000000000000000:ℚ) (10672151482026,10673189556344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27077888746925,27204819886952)⟩,⟨powerIntervalFromScaled (448334653286113659/1000000000000000000:ℚ) (3076346972907,3081765922608), powerIntervalFromScaled (610573147214935229/1000000000000000000:ℚ) (4843341270453,4848586303105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34824943356253,35029545716999), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35877131200204,36092958883254)⟩,⟨powerIntervalFromScaled (1300852697220313659/1000000000000000000:ℚ) (14709765480068,14718255845876), powerIntervalFromScaled (1499387046845135229/1000000000000000000:ℚ) (18118258172947,18134365798764)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/685265920:ℚ) (31383449893892,31552415383279), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (441482494694487231/500000000000000000:ℚ) (8328462554260,8330737099094), powerIntervalFromScaled (1060210933394104643/1000000000000000000:ℚ) (10895767546274,10897165232450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27077888746925,27204819886952), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (226204437346137231/500000000000000000:ℚ) (3117515595914,3122945083649), powerIntervalFromScaled (618940717916504643/1000000000000000000:ℚ) (4941191764877,4946395055246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35877131200204,36092958883254), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (666166560010087231/500000000000000000:ℚ) (15235023048954,15244616279107), powerIntervalFromScaled (1536025893118604643/1000000000000000000:ℚ) (18771572569683,18789256139793)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T9Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T9Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T9Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T9Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T9Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T9Pack4Fast.wy smallRowParametersB3T9Pack4Fast.wz smallRowParametersB3T9Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T10Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7892252273129/8000000000000:ℚ),(3336420273129/8000000000000:ℚ),(9241/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (31885837/160609200:ℚ) (314304531100,319427548148)⟩,⟨powerIntervalFromScaled (15715226554887231/500000000000000000:ℚ) (61927202237,62399059625), powerIntervalFromScaled (353973205254453021/500000000000000000:ℚ) (6019744092727,6024307140724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (3978399/2141456000:ℚ) (14310612,15239415)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280853425188003021/500000000000000000:ℚ) (4284583886647,4290008847863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1016120634210,1027036109666), powerIntervalFromScaled (44982853/535364000:ℚ) (49912734284,51164340844)⟩,⟨powerIntervalFromScaled (2495636714087231/500000000000000000:ℚ) (4145332952,4193814283), powerIntervalFromScaled (310554062375953021/500000000000000000:ℚ) (4966639225933,4971831184471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (314304531100,319427548148), powerIntervalFromScaled (12240313/200761500:ℚ) (25126955802,25839776622)⟩,⟨powerIntervalFromScaled (102813041467270311/200000000000000000:ℚ) (3761369597214,3766864447028), powerIntervalFromScaled (903782685750112221/1000000000000000000:ℚ) (8618601389084,8620514444937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (14310612,15239415), powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561)⟩,⟨powerIntervalFromScaled (94367338828490311/200000000000000000:ℚ) (3316211962539,3321681082622), powerIntervalFromScaled (871838499874112221/1000000000000000000:ℚ) (8174698508137,8177158552477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (49912734284,51164340844), powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357)⟩,⟨powerIntervalFromScaled (98418277812570311/200000000000000000:ℚ) (3527494235583,3532986009515), powerIntervalFromScaled (876956365019712221/1000000000000000000:ℚ) (8245311838033,8247687225776)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (25126955802,25839776622), powerIntervalFromScaled (306312941/1606092000:ℚ) (288433129552,293252141926)⟩,⟨powerIntervalFromScaled (33629405551197313/40000000000000000:ℚ) (7749754256525,7752704264031), powerIntervalFromScaled (986942741970827763/1000000000000000000:ℚ) (9808715214350,9808998045928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936)⟩,⟨powerIntervalFromScaled (30575058875157313/40000000000000000:ℚ) (6737860427804,6741833404164), powerIntervalFromScaled (945291516515727763/1000000000000000000:ℚ) (9206494251798,9207630680598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357), powerIntervalFromScaled (5106487/16730125:ℚ) (789029636408,798448823714)⟩,⟨powerIntervalFromScaled (31608618824045313/40000000000000000:ℚ) (7075200205450,7078855779005), powerIntervalFromScaled (965321310764227763/1000000000000000000:ℚ) (9494576542521,9495311738672)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (288433129552,293252141926), powerIntervalFromScaled (1433642201/6424368000:ℚ) (403669729721,409769924956)⟩,⟨powerIntervalFromScaled (473557964486878549/500000000000000000:ℚ) (9232616643385,9233717237538), powerIntervalFromScaled (1968195261846299/2000000000000000:ℚ) (9767192093595,9767535589907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1240040842762,1252195878528)⟩,⟨powerIntervalFromScaled (431436666808278549/500000000000000000:ℚ) (8051471112570,8054076707897), powerIntervalFromScaled (1816732483968699/2000000000000000:ℚ) (8682908105320,8684739051120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (789029636408,798448823714), powerIntervalFromScaled (144618763/428291200:ℚ) (979397410533,990088683218)⟩,⟨powerIntervalFromScaled (444542026573778549/500000000000000000:ℚ) (8413415048944,8415585287385), powerIntervalFromScaled (1868075960475099/2000000000000000:ℚ) (9045887299897,9047241608772)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (403669729721,409769924956), powerIntervalFromScaled (821016319/3212184000:ℚ) (539709350638,547122315436)⟩,⟨powerIntervalFromScaled (239249202404417389/250000000000000000:ℚ) (9374503567084,9375407604310), powerIntervalFromScaled (993746100783939759/1000000000000000000:ℚ) (9908235042179,9908371412031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1240040842762,1252195878528), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284)⟩,⟨powerIntervalFromScaled (216296999308217389/250000000000000000:ℚ) (8083229180165,8085797531494), powerIntervalFromScaled (910108989479839759/1000000000000000000:ℚ) (8707398675738,8709198163739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (979397410533,990088683218), powerIntervalFromScaled (396278647/1070728000:ℚ) (1191812771618,1203718180384)⟩,⟨powerIntervalFromScaled (222834305780717389/250000000000000000:ℚ) (8444765684587,8446897106289), powerIntervalFromScaled (936173332702739759/1000000000000000000:ℚ) (9076292919042,9077606303492)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (539709350638,547122315436), powerIntervalFromScaled (3492455713/12848736000:ℚ) (615657073787,623729333105)⟩,⟨powerIntervalFromScaled (970645344951510653/1000000000000000000:ℚ) (9571626186071,9572251844324), powerIntervalFromScaled (989870180104600639/1000000000000000000:ℚ) (9851498561284,9851718612871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1564771294222,1578392899840)⟩,⟨powerIntervalFromScaled (875178988278010653/1000000000000000000:ℚ) (8220766637619,8223171554646), powerIntervalFromScaled (898635289102700639/1000000000000000000:ℚ) (8546566391886,8548570575826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1191812771618,1203718180384), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1306378305021,1318862373903)⟩,⟨powerIntervalFromScaled (901132040871710653/1000000000000000000:ℚ) (8581482941294,8583443066536), powerIntervalFromScaled (924659838006600639/1000000000000000000:ℚ) (8912737181595,8914268902263)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (3492455713/12848736000:ℚ) (615657073787,623729333105), powerIntervalFromScaled (74016923/256974720:ℚ) (696952111462,705681174521)⟩,⟨powerIntervalFromScaled (972248491441515839/1000000000000000000:ℚ) (9594865932906,9595458370443), powerIntervalFromScaled (495718411510574833/500000000000000000:ℚ) (9874418850029,9874605154523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1564771294222,1578392899840), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626)⟩,⟨powerIntervalFromScaled (873211334131015839/1000000000000000000:ℚ) (8193621029266,8196058476743), powerIntervalFromScaled (448262700488824833/500000000000000000:ℚ) (8517095529913,8519136735536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1306378305021,1318862373903), powerIntervalFromScaled (862020773/2141456000:ℚ) (1426561019664,1439601422528)⟩,⟨powerIntervalFromScaled (898856466640815839/1000000000000000000:ℚ) (8549657676878,8551657968715), powerIntervalFromScaled (461182349948874833/500000000000000000:ℚ) (8880247202527,8881821765022)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (696952111462,705681174521), powerIntervalFromScaled (3909236587/12848736000:ℚ) (783638048784,793018281213)⟩,⟨powerIntervalFromScaled (243186812179914921/250000000000000000:ℚ) (9602099756329,9602681836137), powerIntervalFromScaled (991906382925562533/1000000000000000000:ℚ) (9881291916066,9881468085414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1803715821291,1818209676058)⟩,⟨powerIntervalFromScaled (217557027308789921/250000000000000000:ℚ) (8152519441710,8155005888654), powerIntervalFromScaled (893403256443762533/1000000000000000000:ℚ) (8473545218643,8475640854216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1426561019664,1439601422528), powerIntervalFromScaled (71740201/171316480:ℚ) (1552393357832,1565965325410)⟩,⟨powerIntervalFromScaled (223863136074989921/250000000000000000:ℚ) (8502122374887,8504182331765), powerIntervalFromScaled (918945492105362533/1000000000000000000:ℚ) (8831915256719,8833553222397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (783638048784,793018281213), powerIntervalFromScaled (257351689/803046000:ℚ) (875756407011,885779157970)⟩,⟨powerIntervalFromScaled (972141731340073573/1000000000000000000:ℚ) (9593317743292,9593912396543), powerIntervalFromScaled (991278985480334721/1000000000000000000:ℚ) (9872108885510,9872298594719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1803715821291,1818209676058), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681)⟩,⟨powerIntervalFromScaled (866231365368973573/1000000000000000000:ℚ) (8097557643242,8100109130037), powerIntervalFromScaled (889271208229634721/1000000000000000000:ℚ) (8416017708185,8418184730769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71740201/171316480:ℚ) (1552393357832,1565965325410), powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438)⟩,⟨powerIntervalFromScaled (890921342393273573/1000000000000000000:ℚ) (8438976311758,8441114914646), powerIntervalFromScaled (914403454575534721/1000000000000000000:ℚ) (8767842122311,8769563532606)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (875756407011,885779157970), powerIntervalFromScaled (4326017461/12848736000:ℚ) (973346844025,984000561929)⟩,⟨powerIntervalFromScaled (242608106328923941/250000000000000000:ℚ) (9568540986676,9569171048835), powerIntervalFromScaled (98955519587187739/100000000000000000:ℚ) (9846892336133,9847119160190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2060824092604,2076090777421)⟩,⟨powerIntervalFromScaled (215305850941623941/250000000000000000:ℚ) (8028857843049,8031489844076), powerIntervalFromScaled (88413190221767739/100000000000000000:ℚ) (8344641833909,8346896612703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438), powerIntervalFromScaled (1932431983/4282912000:ℚ) (1821131223069,1835682592994)⟩,⟨powerIntervalFromScaled (221316055552298941/250000000000000000:ℚ) (8360351069910,8362586612152), powerIntervalFromScaled (90874017097717739/100000000000000000:ℚ) (8688161016458,8689985223633)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (4326017461/12848736000:ℚ) (973346844025,984000561929), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1076447326333,1087717664729)⟩,⟨powerIntervalFromScaled (7559532766912697/7812500000000000:ℚ) (9527821669685,9528509716674), powerIntervalFromScaled (986736026693570989/1000000000000000000:ℚ) (9805696401972,9805983652841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2060824092604,2076090777421), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2196239685510,2211851662909)⟩,⟨powerIntervalFromScaled (1670325770208643/1953125000000000:ℚ) (7946569026600,7949296313318), powerIntervalFromScaled (877988301835670989/1000000000000000000:ℚ) (8259573392467,8261931572678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1932431983/4282912000:ℚ) (1821131223069,1835682592994), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1964096410993,1979091071920)⟩,⟨powerIntervalFromScaled (27452589170178913/31250000000000000:ℚ) (8266410976177,8268760893353), powerIntervalFromScaled (901957588789170989/1000000000000000000:ℚ) (8593038057113,8594983555087)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1076447326333,1087717664729), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1299322709140,1311772548549)⟩,⟨powerIntervalFromScaled (952225455690531291/1000000000000000000:ℚ) (9305901828073,9306901302548), powerIntervalFromScaled (39547305561180621/40000000000000000:ℚ) (9834135948386,9834381511215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2196239685510,2211851662909), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217)⟩,⟨powerIntervalFromScaled (833692478623731291/1000000000000000000:ℚ) (7654546113003,7657601197006), powerIntervalFromScaled (35068136124472621/40000000000000000:ℚ) (8241817060352,8244196659173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1964096410993,1979091071920), powerIntervalFromScaled (107041121/214145600:ℚ) (2267361642924,2283139146310)⟩,⟨powerIntervalFromScaled (855088795914431291/1000000000000000000:ℚ) (7944957878652,7947687018345), powerIntervalFromScaled (35996709222540621/40000000000000000:ℚ) (8564495385530,8566476972667)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1299322709140,1311772548549), powerIntervalFromScaled (144618763/321218400:ℚ) (1812707984801,1827231634559)⟩,⟨powerIntervalFromScaled (228268696590888359/250000000000000000:ℚ) (8749127203606,8750872855464), powerIntervalFromScaled (246146997605152397/250000000000000000:ℚ) (9774344656061,9774677721303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131)⟩,⟨powerIntervalFromScaled (195874829551588359/250000000000000000:ℚ) (6987012134116,6990753047394), powerIntervalFromScaled (216607830745602397/250000000000000000:ℚ) (8100304565406,8102852814765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2267361642924,2283139146310), powerIntervalFromScaled (151167271/267682000:ℚ) (2943978360554,2960848781646)⟩,⟨powerIntervalFromScaled (199928267913713359/250000000000000000:ℚ) (7200512261109,7204043754893), powerIntervalFromScaled (221946024260552397/250000000000000000:ℚ) (8395344398233,8397536931724)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1812707984801,1827231634559), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (473209600760062769/500000000000000000:ℚ) (9222637935519,9223752231468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (408546530665162769/500000000000000000:ℚ) (7431636240496,7434930392108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2943978360554,2960848781646), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (416646081972412769/500000000000000000:ℚ) (7649145651796,7652206643297)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (674132563/803046000:ℚ) (6876547517642,6888590993863)⟩,⟨powerIntervalFromScaled (4388309006137/10000000000000:ℚ) (2980997520818,2986388885350), powerIntervalFromScaled (218720831242376059/250000000000000000:ℚ) (8216685857828,8219095673681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8470227211576,8476801223298)⟩,⟨powerIntervalFromScaled (1400049388351/5000000000000:ℚ) (1540388701731,1544696428571), powerIntervalFromScaled (182062388954851059/250000000000000000:ℚ) (6275134786312,6279501882338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192)⟩,⟨powerIntervalFromScaled (278968676101/1250000000000:ℚ) (1103685050515,1107322522193), powerIntervalFromScaled (182062388954851059/250000000000000000:ℚ) (6275134786312,6279501882338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6876547517642,6888590993863), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27906595810530687/40000000000000000:ℚ) (5891713853156,5896369092923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8470227211576,8476801223298), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (21531877034794687/40000000000000000:ℚ) (4024770316697,4030242686246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19249226225530687/40000000000000000:ℚ) (3413684436985,3419166430701)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (542772317540712221/1000000000000000000:ℚ) (4074037814450,4079503070017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (630685829790912221/1000000000000000000:ℚ) (5079589313174,5084728639961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (907007994163012221/1000000000000000000:ℚ) (8663836139267,8665691511425)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23322797579784,23415709025317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (302297708158503021/500000000000000000:ℚ) (4773821636005,4779094536054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111)⟩,⟨powerIntervalFromScaled (6285298626889451/200000000000000000:ℚ) (61915737207,62387524482), powerIntervalFromScaled (326527185598203021/500000000000000000:ℚ) (5346518783678,5351518979906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277), powerIntervalFromScaled (429021187/267682000:ℚ) (27311835475014,27440971536610)⟩,⟨powerIntervalFromScaled (61094976167529451/200000000000000000:ℚ) (1750571952920,1755132271985), powerIntervalFromScaled (503560833723153021/500000000000000000:ℚ) (10104669149358,10104826465004)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23322797579784,23415709025317), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25541796638991,25654492119498)⟩,⟨powerIntervalFromScaled (1732318768603169/7812500000000000:ℚ) (1093249701401,1096868337422), powerIntervalFromScaled (590362132777323051/1000000000000000000:ℚ) (4609590930777,4614923622676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369)⟩,⟨powerIntervalFromScaled (8430488257709551/31250000000000000:ℚ) (1458370350902,1462568178862), powerIntervalFromScaled (615727040764423051/1000000000000000000:ℚ) (4903537038878,4908756737912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27311835475014,27440971536610), powerIntervalFromScaled (1785548227/1070728000:ℚ) (29720551586078,29872927819995)⟩,⟨powerIntervalFromScaled (9697509248503213/15625000000000000:ℚ) (4961146404128,4966340825137), powerIntervalFromScaled (1012205702827023051/1000000000000000000:ℚ) (10179602658410,10179873595819)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25541796638991,25654492119498), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (149399831949437231/500000000000000000:ℚ) (1694648705759,1699145700176), powerIntervalFromScaled (690338952027335229/1000000000000000000:ℚ) (5801025978399,5805744014377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (161967281411387231/500000000000000000:ℚ) (1908204999593,1912929708241), powerIntervalFromScaled (690338952027335229/1000000000000000000:ℚ) (5801025978399,5805744014377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (29720551586078,29872927819995), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (358337579303787231/500000000000000000:ℚ) (6129126323987,6133607386855), powerIntervalFromScaled (1131609167504935229/1000000000000000000:ℚ) (11989146293340,11992398776872)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T10Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T10Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (322836769/535364000:ℚ) (3387773698402,3404952468057)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (170247623402962769/500000000000000000:ℚ) (2053264420818,2058123157005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1016120634210,1027036109666), powerIntervalFromScaled (221487453/428291200:ℚ) (2438514557529,2454648171503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (208396225182153021/500000000000000000:ℚ) (2763620819646,2768932023243)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3387773698402,3404952468057), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4319411184345,4336388380890)⟩,⟨powerIntervalFromScaled (16602069381910311/200000000000000000:ℚ) (258037348744,259450093230), powerIntervalFromScaled (23528815945895399/62500000000000000:ℚ) (2379729491454,2384835339606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2167528402938,2183070521725)⟩,⟨powerIntervalFromScaled (59668426565210311/200000000000000000:ℚ) (1690836917807,1695329496548), powerIntervalFromScaled (35781892223270399/62500000000000000:ℚ) (4406223462909,4411618055599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2438514557529,2454648171503), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3398951199151,3416134065561)⟩,⟨powerIntervalFromScaled (35007155688490311/200000000000000000:ℚ) (772302274876,775260718064), powerIntervalFromScaled (29461685576351649/62500000000000000:ℚ) (3311568252856,3317036653849)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4319411184345,4336388380890), powerIntervalFromScaled (1524218139/2141456000:ℚ) (4830624238526,4847076526341)⟩,⟨powerIntervalFromScaled (57146918056251073/250000000000000000:ℚ) (1143243205854,1146950751040), powerIntervalFromScaled (183277431093957383/500000000000000000:ℚ) (2288281238816,2293325039690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2167528402938,2183070521725), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2599757866747,2616175410758)⟩,⟨powerIntervalFromScaled (112919445945826073/250000000000000000:ℚ) (3110115304666,3115542958294), powerIntervalFromScaled (290871570164307383/500000000000000000:ℚ) (4511037824395,4516402223540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3398951199151,3416134065561), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3943186626563,3960371222368)⟩,⟨powerIntervalFromScaled (79314550655576073/250000000000000000:ℚ) (1850693031697,1855360106934), powerIntervalFromScaled (229300430353657383/500000000000000000:ℚ) (3180417233735,3185861258296)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524218139/2141456000:ℚ) (4830624238526,4847076526341), powerIntervalFromScaled (120138137/160609200:ℚ) (5372400917875,5388021374141)⟩,⟨powerIntervalFromScaled (16112144969022457/62500000000000000:ℚ) (1364193111121,1368256213948), powerIntervalFromScaled (388777507082712221/1000000000000000000:ℚ) (2495011510264,2500188118874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2599757866747,2616175410758), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156)⟩,⟨powerIntervalFromScaled (30468153600178707/62500000000000000:ℚ) (3479135467071,3484623765605), powerIntervalFromScaled (611864144260612221/1000000000000000000:ℚ) (4858397380370,4863636180764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3943186626563,3960371222368), powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172)⟩,⟨powerIntervalFromScaled (21365655468828707/62500000000000000:ℚ) (2065284858801,2070153998804), powerIntervalFromScaled (477521268279012221/1000000000000000000:ℚ) (3375087805825,3380565205590)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5372400917875,5388021374141), powerIntervalFromScaled (3281307341/4282912000:ℚ) (5654817641947,5669901662527)⟩,⟨powerIntervalFromScaled (12122807468793313/40000000000000000:ℚ) (1730359238210,1734896982106), powerIntervalFromScaled (183802152436712207/500000000000000000:ℚ) (2297914769880,2302965360640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3327150959102,3344304491540)⟩,⟨powerIntervalFromScaled (21425196152741313/40000000000000000:ℚ) (3995501531183,4000977701426), powerIntervalFromScaled (298718762128312207/500000000000000000:ℚ) (4691000720752,4696304846068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4840748229544,4857187478988)⟩,⟨powerIntervalFromScaled (15373664202949313/40000000000000000:ℚ) (2453290869147,2458442808040), powerIntervalFromScaled (225888850223562207/500000000000000000:ℚ) (3111126355448,3116554261208)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (3281307341/4282912000:ℚ) (5654817641947,5669901662527), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5944954583091,5959419007425)⟩,⟨powerIntervalFromScaled (307207613813503277/1000000000000000000:ℚ) (1765182892481,1769759312768), powerIntervalFromScaled (369950965428189741/1000000000000000000:ℚ) (2319503043395,2324568631228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3327150959102,3344304491540), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364)⟩,⟨powerIntervalFromScaled (542334299019603277/1000000000000000000:ℚ) (4069207423482,4074673416032), powerIntervalFromScaled (602717633712689741/1000000000000000000:ℚ) (4752049829709,4757331147485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4840748229544,4857187478988), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5161787142354,5177762754372)⟩,⟨powerIntervalFromScaled (385373239118803277/1000000000000000000:ℚ) (2462973546695,2468131304817), powerIntervalFromScaled (451357906668489741/1000000000000000000:ℚ) (3106879193357,3112306036680)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5944954583091,5959419007425), powerIntervalFromScaled (1359097149/1713164800:ℚ) (6092926065445,6107048860031)⟩,⟨powerIntervalFromScaled (161565953206640123/500000000000000000:ℚ) (1901261005211,1905978894274), powerIntervalFromScaled (355332595450856561/1000000000000000000:ℚ) (2186077665141,2191045648227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3726838758652,3744067628598)⟩,⟨powerIntervalFromScaled (279715014778290123/500000000000000000:ℚ) (4259087490854,4264518168886), powerIntervalFromScaled (590735525699156561/1000000000000000000:ℚ) (4613875815832,4619207057340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5161787142354,5177762754372), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5326430178854,5342131494525)⟩,⟨powerIntervalFromScaled (199811821481940123/500000000000000000:ℚ) (2597962910219,2603195971633), powerIntervalFromScaled (433649339524556561/1000000000000000000:ℚ) (2929417464481,2934792017304)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (1359097149/1713164800:ℚ) (6092926065445,6107048860031), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6242837055438,6256596658912)⟩,⟨powerIntervalFromScaled (64525342791885359/200000000000000000:ℚ) (1896894600096,1901608181583), powerIntervalFromScaled (354335564177435819/1000000000000000000:ℚ) (2177069885296,2182030848557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3726838758652,3744067628598), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794)⟩,⟨powerIntervalFromScaled (112004230974245359/200000000000000000:ℚ) (4265702383011,4271131599679), powerIntervalFromScaled (590944294856735819/1000000000000000000:ℚ) (4616272108780,4621602536577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5326430178854,5342131494525), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5493829835191,5509227922661)⟩,⟨powerIntervalFromScaled (79472717516905359/200000000000000000:ℚ) (2576400958560,2581622709343), powerIntervalFromScaled (430985152836535819/1000000000000000000:ℚ) (2903008917677,2908374339543)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6242837055438,6256596658912), powerIntervalFromScaled (20852199361/25697472000:ℚ) (6394690639654,6408065238159)⟩,⟨powerIntervalFromScaled (160668561933862803/500000000000000000:ℚ) (1885763160894,1890465692881), powerIntervalFromScaled (352552512174700487/1000000000000000000:ℚ) (2160990383037,2165938676858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4006751039057,4023911946723)⟩,⟨powerIntervalFromScaled (279876226505662803/500000000000000000:ℚ) (4262695111753,4268124994688), powerIntervalFromScaled (590291697946900487/1000000000000000000:ℚ) (4608782795737,4614115760517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5493829835191,5509227922661), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5663991697678,5679057171261)⟩,⟨powerIntervalFromScaled (197118965278762803/500000000000000000:ℚ) (2546675561562,2551881277043), powerIntervalFromScaled (427453234199400487/1000000000000000000:ℚ) (2868117066724,2873469873738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (20852199361/25697472000:ℚ) (6394690639654,6408065238159), powerIntervalFromScaled (878544601/1070728000:ℚ) (6548489874839,6561457404148)⟩,⟨powerIntervalFromScaled (79816438761183271/250000000000000000:ℚ) (1867927467231,1872612089852), powerIntervalFromScaled (349986373585627763/1000000000000000000:ℚ) (2137915993409,2142845793674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4006751039057,4023911946723), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531)⟩,⟨powerIntervalFromScaled (139656559851608271/250000000000000000:ℚ) (4250098071083,4255530710477), powerIntervalFromScaled (588780333645327763/1000000000000000000:ℚ) (4591453047996,4596791813486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5663991697678,5679057171261), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5836921284076,5851624309092)⟩,⟨powerIntervalFromScaled (97562266137583271/250000000000000000:ℚ) (2508901401134,2514085990836), powerIntervalFromScaled (423056267783227763/1000000000000000000:ℚ) (2824868243991,2830204533989)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6548489874839,6561457404148), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6704237788521,6716775936122)⟩,⟨powerIntervalFromScaled (158207663928578549/500000000000000000:ℚ) (1843472349073,1848132001343), powerIntervalFromScaled (13865607965258557/40000000000000000:ℚ) (2107946779057,2112852003626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4297486231157,4314479848409)⟩,⟨powerIntervalFromScaled (278322468314228549/500000000000000000:ℚ) (4227965531728,4233402879044), powerIntervalFromScaled (23456516941130557/40000000000000000:ℚ) (4564349591254,4569697233100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5836921284076,5851624309092), powerIntervalFromScaled (5402789353/6852659200:ℚ) (6012624045387,6026934342887)⟩,⟨powerIntervalFromScaled (192699743590328549/500000000000000000:ℚ) (2463220063831,2468377969365), powerIntervalFromScaled (16711882328310557/40000000000000000:ℚ) (2773414940595,2778730290796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6704237788521,6716775936122), powerIntervalFromScaled (431016251/513949440:ℚ) (6861937379608,6874023586743)⟩,⟨powerIntervalFromScaled (156394335801035329/500000000000000000:ℚ) (1812506870526,1817134208453), powerIntervalFromScaled (685034330052499/2000000000000000:ℚ) (2071206239851,2076080466401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4297486231157,4314479848409), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150)⟩,⟨powerIntervalFromScaled (276905540830685329/500000000000000000:ℚ) (4196373632024,4201817399586), powerIntervalFromScaled (1166384641525299/2000000000000000:ℚ) (4527560720345,4532920025945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (6012624045387,6026934342887), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6191105367577,6204992218952)⟩,⟨powerIntervalFromScaled (189845904190585329/500000000000000000:ℚ) (2409800553062,2414925647218), powerIntervalFromScaled (823357078679299/2000000000000000:ℚ) (2713936297629,2719225663516)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6861937379608,6874023586743), powerIntervalFromScaled (7261227871/8565824000:ℚ) (7021591618961,7033203082636)⟩,⟨powerIntervalFromScaled (77097183224417389/250000000000000000:ℚ) (1775164665000,1779751981162), powerIntervalFromScaled (6752411660634439/20000000000000000:ℚ) (2027841656304,2032678041690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4599094054384,4615817070579)⟩,⟨powerIntervalFromScaled (137531833525842389/250000000000000000:ℚ) (4155420449437,4160872010905), powerIntervalFromScaled (11582430398966439/20000000000000000:ℚ) (4481196389463,4486569758778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6191105367577,6204992218952), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6372370573232,6385802824714)⟩,⟨powerIntervalFromScaled (93282189672467389/250000000000000000:ℚ) (2348839972574,2353925459758), powerIntervalFromScaled (8094075684696439/20000000000000000:ℚ) (2646638750592,2651896366143)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (7021591618961,7033203082636), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7183203449963,7194317124913)⟩,⟨powerIntervalFromScaled (303218585150267501/1000000000000000000:ℚ) (1731604432190,1736143576976), powerIntervalFromScaled (331953911859939759/1000000000000000000:ℚ) (1978024576602,1982815777923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4599094054384,4615817070579), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879)⟩,⟨powerIntervalFromScaled (545596485453667501/1000000000000000000:ℚ) (4105226154314,4110686446054), powerIntervalFromScaled (574203668317639759/1000000000000000000:ℚ) (4425388379905,4430777727247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6372370573232,6385802824714), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6556424923147,6569370990206)⟩,⟨powerIntervalFromScaled (365713198620967501/1000000000000000000:ℚ) (2280564399912,2285602718124), powerIntervalFromScaled (396876016432839759/1000000000000000000:ℚ) (2571756843362,2576976122804)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7183203449963,7194317124913), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7346775789058,7357368389675)⟩,⟨powerIntervalFromScaled (297281439294510653/1000000000000000000:ℚ) (1682010612321,1686492917087), powerIntervalFromScaled (325520770172100639/1000000000000000000:ℚ) (1921951461041,1926689558627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4911622869318,4927968085812)⟩,⟨powerIntervalFromScaled (540221469680810653/1000000000000000000:ℚ) (4045933248906,4051402672290), powerIntervalFromScaled (568442078542900639/1000000000000000000:ℚ) (4360290548586,4365697205436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6556424923147,6569370990206), powerIntervalFromScaled (28501138849/34263296000:ℚ) (6743273617859,6755701489497)⟩,⟨powerIntervalFromScaled (357448129312310653/1000000000000000000:ℚ) (2205229974725,2210212699316), powerIntervalFromScaled (388198622853700639/1000000000000000000:ℚ) (2489554233109,2494727674411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7346775789058,7357368389675), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7512311526279,7522359528515)⟩,⟨powerIntervalFromScaled (290580656042115839/1000000000000000000:ℚ) (1626594258903,1631010461377), powerIntervalFromScaled (159162475747024833/500000000000000000:ℚ) (1859844502632,1864520925241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4911622869318,4927968085812), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844)⟩,⟨powerIntervalFromScaled (534005375309215839/1000000000000000000:ℚ) (3977706896242,3983185220910), powerIntervalFromScaled (280920121734024833/500000000000000000:ℚ) (4286079162128,4291503781029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28501138849/34263296000:ℚ) (6743273617859,6755701489497), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6932921799119,6944799042068)⟩,⟨powerIntervalFromScaled (348336704686815839/1000000000000000000:ℚ) (2123124234364,2128041983926), powerIntervalFromScaled (189337584306974833/500000000000000000:ℚ) (2400324913830,2405444004235)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7512311526279,7522359528515), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7849284626241,7858171915061)⟩,⟨powerIntervalFromScaled (66557971333714921/250000000000000000:ℚ) (1430306503984,1434465163810), powerIntervalFromScaled (318411637730834721/1000000000000000000:ℚ) (1860588803624,1865265983503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687)⟩,⟨powerIntervalFromScaled (127598148243064921/250000000000000000:ℚ) (3721947657495,3727443548225), powerIntervalFromScaled (562443049448734721/1000000000000000000:ℚ) (4292838419399,4298261481186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6932921799119,6944799042068), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7320636902825,7331313919921)⟩,⟨powerIntervalFromScaled (79729421212214921/250000000000000000:ℚ) (1864935698205,1869617291839), powerIntervalFromScaled (376350610446834721/1000000000000000000:ℚ) (2378703633592,2383808815205)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7849284626241,7858171915061), powerIntervalFromScaled (397992053/428291200:ℚ) (8546915950362,8553189234848)⟩,⟨powerIntervalFromScaled (53378389505948941/250000000000000000:ℚ) (1034193321740,1037702511717), powerIntervalFromScaled (12455956361548621/40000000000000000:ℚ) (1800685157005,1805299950451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6092145502241,6106270143272)⟩,⟨powerIntervalFromScaled (114551366795348941/250000000000000000:ℚ) (3176388620248,3181831769854), powerIntervalFromScaled (22249112445820621/40000000000000000:ℚ) (4223310654616,4228748970114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7320636902825,7331313919921), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8129880982195,8137750212859)⟩,⟨powerIntervalFromScaled (63764365055673941/250000000000000000:ℚ) (1342963892990,1346995306915), powerIntervalFromScaled (14570547255212621/40000000000000000:ℚ) (2267293961132,2272322759657)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8546915950362,8553189234848), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9276273700995,9279530728813)⟩,⟨powerIntervalFromScaled (41961219234538359/250000000000000000:ℚ) (726131328426,728979992151), powerIntervalFromScaled (64957166574602397/250000000000000000:ℚ) (1380041855862,1384128293686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6092145502241,6106270143272), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311)⟩,⟨powerIntervalFromScaled (102950115797088359/250000000000000000:ℚ) (2715117501902,2720407402629), powerIntervalFromScaled (126326427777627397/250000000000000000:ℚ) (3667564649487,3673060951660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8129880982195,8137750212859), powerIntervalFromScaled (814772927/856582400:ℚ) (8984467217880,8988964265730)⟩,⟨powerIntervalFromScaled (49225380811613359/250000000000000000:ℚ) (918143605468,921422736469), powerIntervalFromScaled (75383040778777397/250000000000000000:ℚ) (1717470729831,1721993894820)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9276273700995,9279530728813), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (15579523780468081/500000000000000000:ℚ) (61142993448,61610047725), powerIntervalFromScaled (100031314950362769/500000000000000000:ℚ) (939885351964,943209176044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (222455532463162769/500000000000000000:ℚ) (3041888261145,3047297758295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8984467217880,8988964265730), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (15579523780468081/500000000000000000:ℚ) (61142993448,61610047725), powerIntervalFromScaled (114621639106112769/500000000000000000:ℚ) (1148064744080,1151780688758)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (762740155741/2500000000000:ℚ) (1747382810216,1751939590672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15051159005506,15080078612308)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (950794653077/2500000000000:ℚ) (2415641639274,2420770406588)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16235705280057,16272687586657)⟩,⟨powerIntervalFromScaled (81546624976178549/500000000000000000:ℚ) (696125630195,698900611005), powerIntervalFromScaled (441531549024434721/1000000000000000000:ℚ) (3007995015526,3013394646601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117), powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249457519365334721/1000000000000000000:ℚ) (1299859496103,1303825015713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15051159005506,15080078612308), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17441374586583,17486983136184)⟩,⟨powerIntervalFromScaled (118914411009978549/500000000000000000:ℚ) (1211799892330,1215624070036), powerIntervalFromScaled (562961103977134721/1000000000000000000:ℚ) (4298650077704,4304071787972)⟩⟩]

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16235705280057,16272687586657), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16739000924282,16779534435670)⟩,⟨powerIntervalFromScaled (165167087844662803/500000000000000000:ℚ) (1963858005328,1968636017223), powerIntervalFromScaled (412028881118027763/1000000000000000000:ℚ) (2717330868044,2722621768898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066), powerIntervalFromScaled (61962960739/51394944000:ℚ) (14892961176721,14920836621923)⟩,⟨powerIntervalFromScaled (69768676316012803/500000000000000000:ℚ) (553524328053,555921067809), powerIntervalFromScaled (226159099743327763/1000000000000000000:ℚ) (1125439307115,1129115572049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17441374586583,17486983136184), powerIntervalFromScaled (22616024897/17131648000:ℚ) (18068183361379,18118434093987)⟩,⟨powerIntervalFromScaled (225450553170962803/500000000000000000:ℚ) (3102259732997,3107685410908), powerIntervalFromScaled (545918846949727763/1000000000000000000:ℚ) (4108790941795,4114250643602)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16739000924282,16779534435670), powerIntervalFromScaled (331943657/256974720:ℚ) (17250455293823,17294670877703)⟩,⟨powerIntervalFromScaled (176178442422290123/500000000000000000:ℚ) (2159228542071,2164175436851), powerIntervalFromScaled (437715258492235819/1000000000000000000:ℚ) (2969867533332,2975255383791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (14892961176721,14920836621923), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15469800595433,15501521083520)⟩,⟨powerIntervalFromScaled (83876455044240123/500000000000000000:ℚ) (725546743974,728393990154), powerIntervalFromScaled (258400279073935819/1000000000000000000:ℚ) (1368907770893,1372977844000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22616024897/17131648000:ℚ) (18068183361379,18118434093987), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18706745252384,18761830974704)⟩,⟨powerIntervalFromScaled (242637564277140123/500000000000000000:ℚ) (3455927115625,3461413390699), powerIntervalFromScaled (584431268192335819/1000000000000000000:ℚ) (4541701929422,4547056804202)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17250455293823,17294670877703), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17770083389775,17818113328072)⟩,⟨powerIntervalFromScaled (372815043938303277/1000000000000000000:ℚ) (2345938565634,2351022109287), powerIntervalFromScaled (461864062430089741/1000000000000000000:ℚ) (3213727782296,3219178750313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15469800595433,15501521083520), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16058282277645,16094030173999)⟩,⟨powerIntervalFromScaled (194749574099303277/1000000000000000000:ℚ) (903436050140,906684512123), powerIntervalFromScaled (289455747022789741/1000000000000000000:ℚ) (1617349415569,1621754318409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18706745252384,18761830974704), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19357085200880,19417201081019)⟩,⟨powerIntervalFromScaled (518444039794403277/1000000000000000000:ℚ) (3808545159278,3814037953261), powerIntervalFromScaled (621772837724789741/1000000000000000000:ℚ) (4974451965772,4979640406189)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (31/64:ℚ) (2119770678262,2135192637595)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17770083389775,17818113328072), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18032967223099,18082954382186)⟩,⟨powerIntervalFromScaled (81706960085709889/200000000000000000:ℚ) (2683536383032,2688811718954), powerIntervalFromScaled (228879917439762207/500000000000000000:ℚ) (3171850086343,3177292241107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16058282277645,16094030173999), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16356897283344,16394728051400)⟩,⟨powerIntervalFromScaled (47470937843109889/200000000000000000:ℚ) (1208251531279,1212069817552), powerIntervalFromScaled (144468600900462207/500000000000000000:ℚ) (1613093526291,1617493200788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19357085200880,19417201081019), powerIntervalFromScaled (47091039899/34263296000:ℚ) (19686679645247,19749384522420)⟩,⟨powerIntervalFromScaled (113446996307809889/200000000000000000:ℚ) (4346691156506,4352101246976), powerIntervalFromScaled (312201424451462207/500000000000000000:ℚ) (5005402383160,5010576706758)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2119770678262,2135192637595), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18032967223099,18082954382186), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (16719083011297313/40000000000000000:ℚ) (2775171131921,2780487220186), powerIntervalFromScaled (234126690450686261/500000000000000000:ℚ) (3279269646782,3284732776504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16356897283344,16394728051400), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (10014803252277313/40000000000000000:ℚ) (1306853074363,1310829428573), powerIntervalFromScaled (151552437552786261/500000000000000000:ℚ) (1730650278793,1735188350240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47091039899/34263296000:ℚ) (19686679645247,19749384522420), powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426)⟩,⟨powerIntervalFromScaled (23333932699889313/40000000000000000:ℚ) (4529340474419,4534699225997), powerIntervalFromScaled (320861357112836261/500000000000000000:ℚ) (5210749399818,5215822911795)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (33/64:ℚ) (2423230279069,2439334439408)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18564883638842,18618886194421)⟩,⟨powerIntervalFromScaled (26688668607756203/62500000000000000:ℚ) (2863833598294,2869184813121), powerIntervalFromScaled (478348550377412221/1000000000000000000:ℚ) (3383683624499,3389162104157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (131733679919/102789888000:ℚ) (16962892036126,17005028425975)⟩,⟨powerIntervalFromScaled (16441998309849953/62500000000000000:ℚ) (1405429701342,1409552953296), powerIntervalFromScaled (316962773532812221/1000000000000000000:ℚ) (1848161143281,1852825620501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20354732685268,20422764837610)⟩,⟨powerIntervalFromScaled (37446967160162453/62500000000000000:ℚ) (4710789918393,4716086779735), powerIntervalFromScaled (658736414696312221/1000000000000000000:ℚ) (5415016453118,5419977699687)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2423230279069,2439334439408), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18564883638842,18618886194421), powerIntervalFromScaled (1017399767/755808000:ℚ) (18833919859885,18889980935576)⟩,⟨powerIntervalFromScaled (435657422648277249/1000000000000000000:ℚ) (2949372864500,2954754081039), powerIntervalFromScaled (488042838217267939/1000000000000000000:ℚ) (3484930072405,3490418840030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (16962892036126,17005028425975), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17270278274805,17314638026071)⟩,⟨powerIntervalFromScaled (275458262376677249/1000000000000000000:ℚ) (1503734640268,1507994081449), powerIntervalFromScaled (330508547266767939/1000000000000000000:ℚ) (1965381534633,1970160972281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20354732685268,20422764837610), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20693197303047,20763968306325)⟩,⟨powerIntervalFromScaled (614642327290877249/1000000000000000000:ℚ) (4890848216709,4896073348066), powerIntervalFromScaled (675441575292167939/1000000000000000000:ℚ) (5618004158698,5622842450104)⟩⟩])

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (69/128:ℚ) (2665064468265,2681583519828)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18833919859885,18889980935576), powerIntervalFromScaled (23138685073/17131648000:ℚ) (18969208264365,19026311380486)⟩,⟨powerIntervalFromScaled (113325623510254067/250000000000000000:ℚ) (3126568669919,3132000365722), powerIntervalFromScaled (241824263838998657/500000000000000000:ℚ) (3438918059188,3444402703618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17270278274805,17314638026071), powerIntervalFromScaled (266813542027/205579776000:ℚ) (17425070017978,17470559220348)⟩,⟨powerIntervalFromScaled (74234583883254067/250000000000000000:ℚ) (1679158717864,1683637688194), powerIntervalFromScaled (164036655832098657/500000000000000000:ℚ) (1944138473439,1948897871491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20693197303047,20763968306325), powerIntervalFromScaled (19356933189/13705318400:ℚ) (20863540443690,20935699800249)⟩,⟨powerIntervalFromScaled (159807559589304067/250000000000000000:ℚ) (5181036020151,5186124878103), powerIntervalFromScaled (337293684827148657/500000000000000000:ℚ) (5607566755558,5612411639496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2665064468265,2681583519828), powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178)⟩ ![
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (18969208264365,19026311380486), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19105010497591,19163164202780)⟩,⟨powerIntervalFromScaled (228709953756339559/500000000000000000:ℚ) (3168389496635,3173830886326), powerIntervalFromScaled (97617953051244843/200000000000000000:ℚ) (3485422490283,3490911297107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (266813542027/205579776000:ℚ) (17425070017978,17470559220348), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17580594709595,17627225260259)⟩,⟨powerIntervalFromScaled (151503041436989559/500000000000000000:ℚ) (1729821438809,1734358577246), powerIntervalFromScaled (66899174200824843/200000000000000000:ℚ) (2000322586608,2005134241215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19356933189/13705318400:ℚ) (20863540443690,20935699800249), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21034624633514,21108185009035)⟩,⟨powerIntervalFromScaled (323426562722589559/500000000000000000:ℚ) (5272080791124,5277121829565), powerIntervalFromScaled (136518369176344843/200000000000000000:ℚ) (5705614899218,5710396717986)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178), powerIntervalFromScaled (71/128:ℚ) (2833110614450,2849856861385)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19105010497591,19163164202780), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19241326783324,19300539647447)⟩,⟨powerIntervalFromScaled (92287108271514987/200000000000000000:ℚ) (3209347145767,3214797230216), powerIntervalFromScaled (15388414574988711/31250000000000000:ℚ) (3531053943200,3536545933679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17580594709595,17627225260259), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17736852747261,17784636580949)⟩,⟨powerIntervalFromScaled (61798792511594987/200000000000000000:ℚ) (1780286493596,1784879368035), powerIntervalFromScaled (10651217492182461/31250000000000000:ℚ) (2056310893791,2061172276656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21034624633514,21108185009035), powerIntervalFromScaled (97528261987/68526592000:ℚ) (21206450241978,21281424337372)⟩,⟨powerIntervalFromScaled (130879390989974987/200000000000000000:ℚ) (5362678634203,5367669758895), powerIntervalFromScaled (1348667451937771/1953125000000000:ℚ) (5803233783195,5807950315380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2833110614450,2849856861385), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19241326783324,19300539647447), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19378157344677,19438437958769)⟩,⟨powerIntervalFromScaled (29084320953178707/62500000000000000:ℚ) (3249425385986,3254883222855), powerIntervalFromScaled (9933334899919759/20000000000000000:ℚ) (3575795162465,3581289419566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17736852747261,17784636580949), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012)⟩,⟨powerIntervalFromScaled (19681358227784957/62500000000000000:ℚ) (1830528437968,1835174677799), powerIntervalFromScaled (6942046214405759/20000000000000000:ℚ) (2112077521949,2116986171482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528261987/68526592000:ℚ) (21206450241978,21281424337372), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21379017637315,21455418188618)⟩,⟨powerIntervalFromScaled (41366342569766207/62500000000000000:ℚ) (5452808034179,5457747236950), powerIntervalFromScaled (13967295359617759/20000000000000000:ℚ) (5900401073015,5905050187563)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (73/128:ℚ) (3006641070591,3023572987447)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19378157344677,19438437958769), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19515502404113,19576859380332)⟩,⟨powerIntervalFromScaled (469160432246289257/1000000000000000000:ℚ) (3288608427583,3294073130046), powerIntervalFromScaled (250400959327807383/500000000000000000:ℚ) (3619629329844,3625124996969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18051570443974,18101696797497)⟩,⟨powerIntervalFromScaled (320729150492689257/1000000000000000000:ℚ) (1880522542371,1885219838354), powerIntervalFromScaled (176642830186057383/500000000000000000:ℚ) (2167597277955,2172550799073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21379017637315,21455418188618), powerIntervalFromScaled (98271858029/68526592000:ℚ) (21552327186536,21630166964811)⟩,⟨powerIntervalFromScaled (669246461510089257/1000000000000000000:ℚ) (5542447855227,5547333213233), powerIntervalFromScaled (353066338551757383/500000000000000000:ℚ) (5997094810193,6001674465695)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (3006641070591,3023572987447), powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19515502404113,19576859380332), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19653362183457,19715804155025)⟩,⟨powerIntervalFromScaled (472869178686935683/1000000000000000000:ℚ) (3326880915545,3332351650984), powerIntervalFromScaled (504834508613023521/1000000000000000000:ℚ) (3662540057559,3668036337263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18051570443974,18101696797497), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18210030891085,18261346555921)⟩,⟨powerIntervalFromScaled (326475982673035683/1000000000000000000:ℚ) (1930244760348,1934990864410), powerIntervalFromScaled (359388748702623521/1000000000000000000:ℚ) (2222845620034,2227841683898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (21552327186536,21630166964811), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21726379255444,21805671066679)⟩,⟨powerIntervalFromScaled (676551656929235683/1000000000000000000:ℚ) (5631577331806,5636407006782), powerIntervalFromScaled (713821199778423521/1000000000000000000:ℚ) (6093293403415,6097801647382)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293), powerIntervalFromScaled (75/128:ℚ) (3185677209831,3202751591523)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19653362183457,19715804155025), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19791736903895,19855272525047)⟩,⟨powerIntervalFromScaled (476475124121242813/1000000000000000000:ℚ) (3364227923059,3369703911751), powerIntervalFromScaled (508764239632064557/1000000000000000000:ℚ) (3704511381906,3710007534592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18210030891085,18261346555921), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18369226260393,18421743320283)⟩,⟨powerIntervalFromScaled (332141994884042813/1000000000000000000:ℚ) (1979671699400,1984464424374), powerIntervalFromScaled (365411319155664557/1000000000000000000:ℚ) (2277798631327,2282834975025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21726379255444,21805671066679), powerIntervalFromScaled (99015454071/68526592000:ℚ) (21901174208638,21981930893645)⟩,⟨powerIntervalFromScaled (683776831319942813/1000000000000000000:ℚ) (5720176060020,5724948297518), powerIntervalFromScaled (721430076491864557/1000000000000000000:ℚ) (6188975620129,6193410588252)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3185677209831,3202751591523), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19791736903895,19855272525047), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19930626785979,19995264731911)⟩,⟨powerIntervalFromScaled (47997802122060681/100000000000000000:ℚ) (3400634945401,3406115459184), powerIntervalFromScaled (512590839915667961/1000000000000000000:ℚ) (3745527757253,3751023099860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18369226260393,18421743320283), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073)⟩,⟨powerIntervalFromScaled (33772695687040681/100000000000000000:ℚ) (2028780594071,2033617813371), powerIntervalFromScaled (371353118531867961/1000000000000000000:ℚ) (2332432995417,2337507421592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (21901174208638,21981930893645), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22076712409524,22158946843845)⟩,⟨powerIntervalFromScaled (69092175169490681/100000000000000000:ℚ) (5808223989391,5812937118001), powerIntervalFromScaled (728959051109067961/1000000000000000000:ℚ) (6284120578572,6288480493977)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (77/128:ℚ) (3370239907409,3387411903071)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19930626785979,19995264731911), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20070032049629,20135781016448)⟩,⟨powerIntervalFromScaled (483377625700486401/1000000000000000000:ℚ) (3436087894194,3441572255126), powerIntervalFromScaled (516314041018509283/1000000000000000000:ℚ) (3785574050394,3791067955064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18689823326320,18744779575285)⟩,⟨powerIntervalFromScaled (343230641344886401/1000000000000000000:ℚ) (2077549281041,2082428928290), powerIntervalFromScaled (377213896902209283/1000000000000000000:ℚ) (2386725973598,2391836350033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22076712409524,22158946843845), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22252994220325,22336719314125)⟩,⟨powerIntervalFromScaled (697986188054986401/1000000000000000000:ℚ) (5895701415024,5900353845596), powerIntervalFromScaled (736407870786209283/1000000000000000000:ℚ) (6378707740148,6382990912628)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3370239907409,3387411903071), powerIntervalFromScaled (155/256:ℚ) (3417246507449,3434435708888)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20070032049629,20135781016448), powerIntervalFromScaled (142790918509/102789888000:ℚ) (20139928018096,20206235762918)⟩,⟨powerIntervalFromScaled (61501915563413641/125000000000000000:ℚ) (3526693015449,3532184739901), powerIntervalFromScaled (512874992173194479/1000000000000000000:ℚ) (3748579265362,3754074520811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18689823326320,18744779575285), powerIntervalFromScaled (4420710265/3289276416:ℚ) (18770432527699,18826006183890)⟩,⟨powerIntervalFromScaled (44249306522051141/125000000000000000:ℚ) (2173990803761,2178949354714), powerIntervalFromScaled (374852034270394479/1000000000000000000:ℚ) (2364798189801,2369894271192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22252994220325,22336719314125), powerIntervalFromScaled (199889898247/137053184000:ℚ) (22341414092314,22425889367962)⟩,⟨powerIntervalFromScaled (88788942697113641/125000000000000000:ℚ) (6049319984343,6053861154602), powerIntervalFromScaled (734840352677594479/1000000000000000000:ℚ) (6358765477001,6363065004669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (155/256:ℚ) (3417246507449,3434435708888), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (142790918509/102789888000:ℚ) (20139928018096,20206235762918), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20209952914142,20276821618812)⟩,⟨powerIntervalFromScaled (493663293092198723/1000000000000000000:ℚ) (3544064775368,3549557511791), powerIntervalFromScaled (514632690482683719/1000000000000000000:ℚ) (3767472802877,3772967436237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4420710265/3289276416:ℚ) (18770432527699,18826006183890), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18851225799852,18907419916425)⟩,⟨powerIntervalFromScaled (356713744052498723/1000000000000000000:ℚ) (2198575405232,2203553036095), powerIntervalFromScaled (377692520243983719/1000000000000000000:ℚ) (2391177436825,2396290678393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (199889898247/137053184000:ℚ) (22341414092314,22425889367962), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22430020002082,22515248700061)⟩,⟨powerIntervalFromScaled (713811900513998723/1000000000000000000:ℚ) (6093176756126,6097685088063), powerIntervalFromScaled (738475398607583719/1000000000000000000:ℚ) (6405041712045,6409303144879)⟩⟩]))

private theorem secondRRLLRRLChecked : secondRRLLRRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (157/256:ℚ) (3512301024593,3529515825578)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20209952914142,20276821618812), powerIntervalFromScaled (28651332127/20557977600:ℚ) (20280106765081,20347538614042)⟩,⟨powerIntervalFromScaled (247642660639797259/500000000000000000:ℚ) (3561189696893,3566683306470), powerIntervalFromScaled (4034096654010009/7812500000000000:ℚ) (3786116332667,3791610213510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18851225799852,18907419916425), powerIntervalFromScaled (554819571251/411159552000:ℚ) (18932203191037,18989020825724)⟩,⟨powerIntervalFromScaled (179706304925297259/500000000000000000:ℚ) (2223062494119,2228058720906), powerIntervalFromScaled (5945509263773143/15625000000000000:ℚ) (2417459410631,2422589316740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22430020002082,22515248700061), powerIntervalFromScaled (200633494289/137053184000:ℚ) (22518811994577,22604797359671)⟩,⟨powerIntervalFromScaled (358646015036797259/500000000000000000:ℚ) (6136880280573,6141355420476), powerIntervalFromScaled (23190320196130661/31250000000000000:ℚ) (6451166988312,6455389954269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (157/256:ℚ) (3512301024593,3529515825578), powerIntervalFromScaled (79/128:ℚ) (3560349565092,3577572710393)⟩ ![
    ⟨⟨powerIntervalFromScaled (28651332127/20557977600:ℚ) (20280106765081,20347538614042), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20350389598189,20418386778480)⟩,⟨powerIntervalFromScaled (496881379529791783/1000000000000000000:ℚ) (3578066156193,3583560505966), powerIntervalFromScaled (518070003605671983/1000000000000000000:ℚ) (3804508128928,3810001133124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (554819571251/411159552000:ℚ) (18932203191037,18989020825724), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19013364749428,19070808964529)⟩,⟨powerIntervalFromScaled (362091022125391783/1000000000000000000:ℚ) (2247449506073,2252463852250), powerIntervalFromScaled (383312222210571983/1000000000000000000:ℚ) (2443641474904,2448787557777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (200633494289/137053184000:ℚ) (22518811994577,22604797359671), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22607790114673,22694535395962)⟩,⟨powerIntervalFromScaled (720751902479391783/1000000000000000000:ℚ) (6180428209972,6184869814185), powerIntervalFromScaled (745684865353871983/1000000000000000000:ℚ) (6497138870972,6501323008474)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3560349565092,3577572710393), powerIntervalFromScaled (159/256:ℚ) (3608746039629,3625974526168)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20350389598189,20418386778480), powerIntervalFromScaled (47907467587/34263296000:ℚ) (20420801440705,20489366141958)⟩,⟨powerIntervalFromScaled (62306429809682601/125000000000000000:ℚ) (3594692554196,3600187516980), powerIntervalFromScaled (129937388522485063/250000000000000000:ℚ) (3822646490583,3828138500209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19013364749428,19070808964529), powerIntervalFromScaled (557050359377/411159552000:ℚ) (19094710523115,19152784385489)⟩,⟨powerIntervalFromScaled (45593619200170101/125000000000000000:ℚ) (2271733909144,2276765905596), powerIntervalFromScaled (96522844610760063/250000000000000000:ℚ) (2469721025207,2474882804888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22607790114673,22694535395962), powerIntervalFromScaled (201377090331/137053184000:ℚ) (22696954407174,22784462858026)⟩,⟨powerIntervalFromScaled (90523936265732601/125000000000000000:ℚ) (6223818216513,6228225951387), powerIntervalFromScaled (187314806424185063/250000000000000000:ℚ) (6542954945085,6547099902971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (159/256:ℚ) (3608746039629,3625974526168), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (47907467587/34263296000:ℚ) (20420801440705,20489366141958), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20491342319827,20560476734264)⟩,⟨powerIntervalFromScaled (124998867232401073/250000000000000000:ℚ) (3611067316458,3616562770752), powerIntervalFromScaled (521402991283477299/1000000000000000000:ℚ) (3840529741148,3846020644403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (557050359377/411159552000:ℚ) (19094710523115,19152784385489), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166)⟩,⟨powerIntervalFromScaled (91846594292651073/250000000000000000:ℚ) (2295913203236,2300962388230), powerIntervalFromScaled (388850031973677299/1000000000000000000:ℚ) (2495695488461,2500872492782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201377090331/137053184000:ℚ) (22696954407174,22784462858026), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22786304916811,22874579794879)⟩,⟨powerIntervalFromScaled (181902691394126073/250000000000000000:ℚ) (6267047992101,6271421533942), powerIntervalFromScaled (752813297344977299/1000000000000000000:ℚ) (6588612815423,6592718252897)⟩⟩]))

private theorem secondRRLLRRRChecked : secondRRLLRRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split secondRRLLRRL secondRRLLRRR

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLLRRLChecked secondRRLLRRRChecked

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (161/256:ℚ) (3706584019003,3723814081167)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20491342319827,20560476734264), powerIntervalFromScaled (144188144887/102789888000:ℚ) (20562012262716,20631718585145)⟩,⟨powerIntervalFromScaled (501513441863578577/1000000000000000000:ℚ) (3627188893031,3632684722932), powerIntervalFromScaled (32689392718064149/62500000000000000:ℚ) (3858156228609,3863645919726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166), powerIntervalFromScaled (559281147503/411159552000:ℚ) (19257954908316,19317297284028)⟩,⟨powerIntervalFromScaled (370003265891178577/1000000000000000000:ℚ) (2319984919578,2325050838727), powerIntervalFromScaled (24474259586082899/62500000000000000:ℚ) (2521562322435,2526754086977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22786304916811,22874579794879), powerIntervalFromScaled (202120686373/137053184000:ℚ) (22875841688244,22964886255455)⟩,⟨powerIntervalFromScaled (731009701561978577/1000000000000000000:ℚ) (6310115248165,6314454283183), powerIntervalFromScaled (47271690657501649/62500000000000000:ℚ) (6634110106272,6638175692851)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (161/256:ℚ) (3706584019003,3723814081167), powerIntervalFromScaled (81/128:ℚ) (3756026133808,3773252381829)⟩ ![
    ⟨⟨powerIntervalFromScaled (144188144887/102789888000:ℚ) (20562012262716,20631718585145), powerIntervalFromScaled (962806773/685265920:ℚ) (20632811296493,20703091724306)⟩,⟨powerIntervalFromScaled (503005328425125499/1000000000000000000:ℚ) (3643055758341,3648551853456), powerIntervalFromScaled (524631399191650693/1000000000000000000:ℚ) (3875524325284,3881012704445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559281147503/411159552000:ℚ) (19257954908316,19317297284028), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19339853615591,19399834866455)⟩,⟨powerIntervalFromScaled (372599592985125499/1000000000000000000:ℚ) (2343946620214,2349028826443), powerIntervalFromScaled (394305713406550693/1000000000000000000:ℚ) (2547319015250,2552525083308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (202120686373/137053184000:ℚ) (22875841688244,22964886255455), powerIntervalFromScaled (101246242197/68526592000:ℚ) (22965564766059,23055382288614)⟩,⟨powerIntervalFromScaled (734388270977925499/1000000000000000000:ℚ) (6353017715466,6357321939721), powerIntervalFromScaled (759860455622450693/1000000000000000000:ℚ) (6679444461245,6683469876712)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3756026133808,3773252381829), powerIntervalFromScaled (163/256:ℚ) (3805817402624,3823036736366)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20632811296493,20703091724306), powerIntervalFromScaled (144653887013/102789888000:ℚ) (20703739448245,20774596181413)⟩,⟨powerIntervalFromScaled (252235549963021273/500000000000000000:ℚ) (3658666411063,3664162666419), powerIntervalFromScaled (32887894191119103/62500000000000000:ℚ) (3892632427726,3898119400969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19339853615591,19399834866455), powerIntervalFromScaled (561511935629/411159552000:ℚ) (19421936729687,19482559940736)⟩,⟨powerIntervalFromScaled (187587665917921273/500000000000000000:ℚ) (2367795897506,2372893951009), powerIntervalFromScaled (24812667686887853/62500000000000000:ℚ) (2572963084914,2578183007454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (22965564766059,23055382288614), powerIntervalFromScaled (40572856483/27410636800:ℚ) (23055474194773,23146067943137)⟩,⟨powerIntervalFromScaled (368873223441321273/500000000000000000:ℚ) (6395753143913,6400022263267), powerIntervalFromScaled (47709592701894103/62500000000000000:ℚ) (6724613543113,6728598477462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (163/256:ℚ) (3805817402624,3823036736366), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (144653887013/102789888000:ℚ) (20703739448245,20774596181413), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20774796745017,20846231986089)⟩,⟨powerIntervalFromScaled (101182145568573157/200000000000000000:ℚ) (3674019374012,3679515689970), powerIntervalFromScaled (16492342997887317/31250000000000000:ℚ) (3909478956584,3914964435719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561511935629/411159552000:ℚ) (19421936729687,19482559940736), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19504204298275,19565472559073)⟩,⟨powerIntervalFromScaled (75546091197413157/200000000000000000:ℚ) (2391530373662,2396643841864), powerIntervalFromScaled (12489969788462317/31250000000000000:ℚ) (2598492078853,2603725414480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40572856483/27410636800:ℚ) (23055474194773,23146067943137), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23145570018833,23236943267731)⟩,⟨powerIntervalFromScaled (148216840499133157/200000000000000000:ℚ) (6438319302388,6442553032449), powerIntervalFromScaled (23963315753018567/31250000000000000:ℚ) (6769615033618,6773559187006)⟩⟩]))

private theorem secondRRLRLLLChecked : secondRRLRLLL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (165/256:ℚ) (3906448604471,3923644713417)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20774796745017,20846231986089), powerIntervalFromScaled (48373209713/34263296000:ℚ) (20845983213818,20917999167917)⟩,⟨powerIntervalFromScaled (507324183814378327/1000000000000000000:ℚ) (3689113194024,3694609476188), powerIntervalFromScaled (66159671854575069/125000000000000000:ℚ) (3926062356505,3931546259023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19504204298275,19565472559073), powerIntervalFromScaled (112748544751/82231910400:ℚ) (19586656368948,19648572773575)⟩,⟨powerIntervalFromScaled (380264939140178327/1000000000000000000:ℚ) (2415147700267,2420276157786), powerIntervalFromScaled (50291841925300069/125000000000000000:ℚ) (2623903573475,2629149888385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23145570018833,23236943267731), powerIntervalFromScaled (203607878457/137053184000:ℚ) (23235852282611,23328008311021)⟩,⟨powerIntervalFromScaled (744401511195978327/1000000000000000000:ℚ) (6480713978575,6484912044647), powerIntervalFromScaled (96284786143375069/125000000000000000:ℚ) (6814446633301,6818349715996)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (165/256:ℚ) (3906448604471,3923644713417), powerIntervalFromScaled (83/128:ℚ) (3957289134652,3974468885436)⟩ ![
    ⟨⟨powerIntervalFromScaled (48373209713/34263296000:ℚ) (20845983213818,20917999167917), powerIntervalFromScaled (72676250101/51394944000:ℚ) (20917298881619,20989897756437)⟩,⟨powerIntervalFromScaled (127177859910016929/250000000000000000:ℚ) (3703946441853,3709442600981), powerIntervalFromScaled (530773472966109801/1000000000000000000:ℚ) (3942381096019,3947863345004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112748544751/82231910400:ℚ) (19586656368948,19648572773575), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19669292989214,19731860636265)⟩,⟨powerIntervalFromScaled (95694688788266929/250000000000000000:ℚ) (2438645557845,2443788586449), powerIntervalFromScaled (404969760948909801/1000000000000000000:ℚ) (2649195173732,2654454041676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203607878457/137053184000:ℚ) (23235852282611,23328008311021), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23326321030413,23419263121560)⟩,⟨powerIntervalFromScaled (186924586629841929/250000000000000000:ℚ) (6522934978776,6527097115804), powerIntervalFromScaled (773710009478409801/1000000000000000000:ℚ) (6859106061341,6862967793670)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3957289134652,3974468885436), powerIntervalFromScaled (167/256:ℚ) (4008480013181,4025640210376)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (20917298881619,20989897756437), powerIntervalFromScaled (29117074253/20557977600:ℚ) (20988743775353,21061927781152)⟩,⟨powerIntervalFromScaled (63759058409751107/125000000000000000:ℚ) (3718517712060,3724013663974), powerIntervalFromScaled (133060809922407153/250000000000000000:ℚ) (3958433667444,3963914191481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19669292989214,19731860636265), powerIntervalFromScaled (565973511881/411159552000:ℚ) (19752114206501,19815336199077)⟩,⟨powerIntervalFromScaled (48158984754688607/125000000000000000:ℚ) (2462021655419,2467178843984), powerIntervalFromScaled (101896020370532153/250000000000000000:ℚ) (2674364512714,2679635514954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23326321030413,23419263121560), powerIntervalFromScaled (204351474499/137053184000:ℚ) (23416976306472,23510707747824)⟩,⟨powerIntervalFromScaled (93871835269676107/125000000000000000:ℚ) (6564980127756,6569106080275), powerIntervalFromScaled (194280309089207153/250000000000000000:ℚ) (6903591055388,6907411167683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (167/256:ℚ) (4008480013181,4025640210376), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (29117074253/20557977600:ℚ) (20988743775353,21061927781152), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21060317921916,21134089271521)⟩,⟨powerIntervalFromScaled (127851809710793119/250000000000000000:ℚ) (3732825622918,3738321288415), powerIntervalFromScaled (533686644545691811/1000000000000000000:ℚ) (3974218586771,3979697319860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (565973511881/411159552000:ℚ) (19752114206501,19815336199077), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857)⟩,⟨powerIntervalFromScaled (96936070489493119/250000000000000000:ℚ) (2485273730097,2490444674567), powerIntervalFromScaled (410177668779291811/1000000000000000000:ℚ) (2699409251236,2704691976502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (204351474499/137053184000:ℚ) (23416976306472,23510707747824), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23507818154951,23602342238212)⟩,⟨powerIntervalFromScaled (188557622988768119/250000000000000000:ℚ) (6606847268573,6610936790655), powerIntervalFromScaled (780511941214791811/1000000000000000000:ℚ) (6947899371393,6951677603943)⟩⟩]))

private theorem secondRRLRLLRChecked : secondRRLRLLR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLRLL : SmallRowFastTree := .split secondRRLRLLL secondRRLRLLR

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLLChecked secondRRLRLLRChecked

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (85/128:ℚ) (4164157678435,4181239807277)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21060317921916,21134089271521), powerIntervalFromScaled (4302470131/3023232000:ℚ) (21203854080924,21278806766861)⟩,⟨powerIntervalFromScaled (506827560364779987/1000000000000000000:ℚ) (3683807666811,3689303971381), powerIntervalFromScaled (542346108231509101/1000000000000000000:ℚ) (4069337629371,4074803602167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20001685913546,20066889606265)⟩,⟨powerIntervalFromScaled (384307774988779987/1000000000000000000:ℚ) (2452973554228,2458125301452), powerIntervalFromScaled (421154392171909101/1000000000000000000:ℚ) (2806226437758,2811555304205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23507818154951,23602342238212), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23690061745477,23786181004578)⟩,⟨powerIntervalFromScaled (751577583668279987/1000000000000000000:ℚ) (6572726547981,6576845789952), powerIntervalFromScaled (793083532003209101/1000000000000000000:ℚ) (7112967511153,7116586034633)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4164157678435,4181239807277), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (21203854080924,21278806766861), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21347907573063,21424050477332)⟩,⟨powerIntervalFromScaled (31830437841659343/62500000000000000:ℚ) (3710106264884,3715602346837), powerIntervalFromScaled (109025430098752697/200000000000000000:ℚ) (4100037849980,4105498992070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20001685913546,20066889606265), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505)⟩,⟨powerIntervalFromScaled (24316886795546843/62500000000000000:ℚ) (2497772141370,2502950345408), powerIntervalFromScaled (85255047082212697/200000000000000000:ℚ) (2856509620911,2861858091203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23690061745477,23786181004578), powerIntervalFromScaled (51552616151/34263296000:ℚ) (23873052153907,23970779806346)⟩,⟨powerIntervalFromScaled (47369235745115593/62500000000000000:ℚ) (6654236312457,6658284121902), powerIntervalFromScaled (159960016679032697/200000000000000000:ℚ) (7201663546199,7205193884854)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21347907573063,21424050477332), powerIntervalFromScaled (24535911451/17131648000:ℚ) (21492478612161,21569820637166)⟩,⟨powerIntervalFromScaled (511640867196644877/1000000000000000000:ℚ) (3735331776492,3740827383385), powerIntervalFromScaled (547802276440820163/1000000000000000000:ℚ) (4129638318783,4135094478263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20337035410996,20404925086203)⟩,⟨powerIntervalFromScaled (393749200143944877/1000000000000000000:ℚ) (2542037645482,2547240812462), powerIntervalFromScaled (431312721344520163/1000000000000000000:ℚ) (2906251794139,2911618356513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (23873052153907,23970779806346), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24056789731049,24156139028004)⟩,⟨powerIntervalFromScaled (764155325281044877/1000000000000000000:ℚ) (6734996050664,6738971615997), powerIntervalFromScaled (806434115524620163/1000000000000000000:ℚ) (7289613829459,7293055115909)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (24535911451/17131648000:ℚ) (21492478612161,21569820637166), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21637567411455,21716117479958)⟩,⟨powerIntervalFromScaled (513888930322905591/1000000000000000000:ℚ) (3759474405038,3764969319060), powerIntervalFromScaled (137592812394671301/250000000000000000:ℚ) (4158128152481,4163579217173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20337035410996,20404925086203), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606)⟩,⟨powerIntervalFromScaled (398344610206405591/1000000000000000000:ℚ) (2585753306323,2590979995983), powerIntervalFromScaled (109066657785871301/250000000000000000:ℚ) (2955435448206,2960818649229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24056789731049,24156139028004), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24241274826615,24342259052849)⟩,⟨powerIntervalFromScaled (770320042211705591/1000000000000000000:ℚ) (6814989435447,6818892018174), powerIntervalFromScaled (203246351716946301/250000000000000000:ℚ) (7376801183975,7380152628561)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21637567411455,21716117479958), powerIntervalFromScaled (74073476479/51394944000:ℚ) (21783174183596,21862941238666)⟩,⟨powerIntervalFromScaled (516030981909138863/1000000000000000000:ℚ) (3782524724929,3788018761420), powerIntervalFromScaled (552833835935908923/1000000000000000000:ℚ) (4185496834755,4190942730730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20675344483435,20745970363593)⟩,⟨powerIntervalFromScaled (402856222115538863/1000000000000000000:ℚ) (2628902772331,2634151597268), powerIntervalFromScaled (441136748428608923/1000000000000000000:ℚ) (3004043472421,3009441916231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24241274826615,24342259052849), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24426507789224,24529140262998)⟩,⟨powerIntervalFromScaled (776401723425138863/1000000000000000000:ℚ) (6894200415148,6898029348993), powerIntervalFromScaled (819453738369108923/1000000000000000000:ℚ) (7463208707514,7466469597437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (74073476479/51394944000:ℚ) (21783174183596,21862941238666), powerIntervalFromScaled (12384391257/8565824000:ℚ) (21929299140652,22010292145619)⟩,⟨powerIntervalFromScaled (64758351408109209/125000000000000000:ℚ) (3804473679388,3809966685350), powerIntervalFromScaled (111037960801735599/200000000000000000:ℚ) (4211734213994,4217174904087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20675344483435,20745970363593), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680)⟩,⟨powerIntervalFromScaled (50910480156096709/125000000000000000:ℚ) (2671470090411,2676739715300), powerIntervalFromScaled (89184571842955599/200000000000000000:ℚ) (3052059145015,3057471492536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24426507789224,24529140262998), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24612488966412,24716783039390)⟩,⟨powerIntervalFromScaled (97800021478459209/125000000000000000:ℚ) (6972613209278,6976367899306), powerIntervalFromScaled (165167778677155599/200000000000000000:ℚ) (7548819768324,7551989466781)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (21929299140652,22010292145619), powerIntervalFromScaled (14907843721/10278988800:ℚ) (22075942494113,22158170432517)⟩,⟨powerIntervalFromScaled (20799848395922889/40000000000000000:ℚ) (3825312578499,3830804431091), powerIntervalFromScaled (278719462353963397/500000000000000000:ℚ) (4236830501230,4242265983545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21016616112496,21090028704038)⟩,⟨powerIntervalFromScaled (16465091004590889/40000000000000000:ℚ) (2713439696325,2718728837126), powerIntervalFromScaled (225312375930013397/500000000000000000:ℚ) (3099466124086,3104891092233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24612488966412,24716783039390), powerIntervalFromScaled (104964222407/68526592000:ℚ) (24799218704635,24905187761798)⟩,⟨powerIntervalFromScaled (31532607698962889/40000000000000000:ℚ) (7050212304406,7053892226138), powerIntervalFromScaled (416070328818013397/500000000000000000:ℚ) (7633618001088,7636695946406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (14907843721/10278988800:ℚ) (22075942494113,22158170432517), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22223104454892,22306576330439)⟩,⟨powerIntervalFromScaled (260909485734415411/500000000000000000:ℚ) (3845033097433,3850523702465), powerIntervalFromScaled (139895242827037721/250000000000000000:ℚ) (4260776268261,4266206574665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21016616112496,21090028704038), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494)⟩,⟨powerIntervalFromScaled (207943166653565411/500000000000000000:ℚ) (2754796405651,2760103828804), powerIntervalFromScaled (113810554253412721/250000000000000000:ℚ) (3146248439045,3151684799913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (24799218704635,24905187761798), powerIntervalFromScaled (26334005107/17131648000:ℚ) (24986697349283,25094354808838)⟩,⟨powerIntervalFromScaled (397073296260515411/500000000000000000:ℚ) (7126982450199,7130587148723), powerIntervalFromScaled (209589704787012721/250000000000000000:ℚ) (7717587303042,7720573007802)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22223104454892,22306576330439), powerIntervalFromScaled (25001653577/17131648000:ℚ) (22370785233330,22455510069841)⟩,⟨powerIntervalFromScaled (26176744587196059/50000000000000000:ℚ) (3863627274878,3869116565289), powerIntervalFromScaled (70201964924769063/125000000000000000:ℚ) (4283562445959,4288987640566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21360853259863,21437103351545)⟩,⟨powerIntervalFromScaled (21003041373026059/50000000000000000:ℚ) (2795525405283,2800849926878), powerIntervalFromScaled (57471880946069063/125000000000000000:ℚ) (3192390482581,3197837062611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (24986697349283,25094354808838), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25174925244682,25284284557971)⟩,⟨powerIntervalFromScaled (39994709059151059/50000000000000000:ℚ) (7202908655635,7206437744713), powerIntervalFromScaled (105561646026394063/125000000000000000:ℚ) (7800711830252,7803604880408)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (25001653577/17131648000:ℚ) (22370785233330,22455510069841), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22518985039199,22604971880564)⟩,⟨powerIntervalFromScaled (262571884277049953/500000000000000000:ℚ) (3881087511666,3886575445998), powerIntervalFromScaled (112708589366512103/200000000000000000:ℚ) (4305180322751,4310600500398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21360853259863,21437103351545), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367)⟩,⟨powerIntervalFromScaled (212075285603699953/500000000000000000:ℚ) (2835612245413,2840952730354), powerIntervalFromScaled (92844607722572103/200000000000000000:ℚ) (3237877003041,3243332682187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25174925244682,25284284557971), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25363902734100,25474977385517)⟩,⟨powerIntervalFromScaled (402778884844649953/500000000000000000:ℚ) (7277976185382,7281429346550), powerIntervalFromScaled (170108699465572103/200000000000000000:ℚ) (7882975994043,7885776048037)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22518985039199,22604971880564), powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277)⟩,⟨powerIntervalFromScaled (102633537783690311/200000000000000000:ℚ) (3751723362634,3757218524402), powerIntervalFromScaled (580414297729782341/1000000000000000000:ℚ) (4495903938850,4501272924101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483)⟩,⟨powerIntervalFromScaled (82935533460770311/200000000000000000:ℚ) (2743039599350,2748341920182), powerIntervalFromScaled (486204028750382341/1000000000000000000:ℚ) (3465652468418,3471139619649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25363902734100,25474977385517), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25744107862838,25858653775444)⟩,⟨powerIntervalFromScaled (159531891681710311/200000000000000000:ℚ) (7173357211606,7176915871422), powerIntervalFromScaled (875731612046482341/1000000000000000000:ℚ) (8228395751426,8230791501881)⟩⟩])

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277), powerIntervalFromScaled (38084658023/25697472000:ℚ) (23116978712682,23208104412111)⟩,⟨powerIntervalFromScaled (25776452677374253/50000000000000000:ℚ) (3777119506115,3782613767253), powerIntervalFromScaled (291917477498203021/500000000000000000:ℚ) (4534893917809,4540250933937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178)⟩,⟨powerIntervalFromScaled (21105618620414253/50000000000000000:ℚ) (2815611440425,2820944067214), powerIntervalFromScaled (247412627451553021/500000000000000000:ℚ) (3556329765303,3561823139606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25744107862838,25858653775444), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26127315460803,26245386966570)⟩,⟨powerIntervalFromScaled (40412279144114253/50000000000000000:ℚ) (7313688465262,7317105098744), powerIntervalFromScaled (443781605221153021/500000000000000000:ℚ) (8392275094322,8394471408873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (38084658023/25697472000:ℚ) (23116978712682,23208104412111), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23419095126793,23512845036959)⟩,⟨powerIntervalFromScaled (64682279730596907/125000000000000000:ℚ) (3797908195673,3803401529758), powerIntervalFromScaled (293411077549126631/500000000000000000:ℚ) (4569031040951,4574377166748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236)⟩,⟨powerIntervalFromScaled (53650539950021907/125000000000000000:ℚ) (2885399204255,2890758338238), powerIntervalFromScaled (251552044462976631/500000000000000000:ℚ) (3644106900041,3649603009077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26127315460803,26245386966570), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26513528236846,26635179929010)⟩,⟨powerIntervalFromScaled (102311489082109407/125000000000000000:ℚ) (7450339773853,7453614245333), powerIntervalFromScaled (449527822151676631/500000000000000000:ℚ) (8552441786514,8554438571573)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23419095126793,23512845036959), powerIntervalFromScaled (755890199/503872000:ℚ) (23723293461042,23819704314187)⟩,⟨powerIntervalFromScaled (518953724328429873/1000000000000000000:ℚ) (3814048464608,3819540961739), powerIntervalFromScaled (5893742136370551/10000000000000000:ℚ) (4598260162871,4603596661467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22946697143342,23036351985171)⟩,⟨powerIntervalFromScaled (435952115002429873/1000000000000000000:ℚ) (2952305020761,2957687199413), powerIntervalFromScaled (5110389807354551/10000000000000000:ℚ) (3728876374468,3734372127214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26513528236846,26635179929010), powerIntervalFromScaled (3207470607/2015488000:ℚ) (26902748883575,27028035615274)⟩,⟨powerIntervalFromScaled (828397035333729873/1000000000000000000:ℚ) (7583206318236,7586338980193), powerIntervalFromScaled (9102073437457551/10000000000000000:ℚ) (8708781490406,8710579199135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (755890199/503872000:ℚ) (23723293461042,23819704314187), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24029575355953,24128684041737)⟩,⟨powerIntervalFromScaled (4062609559989227/7812500000000000:ℚ) (3825505149583,3830996990725), powerIntervalFromScaled (591489477728639621/1000000000000000000:ℚ) (4622531697807,4627859991274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22946697143342,23036351985171), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506)⟩,⟨powerIntervalFromScaled (1727946843393051/3906250000000000:ℚ) (3016236148254,3021638230496), powerIntervalFromScaled (518628410705539621/1000000000000000000:ℚ) (3810535606244,3816028294230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (26902748883575,27028035615274), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27294980077561,27423956960491)⟩,⟨powerIntervalFromScaled (26186236435372533/31250000000000000:ℚ) (7712187023842,7715178701980), powerIntervalFromScaled (921016769604039621/1000000000000000000:ℚ) (8861183576848,8862783194494)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24029575355953,24128684041737), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24648396346956,24753011993099)⟩,⟨powerIntervalFromScaled (30624158096522683/62500000000000000:ℚ) (3505344334996,3510834640763), powerIntervalFromScaled (624488923303088921/1000000000000000000:ℚ) (5006416357377,5011590213649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140)⟩,⟨powerIntervalFromScaled (26109916600291433/62500000000000000:ℚ) (2773040440098,2778355632696), powerIntervalFromScaled (562850713707188921/1000000000000000000:ℚ) (4297411482934,4302833482225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27294980077561,27423956960491), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28088484734636,28225008282705)⟩,⟨powerIntervalFromScaled (51032937606572683/62500000000000000:ℚ) (7424071932662,7427374023622), powerIntervalFromScaled (971688552263688921/1000000000000000000:ℚ) (9586746821535,9587350874714)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24648396346956,24753011993099), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25275571053729,25385843090119)⟩,⟨powerIntervalFromScaled (97724051716849451/200000000000000000:ℚ) (3490990643242,3496479886096), powerIntervalFromScaled (626946355084667079/1000000000000000000:ℚ) (5035393071689,5040553443752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708)⟩,⟨powerIntervalFromScaled (85505156577809451/200000000000000000:ℚ) (2868832418855,2874185490837), powerIntervalFromScaled (576897906743567079/1000000000000000000:ℚ) (4455935050268,4461315781275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28088484734636,28225008282705), powerIntervalFromScaled (7048248803/4282912000:ℚ) (28894063307594,29038357037299)⟩,⟨powerIntervalFromScaled (166525819470449451/200000000000000000:ℚ) (7640203204814,7643273965845), powerIntervalFromScaled (992197749802667079/1000000000000000000:ℚ) (9885557494201,9885727369867)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25275571053729,25385843090119), powerIntervalFromScaled (4018049759/2569747200:ℚ) (25911112297144,26027191387694)⟩,⟨powerIntervalFromScaled (9709687673880879/20000000000000000:ℚ) (3458117202611,3463603678551), powerIntervalFromScaled (627632059596923051/1000000000000000000:ℚ) (5043488059580,5048644620141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25533662610499,25646283851773)⟩,⟨powerIntervalFromScaled (8717677865170879/20000000000000000:ℚ) (2951626139169,2957008095451), powerIntervalFromScaled (589541306004823051/1000000000000000000:ℚ) (4600175973845,4605511831727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (28894063307594,29038357037299), powerIntervalFromScaled (28564793233/17131648000:ℚ) (29711736652040,29864026101451)⟩,⟨powerIntervalFromScaled (16946672181610879/20000000000000000:ℚ) (7839297952845,7842147543287), powerIntervalFromScaled (1011315530972623051/1000000000000000000:ℚ) (10166469701489,10166720665512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (4018049759/2569747200:ℚ) (25911112297144,26027191387694), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26555032767919,26677070799675)⟩,⟨powerIntervalFromScaled (3754439641540669/7812500000000000:ℚ) (3406781996843,3412263217056), powerIntervalFromScaled (626534034412433171/1000000000000000000:ℚ) (5030527478672,5035690132343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25533662610499,25646283851773), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834)⟩,⟨powerIntervalFromScaled (13838228295397051/31250000000000000:ℚ) (3020935744438,3026339209423), powerIntervalFromScaled (600769923328333171/1000000000000000000:ℚ) (4729500873581,4734790752621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (29711736652040,29864026101451), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30541525385642,30702038094325)⟩,⟨powerIntervalFromScaled (6723677418803169/7812500000000000:ℚ) (8020739579371,8023381037007), powerIntervalFromScaled (1029030763877433171/1000000000000000000:ℚ) (10428839959000,10429494724406)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26555032767919,26677070799675), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (200061638395837231/500000000000000000:ℚ) (2602737386657,2607972916364), powerIntervalFromScaled (690338952027335229/1000000000000000000:ℚ) (5801025978399,5805744014377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (187298145845437231/500000000000000000:ℚ) (2362427730952,2367522248863), powerIntervalFromScaled (690338952027335229/1000000000000000000:ℚ) (5801025978399,5805744014377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30541525385642,30702038094325), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (399386269281987231/500000000000000000:ℚ) (7188071467843,7191615426445), powerIntervalFromScaled (1131609167504935229/1000000000000000000:ℚ) (11989146293340,11992398776872)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T10Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T10Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T10Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T10Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T10Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T10Pack4Fast.wy smallRowParametersB3T10Pack4Fast.wz smallRowParametersB3T10Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6982846273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4627030273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-54703/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7136543273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3217671273129/8000000000000:ℚ)):ℝ)*|v|^p+(((55511/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7892252273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3336420273129/8000000000000:ℚ)):ℝ)*|v|^p+(((9241/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB3T8Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB3T9Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB3T10Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
