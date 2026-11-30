-- Prove2me | solution 1 for Hlawka310.small_row_band_0_packet_11_12_13_14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:47:11.463648+00:00
-- url     : https://prove2.me/submissions/a8c368b4-2ec2-4873-a617-e3da4eeaef59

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

def smallRowParametersB0T11Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7584828273129/8000000000000:ℚ),(5526796273129/8000000000000:ℚ),(-14799/62500:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (227931016364082311/250000000000000000:ℚ) (8724705180447,8726525092380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (227931016364082311/250000000000000000:ℚ) (8724705180447,8726525092380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833)⟩,⟨powerIntervalFromScaled (188891124939985241/250000000000000000:ℚ) (6611585417686,6615769006869), powerIntervalFromScaled (469594561847899861/500000000000000000:ℚ) (9115454311923,9116745058038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196), powerIntervalFromScaled (1776981197/6424368000:ℚ) (664214895583,672806357527)⟩,⟨powerIntervalFromScaled (199341592672635241/250000000000000000:ℚ) (7158604200326,7162263455338), powerIntervalFromScaled (479949945381649861/500000000000000000:ℚ) (9413737961603,9414607487836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433)⟩,⟨powerIntervalFromScaled (156463349699985241/250000000000000000:ℚ) (5006737390732,5012035504593), powerIntervalFromScaled (418609349342599861/500000000000000000:ℚ) (7692996728227,7696082010190)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856)⟩,⟨powerIntervalFromScaled (833385657693232831/1000000000000000000:ℚ) (7641060735045,7644204352254), powerIntervalFromScaled (461426226985930749/500000000000000000:ℚ) (8882364500744,8883974054676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (664214895583,672806357527), powerIntervalFromScaled (1401204777/4282912000:ℚ) (946561391913,957196632434)⟩,⟨powerIntervalFromScaled (888204600935432831/1000000000000000000:ℚ) (8394511110848,8396757395960), powerIntervalFromScaled (482184311228830749/500000000000000000:ℚ) (9478503439028,9479279584381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161)⟩,⟨powerIntervalFromScaled (692216938562732831/1000000000000000000:ℚ) (5809879032478,5814704321427), powerIntervalFromScaled (396809742939430749/500000000000000000:ℚ) (7109002495401,7112712003263)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258)⟩,⟨powerIntervalFromScaled (855759346980667579/1000000000000000000:ℚ) (7945809561791,7948603299489), powerIntervalFromScaled (90091817348419719/100000000000000000:ℚ) (8572489104465,8574507985220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (946561391913,957196632434), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1107531757254,1119142286061)⟩,⟨powerIntervalFromScaled (917742211200367579/1000000000000000000:ℚ) (8809853027759,8811559865875), powerIntervalFromScaled (95544936004119719/100000000000000000:ℚ) (9349378813611,9350340461028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651)⟩,⟨powerIntervalFromScaled (709407160141367579/1000000000000000000:ℚ) (6024117814880,6028787270070), powerIntervalFromScaled (76010451902649719/100000000000000000:ℚ) (6670314660095,6674445170779)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424)⟩,⟨powerIntervalFromScaled (212522356097590787/250000000000000000:ℚ) (7868217090838,7871101633192), powerIntervalFromScaled (223680804482362333/250000000000000000:ℚ) (8485615124524,8487745717266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1107531757254,1119142286061), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171)⟩,⟨powerIntervalFromScaled (229919041803915787/250000000000000000:ℚ) (8837272223672,8838942381871), powerIntervalFromScaled (239106148927812333/250000000000000000:ℚ) (9363469513744,9364411049948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651), powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146)⟩,⟨powerIntervalFromScaled (174731351629540787/250000000000000000:ℚ) (5893187642455,5897953744181), powerIntervalFromScaled (187165059620537333/250000000000000000:ℚ) (6522594383969,6526856880887)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2243409339972,2259356623023)⟩,⟨powerIntervalFromScaled (420198694951135161/500000000000000000:ℚ) (7736152563533,7739188964783), powerIntervalFromScaled (884534318242089007/1000000000000000000:ℚ) (8343355120529,8345665707476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1469612319891,1483029159557)⟩,⟨powerIntervalFromScaled (459015068124435161/500000000000000000:ℚ) (8813933423087,8815634810913), powerIntervalFromScaled (953851061486089007/1000000000000000000:ℚ) (9326300592608,9327295108787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146), powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043)⟩,⟨powerIntervalFromScaled (342399315950135161/500000000000000000:ℚ) (5718202031408,5723090342672), powerIntervalFromScaled (733591591096389007/1000000000000000000:ℚ) (6329727078663,6334154189902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2243409339972,2259356623023), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397)⟩,⟨powerIntervalFromScaled (826698737674763607/1000000000000000000:ℚ) (7550728135767,7553971929436), powerIntervalFromScaled (870371210305269033/1000000000000000000:ℚ) (8146899943993,8149452992925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1469612319891,1483029159557), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757)⟩,⟨powerIntervalFromScaled (912821698438763607/1000000000000000000:ℚ) (8740215163886,8742014573165), powerIntervalFromScaled (947750912313369033/1000000000000000000:ℚ) (9238388391028,9239507314186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847)⟩,⟨powerIntervalFromScaled (667047380929763607/1000000000000000000:ℚ) (5500748266906,5505777016555), powerIntervalFromScaled (714924328659569033/1000000000000000000:ℚ) (6093405953091,6098022497895)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695)⟩,⟨powerIntervalFromScaled (776695602086933071/1000000000000000000:ℚ) (6886353997829,6890282511896), powerIntervalFromScaled (172137569691451027/200000000000000000:ℚ) (8013454967952,8016168597355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371)⟩,⟨powerIntervalFromScaled (881139590319333071/1000000000000000000:ℚ) (8296129669288,8298499192404), powerIntervalFromScaled (189316086278851027/200000000000000000:ℚ) (9221550759850,9222693365046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394)⟩,⟨powerIntervalFromScaled (610103954717033071/1000000000000000000:ℚ) (4821866615269,4827246751261), powerIntervalFromScaled (140223596041191027/200000000000000000:ℚ) (5920498801018,5925245106484)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (162086825340928823/250000000000000000:ℚ) (5274634002969,5279794843953), powerIntervalFromScaled (405979980903762769/500000000000000000:ℚ) (7352852592235,7356310029616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (458118484729762769/500000000000000000:ℚ) (8788531077383,8790266348819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (322654021322562769/500000000000000000:ℚ) (5238174621230,5243355390716)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8489964557589,8496553888090)⟩,⟨powerIntervalFromScaled (278034611191/1000000000000:ℚ) (1511416068728,1515788499822), powerIntervalFromScaled (362854330063614839/500000000000000000:ℚ) (6229578197638,6234087263001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968)⟩,⟨powerIntervalFromScaled (663343144129/1250000000000:ℚ) (3924587864754,3930203804174), powerIntervalFromScaled (436123625605014839/500000000000000000:ℚ) (8172835484768,8175356935172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870)⟩,⟨powerIntervalFromScaled (103845053613/1000000000000:ℚ) (353181630899,354991500254), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8489964557589,8496553888090), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135434134449464759/250000000000000000:ℚ) (4045950542852,4051551501418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (55138444202412667/250000000000000000:ℚ) (1073747970203,1077417263532), powerIntervalFromScaled (198795531975439759/250000000000000000:ℚ) (7129675410779,7133364038372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (91750596693964759/250000000000000000:ℚ) (2277027939233,2282184894094)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16564524453756,16604380683347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67880511364157311/250000000000000000:ℚ) (1459447496895,1463747882796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585)⟩,⟨powerIntervalFromScaled (49931964204892689/250000000000000000:ℚ) (927500570805,930878445775), powerIntervalFromScaled (290236072555739663/500000000000000000:ℚ) (4480188935315,4485691827041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (98011505804457311/250000000000000000:ℚ) (2510082699823,2515392712254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16564524453756,16604380683347), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (224275922697365257/500000000000000000:ℚ) (3062027922436,3067573273373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585), powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646)⟩,⟨powerIntervalFromScaled (55476668070984743/500000000000000000:ℚ) (389444254361,391381464337), powerIntervalFromScaled (555815183125466889/1000000000000000000:ℚ) (4202122364887,4207695879961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325)⟩,⟨powerIntervalFromScaled (32069989699033111/1000000000000000000:ℚ) (62332896224,62818676578), powerIntervalFromScaled (268201267862965257/500000000000000000:ℚ) (3987281778414,3992890684305)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21657357216661,21737198990501)⟩,⟨powerIntervalFromScaled (1311912401333721/10000000000000000:ℚ) (498723142985,501014457202), powerIntervalFromScaled (43146324079647577/100000000000000000:ℚ) (2891395601859,2896885865273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15637778127433,15671107509620)⟩,⟨powerIntervalFromScaled (17514590729162423/100000000000000000:ℚ) (764036798322,767046674247), powerIntervalFromScaled (4242526403516279/10000000000000000:ℚ) (2820349389862,2825812225696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311)⟩,⟨powerIntervalFromScaled (2183309832114721/10000000000000000:ℚ) (1057811792245,1061450891986), powerIntervalFromScaled (50018253657747577/100000000000000000:ℚ) (3596303979166,3601931160362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21657357216661,21737198990501), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861)⟩,⟨powerIntervalFromScaled (186110368758908391/1000000000000000000:ℚ) (835684350618,838861515856), powerIntervalFromScaled (252841724027513171/500000000000000000:ℚ) (3654842060020,3660470477897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15637778127433,15671107509620), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420)⟩,⟨powerIntervalFromScaled (75012515894536829/500000000000000000:ℚ) (607940029939,610548257915), powerIntervalFromScaled (415847540163891609/1000000000000000000:ℚ) (2738256971562,2743684701828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311), powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497)⟩,⟨powerIntervalFromScaled (254247716051308391/1000000000000000000:ℚ) (1324482232019,1328582013029), powerIntervalFromScaled (276695792359313171/500000000000000000:ℚ) (4175102082518,4180680989868)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24472672290402,24577191785138)⟩,⟨powerIntervalFromScaled (306643792272309759/1000000000000000000:ℚ) (1746522808385,1751188269461), powerIntervalFromScaled (479230667558616861/1000000000000000000:ℚ) (3376159720741,3381769008001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17718770856828,17767102543007)⟩,⟨powerIntervalFromScaled (201778256654483139/1000000000000000000:ℚ) (941590695987,944998103113), powerIntervalFromScaled (343779588147990241/1000000000000000000:ℚ) (2067574088195,2072562406273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238)⟩,⟨powerIntervalFromScaled (353930643707209759/1000000000000000000:ℚ) (2158327243304,2163392432541), powerIntervalFromScaled (515724619368616861/1000000000000000000:ℚ) (3762478177797,3768105145024)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24472672290402,24577191785138), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25451212370683,25564683474399)⟩,⟨powerIntervalFromScaled (334819473756244583/1000000000000000000:ℚ) (1988520602449,1993437000054), powerIntervalFromScaled (512593614408153687/1000000000000000000:ℚ) (3728807381461,3734435314886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17718770856828,17767102543007), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851)⟩,⟨powerIntervalFromScaled (194217583446646313/1000000000000000000:ℚ) (889976071301,893273683465), powerIntervalFromScaled (340570669601155417/1000000000000000000:ℚ) (2039148187263,2044111186291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733)⟩,⟨powerIntervalFromScaled (370984739757044583/1000000000000000000:ℚ) (2313595845632,2318779139412), powerIntervalFromScaled (537399071741553687/1000000000000000000:ℚ) (3998221682229,4003829205701)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25451212370683,25564683474399), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26449866382615,26572659517614)⟩,⟨powerIntervalFromScaled (362475272670371231/1000000000000000000:ℚ) (2235686732926,2240812827923), powerIntervalFromScaled (54545353952725469/100000000000000000:ℚ) (4086996998140,4092591622193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19181905669712,19241496872944)⟩,⟨powerIntervalFromScaled (18766272493974531/100000000000000000:ℚ) (845994521482,849194965315), powerIntervalFromScaled (338372149016028769/1000000000000000000:ℚ) (2019746223009,2024691592971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759)⟩,⟨powerIntervalFromScaled (387053025889871231/1000000000000000000:ℚ) (2463035602027,2468317487486), powerIntervalFromScaled (55809480074175469/100000000000000000:ℚ) (4227588690091,4233156879873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26449866382615,26572659517614), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (194803319130637231/500000000000000000:ℚ) (2487061436989,2492357856351), powerIntervalFromScaled (577805042770478729/1000000000000000000:ℚ) (4449834561849,4455346475943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19181905669712,19241496872944), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (182120030353021271/1000000000000000000:ℚ) (809369997748,812486860382), powerIntervalFromScaled (168594716514512769/500000000000000000:ℚ) (2009333525249,2014269316568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (201064854250687231/500000000000000000:ℚ) (2605968080715,2611331268188), powerIntervalFromScaled (577805042770478729/1000000000000000000:ℚ) (4449834561849,4455346475943)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T11Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T11Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (120138137/321218400:ℚ) (1255387527536,1267794912794)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (343089543322,348617094185)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779)⟩,⟨powerIntervalFromScaled (197092860721933111/1000000000000000000:ℚ) (909494107965,912833764322), powerIntervalFromScaled (179946720235757311/250000000000000000:ℚ) (6154684522326,6159253269687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1255387527536,1267794912794), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (259091020641933111/1000000000000000000:ℚ) (1361896057651,1366053471213), powerIntervalFromScaled (185231306092082311/250000000000000000:ℚ) (6423358780960,6427707081052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (343089543322,348617094185), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (361897378046633111/1000000000000000000:ℚ) (2230427060655,2235549146057), powerIntervalFromScaled (208038755697432311/250000000000000000:ℚ) (7624410265000,7627572470311)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020)⟩,⟨powerIntervalFromScaled (124653495960310241/250000000000000000:ℚ) (3579668135728,3585294700674), powerIntervalFromScaled (618072584420169547/1000000000000000000:ℚ) (4915123909248,4920463997874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (713423611/1284873600:ℚ) (2889799575818,2906851542705)⟩,⟨powerIntervalFromScaled (143490463043185241/250000000000000000:ℚ) (4406212344392,4411736669768), powerIntervalFromScaled (679992335533969547/1000000000000000000:ℚ) (5659056448774,5663984229536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347)⟩,⟨powerIntervalFromScaled (168312849727135241/250000000000000000:ℚ) (5576438465379,5581419796183), powerIntervalFromScaled (782496295047369547/1000000000000000000:ℚ) (6962409624327,6966264545774)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3917296486794,3934734355190)⟩,⟨powerIntervalFromScaled (10709912335022403/20000000000000000:ℚ) (3977334092196,3982944215297), powerIntervalFromScaled (74356094826945701/125000000000000000:ℚ) (4644950730943,4650399220285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2889799575818,2906851542705), powerIntervalFromScaled (2455702391/4282912000:ℚ) (3092439328955,3109688030980)⟩,⟨powerIntervalFromScaled (12360004983442403/20000000000000000:ℚ) (4914274777140,4919615242685), powerIntervalFromScaled (83769278012320701/125000000000000000:ℚ) (5538610634915,5543615861872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2128421843290,2144086330084)⟩,⟨powerIntervalFromScaled (14291208385234403/20000000000000000:ℚ) (6088827876390,6093447954429), powerIntervalFromScaled (96154948797783201/125000000000000000:ℚ) (6788991427450,6793012276648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3917296486794,3934734355190), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610)⟩,⟨powerIntervalFromScaled (267827212479448771/500000000000000000:ℚ) (3979075426514,3984685339287), powerIntervalFromScaled (296798909563649861/500000000000000000:ℚ) (4630538352206,4635991961491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (3092439328955,3109688030980), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426)⟩,⟨powerIntervalFromScaled (312819405038648771/500000000000000000:ℚ) (5004203452446,5009502761952), powerIntervalFromScaled (338041767455599861/500000000000000000:ℚ) (5611101820778,5616060910157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2128421843290,2144086330084), powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433)⟩,⟨powerIntervalFromScaled (359407693438298771/500000000000000000:ℚ) (6142425811435,6147004195497), powerIntervalFromScaled (386242641738849861/500000000000000000:ℚ) (6831319572728,6835300539708)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011)⟩,⟨powerIntervalFromScaled (532444369777732831/1000000000000000000:ℚ) (3943924918572,3949538850751), powerIntervalFromScaled (588981037755081887/1000000000000000000:ℚ) (4577472539391,4582944407543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3519453733499,3536915357120)⟩,⟨powerIntervalFromScaled (630232728466832831/1000000000000000000:ℚ) (5058540318567,5063813560946), powerIntervalFromScaled (678973840491881887/1000000000000000000:ℚ) (5646548491747,5651484498767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936)⟩,⟨powerIntervalFromScaled (719366674685232831/1000000000000000000:ℚ) (6149381219725,6153954140650), powerIntervalFromScaled (772034791876781887/1000000000000000000:ℚ) (6825439493565,6829426024860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359)⟩,⟨powerIntervalFromScaled (525880633159982227/1000000000000000000:ℚ) (3872365204977,3877985835400), powerIntervalFromScaled (290508320527030749/500000000000000000:ℚ) (4486394037816,4491895046407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3519453733499,3536915357120), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245)⟩,⟨powerIntervalFromScaled (631798378671382227/1000000000000000000:ℚ) (5077102033274,5082366166146), powerIntervalFromScaled (339422369333030749/500000000000000000:ℚ) (5644963652779,5649900699099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161)⟩,⟨powerIntervalFromScaled (716226086479782227/1000000000000000000:ℚ) (6109791495054,6114395350911), powerIntervalFromScaled (383951189549330749/500000000000000000:ℚ) (6771577119492,6775614259826)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4960821883817,4977330827975)⟩,⟨powerIntervalFromScaled (531923357008967579/1000000000000000000:ℚ) (3938229259926,3943843798420), powerIntervalFromScaled (560349226395355561/1000000000000000000:ℚ) (4252822351513,4258385033376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3858828662479,3876282515512)⟩,⟨powerIntervalFromScaled (642028188255267579/1000000000000000000:ℚ) (5198920658079,5204122450012), powerIntervalFromScaled (666342154188355561/1000000000000000000:ℚ) (5492165508212,5497199534794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3040834069807,3058038818134)⟩,⟨powerIntervalFromScaled (723852557993067579/1000000000000000000:ℚ) (6206072348878,6210600294695), powerIntervalFromScaled (750728909447755561/1000000000000000000:ℚ) (6549217256403,6553456340282)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4960821883817,4977330827975), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732)⟩,⟨powerIntervalFromScaled (16437214738937093/31250000000000000:ℚ) (3873563562608,3879184097401), powerIntervalFromScaled (55402331085079719/100000000000000000:ℚ) (4182139669741,4187717198314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3858828662479,3876282515512), powerIntervalFromScaled (331943657/513949440:ℚ) (3975610158596,3993027966055)⟩,⟨powerIntervalFromScaled (10005696442401359/15625000000000000:ℚ) (5179046605981,5184258868981), powerIntervalFromScaled (66422263298459719/100000000000000000:ℚ) (5466396525381,5471446272237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3040834069807,3058038818134), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651)⟩,⟨powerIntervalFromScaled (11240907644595109/15625000000000000:ℚ) (6150030029061,6154602439763), powerIntervalFromScaled (74602209225179719/100000000000000000:ℚ) (6488693414774,6492985484989)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928)⟩,⟨powerIntervalFromScaled (125690207059990787/250000000000000000:ℚ) (3623702967099,3629330907048), powerIntervalFromScaled (138782043991162333/250000000000000000:ℚ) (4194457330724,4200032402520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3975610158596,3993027966055), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026)⟩,⟨powerIntervalFromScaled (156479543132540787/250000000000000000:ℚ) (5007502342771,5012800095303), powerIntervalFromScaled (167404188894262333/250000000000000000:ℚ) (5532054640745,5537063969119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651), powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146)⟩,⟨powerIntervalFromScaled (174731351629540787/250000000000000000:ℚ) (5893187642455,5897953744181), powerIntervalFromScaled (187165059620537333/250000000000000000:ℚ) (6522594383969,6526856880887)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5785867475236,5800890901417)⟩,⟨powerIntervalFromScaled (243121981031435161/500000000000000000:ℚ) (3449349367560,3454966971158), powerIntervalFromScaled (537252055070589007/1000000000000000000:ℚ) (3996607135381,4002214865756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4461094441081,4478193264507)⟩,⟨powerIntervalFromScaled (309256862876935161/500000000000000000:ℚ) (4920303422266,4925641206923), powerIntervalFromScaled (660568355990589007/1000000000000000000:ℚ) (5422060013697,5427136372998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146), powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043)⟩,⟨powerIntervalFromScaled (342399315950135161/500000000000000000:ℚ) (5718202031408,5723090342672), powerIntervalFromScaled (733591591096389007/1000000000000000000:ℚ) (6329727078663,6334154189902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5785867475236,5800890901417), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6134617745205,6148840858144)⟩,⟨powerIntervalFromScaled (466452614100063607/1000000000000000000:ℚ) (3244119413811,3249707524485), powerIntervalFromScaled (516125396778869033/1000000000000000000:ℚ) (3766795178283,3772421988227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4461094441081,4478193264507), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123)⟩,⟨powerIntervalFromScaled (608164629402163607/1000000000000000000:ℚ) (4799257923951,4804647355666), powerIntervalFromScaled (648602700194369033/1000000000000000000:ℚ) (5277701517682,5282860664380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847)⟩,⟨powerIntervalFromScaled (667047380929763607/1000000000000000000:ℚ) (5500748266906,5505777016555), powerIntervalFromScaled (714924328659569033/1000000000000000000:ℚ) (6093405953091,6098022497895)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6134617745205,6148840858144), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846)⟩,⟨powerIntervalFromScaled (406489251071833071/1000000000000000000:ℚ) (2647780347571,2653165021102), powerIntervalFromScaled (100042149666671027/200000000000000000:ℚ) (3596603416686,3602230607895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123), powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203)⟩,⟨powerIntervalFromScaled (568079348036133071/1000000000000000000:ℚ) (4339711975457,4345253949003), powerIntervalFromScaled (128436702621451027/200000000000000000:ℚ) (5200777468032,5205978275729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394)⟩,⟨powerIntervalFromScaled (610103954717033071/1000000000000000000:ℚ) (4821866615269,4827246751261), powerIntervalFromScaled (140223596041191027/200000000000000000:ℚ) (5920498801018,5925245106484)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (220624441074462769/500000000000000000:ℚ) (2988720765872,2994244280602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (301610249146912769/500000000000000000:ℚ) (4741774494716,4747186826353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (322654021322562769/500000000000000000:ℚ) (5238174621230,5243355390716)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380)⟩,⟨powerIntervalFromScaled (110947766281/500000000000:ℚ) (1083404735220,1087092148179), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870)⟩,⟨powerIntervalFromScaled (103845053613/1000000000000:ℚ) (353181630899,354991500254), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826), powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59935418356662333/250000000000000000:ℚ) (1214460264321,1218381009742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069)⟩,⟨powerIntervalFromScaled (32880544364112667/250000000000000000:ℚ) (500581390160,502878382559), powerIntervalFromScaled (366087938772667169/1000000000000000000:ℚ) (2268657600181,2273808400253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12505766816904,12519089858097)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247725129040267169/1000000000000000000:ℚ) (1274630713907,1278651180224)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15375028054603,15406554213665)⟩,⟨powerIntervalFromScaled (1982483231840403/20000000000000000:ℚ) (329738591101,331463129954), powerIntervalFromScaled (135301444586599861/500000000000000000:ℚ) (1452160228770,1456450287952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499)⟩,⟨powerIntervalFromScaled (66546597221700139/500000000000000000:ℚ) (509433154060,511757049951), powerIntervalFromScaled (5400139187267597/20000000000000000:ℚ) (1447441861387,1451725204372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12505766816904,12519089858097), powerIntervalFromScaled (14941994551/12848736000:ℚ) (13729387173650,13750124615457)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (52479964676199861/500000000000000000:ℚ) (358793245130,360623179902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15375028054603,15406554213665), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919)⟩,⟨powerIntervalFromScaled (36692452975885241/250000000000000000:ℚ) (588568600057,591122983539), powerIntervalFromScaled (333104974960769547/1000000000000000000:ℚ) (1973507561250,1978409762783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (104438338099330453/1000000000000000000:ℚ) (356164316358,357984867780), powerIntervalFromScaled (63616272746789759/250000000000000000:ℚ) (1326154205278,1330256596017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/12848736000:ℚ) (13729387173650,13750124615457), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179428651740169547/1000000000000000000:ℚ) (791775705217,794851519562)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17137879749794,17181899427464)⟩,⟨powerIntervalFromScaled (56866478232932519/250000000000000000:ℚ) (1123792172044,1127553951180), powerIntervalFromScaled (82318479967082311/250000000000000000:ℚ) (1940093813627,1944963790370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12617926006314,12631905598734)⟩,⟨powerIntervalFromScaled (31431365751167689/250000000000000000:ℚ) (468357165739,470554157668), powerIntervalFromScaled (51815281606592481/250000000000000000:ℚ) (979603133448,983088614753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (31832944913/25697472000:ℚ) (15677307397491,15710909905054)⟩,⟨powerIntervalFromScaled (18712329826307519/250000000000000000:ℚ) (217814523184,219092543341), powerIntervalFromScaled (45543741906832311/250000000000000000:ℚ) (809730435344,812848132725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17137879749794,17181899427464), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850)⟩,⟨powerIntervalFromScaled (31154980419970631/125000000000000000:ℚ) (1286152467253,1290191525992), powerIntervalFromScaled (355071797514388703/1000000000000000000:ℚ) (2168607851085,2173681375511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12617926006314,12631905598734), powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200)⟩,⟨powerIntervalFromScaled (117739578150611297/1000000000000000000:ℚ) (425113216001,427170618701), powerIntervalFromScaled (25344441373529369/125000000000000000:ℚ) (948330492571,951751911443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/25697472000:ℚ) (15677307397491,15710909905054), powerIntervalFromScaled (649651937/513949440:ℚ) (16356738669045,16395109380896)⟩,⟨powerIntervalFromScaled (12897826016183131/125000000000000000:ℚ) (349860821360,351658752221), powerIntervalFromScaled (214948076218988703/1000000000000000000:ℚ) (1033706301505,1037299028936)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821)⟩,⟨powerIntervalFromScaled (13486421090134309/50000000000000000:ℚ) (1445238196078,1449518394270), powerIntervalFromScaled (189800302704075019/500000000000000000:ℚ) (2393350865311,2398588555848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257)⟩,⟨powerIntervalFromScaled (55689693274124981/500000000000000000:ℚ) (391653809945,393598606489), powerIntervalFromScaled (9994215763585691/50000000000000000:ℚ) (928573319403,931953454268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16356738669045,16395109380896), powerIntervalFromScaled (649651937/503872000:ℚ) (17051283521786,17094668400883)⟩,⟨powerIntervalFromScaled (6531129326239309/50000000000000000:ℚ) (495535305998,497816854498), powerIntervalFromScaled (123425652157175019/500000000000000000:ℚ) (1267999150582,1272008843457)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519)⟩,⟨powerIntervalFromScaled (144460241481560337/500000000000000000:ℚ) (1599580530344,1604068976201), powerIntervalFromScaled (201423606055343767/500000000000000000:ℚ) (2612834871632,2618201657731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724)⟩,⟨powerIntervalFromScaled (53329354634406233/500000000000000000:ℚ) (367398543532,369258987355), powerIntervalFromScaled (99329634609039663/500000000000000000:ℚ) (920184566177,923546978160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17051283521786,17094668400883), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959)⟩,⟨powerIntervalFromScaled (78579639582810337/500000000000000000:ℚ) (651095664542,653820487293), powerIntervalFromScaled (138936409977343767/500000000000000000:ℚ) (1510117926183,1514488591345)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19321548264848,19382242751021)⟩,⟨powerIntervalFromScaled (164891002337910047/500000000000000000:ℚ) (1944514640313,1949388930801), powerIntervalFromScaled (196112947097765257/500000000000000000:ℚ) (2511782907243,2517093910729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14169676111092,14193211839667)⟩,⟨powerIntervalFromScaled (63338598469934743/500000000000000000:ℚ) (473600323228,475813811730), powerIntervalFromScaled (88057514908189953/500000000000000000:ℚ) (770285741808,773310604871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959), powerIntervalFromScaled (4547563559/3426329600:ℚ) (18121504159873,18172879189452)⟩,⟨powerIntervalFromScaled (102879913440910047/500000000000000000:ℚ) (969146510202,972610743627), powerIntervalFromScaled (135644769019315257/500000000000000000:ℚ) (1457603016583,1461900793965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19321548264848,19382242751021), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750)⟩,⟨powerIntervalFromScaled (169420447360578021/500000000000000000:ℚ) (2023877887825,2028827035719), powerIntervalFromScaled (402426981654804889/1000000000000000000:ℚ) (2608812394108,2614177075532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14169676111092,14193211839667), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444)⟩,⟨powerIntervalFromScaled (125962861375795111/1000000000000000000:ℚ) (469663243999,471864353629), powerIntervalFromScaled (88173160327221979/500000000000000000:ℚ) (771779540291,774807974472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3426329600:ℚ) (18121504159873,18172879189452), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18485833287757,18539998477478)⟩,⟨powerIntervalFromScaled (109418242111828021/500000000000000000:ℚ) (1061429193702,1065075179244), powerIntervalFromScaled (285629258127604889/1000000000000000000:ℚ) (1572755152226,1577209105627)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750), powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014)⟩,⟨powerIntervalFromScaled (69514141402715289/200000000000000000:ℚ) (2101320486453,2106338086830), powerIntervalFromScaled (82459957812107513/200000000000000000:ℚ) (2703841698774,2709253598427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14630369276942,14656903145409)⟩,⟨powerIntervalFromScaled (25133294259992487/200000000000000000:ℚ) (468032797184,470228765604), powerIntervalFromScaled (35398896463444711/200000000000000000:ℚ) (775970681059,779009111079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18485833287757,18539998477478), powerIntervalFromScaled (69512757259/51394944000:ℚ) (18853962900368,18910982352449)⟩,⟨powerIntervalFromScaled (46336617386695289/200000000000000000:ℚ) (1154683766417,1158500921873), powerIntervalFromScaled (59948289880807513/200000000000000000:ℚ) (1688801530845,1693399806718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809)⟩,⟨powerIntervalFromScaled (177985113382688767/500000000000000000:ℚ) (2176712842782,2181792885891), powerIntervalFromScaled (421842932997268239/1000000000000000000:ℚ) (2796733910847,2802187027079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14630369276942,14656903145409), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777)⟩,⟨powerIntervalFromScaled (125789492805931761/1000000000000000000:ℚ) (468709318528,470907421246), powerIntervalFromScaled (89030401911661233/500000000000000000:ℚ) (782881635303,785936472218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (18853962900368,18910982352449), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099)⟩,⟨powerIntervalFromScaled (122149279259638767/500000000000000000:ℚ) (1248690099815,1252668120307), powerIntervalFromScaled (313624881426268239/1000000000000000000:ℚ) (1805535330793,1810266461743)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069)⟩,⟨powerIntervalFromScaled (364038267387667093/1000000000000000000:ℚ) (2249932235850,2255069095641), powerIntervalFromScaled (431055062527116347/1000000000000000000:ℚ) (2887358607489,2892847384582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15098789084503,15128442669783)⟩,⟨powerIntervalFromScaled (126333358901483653/1000000000000000000:ℚ) (471703927474,473911459664), powerIntervalFromScaled (179546545435332907/1000000000000000000:ℚ) (792543793757,795621412499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19601637830983,19664559805083)⟩,⟨powerIntervalFromScaled (256681849208467093/1000000000000000000:ℚ) (1343243535410,1347372415945), powerIntervalFromScaled (327278354628516347/1000000000000000000:ℚ) (1922761923325,1927614838969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069), powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918)⟩,⟨powerIntervalFromScaled (371773669241079063/1000000000000000000:ℚ) (2320862454675,2326050876641), powerIntervalFromScaled (219967428863778977/500000000000000000:ℚ) (2975591532828,2981110848299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15098789084503,15128442669783), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840)⟩,⟨powerIntervalFromScaled (63649735490121023/500000000000000000:ℚ) (477038631751,479262889829), powerIntervalFromScaled (181452939918520937/1000000000000000000:ℚ) (804997422080,808104138524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19601637830983,19664559805083), powerIntervalFromScaled (7146171307/5139494400:ℚ) (19981190200352,20047161271546)⟩,⟨powerIntervalFromScaled (268831934729479063/1000000000000000000:ℚ) (1438152946774,1442422998891), powerIntervalFromScaled (170350349445178977/500000000000000000:ℚ) (2040297569833,2045261604326)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21133726422987,21209165758566)⟩,⟨powerIntervalFromScaled (392271974581738479/1000000000000000000:ℚ) (2512218535955,2517529793087), powerIntervalFromScaled (53930379711210229/125000000000000000:ℚ) (2891195744828,2896685934863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15455181535547,15487255513407)⟩,⟨powerIntervalFromScaled (17593498353277271/125000000000000000:ℚ) (553271721576,555725457446), powerIntervalFromScaled (170684517603461521/1000000000000000000:ℚ) (735482401986,738422787971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (19981190200352,20047161271546), powerIntervalFromScaled (8445475181/6046464000:ℚ) (20172396639203,20239916899629)⟩,⟨powerIntervalFromScaled (293844491286338479/1000000000000000000:ℚ) (1639986216089,1644525319909), powerIntervalFromScaled (41814768974497729/125000000000000000:ℚ) (1985879413413,1990793326166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21133726422987,21209165758566), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914)⟩,⟨powerIntervalFromScaled (396001437435317981/1000000000000000000:ℚ) (2547556309009,2552887758536), powerIntervalFromScaled (435518887657367179/1000000000000000000:ℚ) (2931605737770,2937110336967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15455181535547,15487255513407), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15574947138387,15607843379687)⟩,⟨powerIntervalFromScaled (141651340865332821/1000000000000000000:ℚ) (558521719022,560990638442), powerIntervalFromScaled (171853051308682019/1000000000000000000:ℚ) (742927463616,745886129015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6046464000:ℚ) (20172396639203,20239916899629), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20364557158214,20433643103692)⟩,⟨powerIntervalFromScaled (299868459056917981/1000000000000000000:ℚ) (1689857994958,1694457527330), powerIntervalFromScaled (340928631535167179/1000000000000000000:ℚ) (2042312864619,2047278712277)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21472363465408,21550642878106)⟩,⟨powerIntervalFromScaled (399647206287392647/1000000000000000000:ℚ) (2582254591190,2587605138032), powerIntervalFromScaled (439510830595745817/1000000000000000000:ℚ) (2971358795747,2976876738553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15574947138387,15607843379687), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15695197097984,15728923370632)⟩,⟨powerIntervalFromScaled (142661120151654183/1000000000000000000:ℚ) (564409122757,566894979207), powerIntervalFromScaled (173127327667307353/1000000000000000000:ℚ) (751073760893,754052296441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20364557158214,20433643103692), powerIntervalFromScaled (144872381951/102789888000:ℚ) (20557672188219,20628340365859)⟩,⟨powerIntervalFromScaled (305833674315392647/1000000000000000000:ℚ) (1739715783317,1744373475060), powerIntervalFromScaled (347280579371045817/1000000000000000000:ℚ) (2098731711486,2103747095079)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21472363465408,21550642878106), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283)⟩,⟨powerIntervalFromScaled (403209144640633111/1000000000000000000:ℚ) (2616300919018,2621669511053), powerIntervalFromScaled (55427339137918623/125000000000000000:ℚ) (3010441663754,3015971932219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15695197097984,15728923370632), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540)⟩,⟨powerIntervalFromScaled (17972186008868877/125000000000000000:ℚ) (570941111886,573445649579), powerIntervalFromScaled (174507492101766889/1000000000000000000:ℚ) (759929250969,762929232945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (20557672188219,20628340365859), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325)⟩,⟨powerIntervalFromScaled (311740016921733111/1000000000000000000:ℚ) (1789539917401,1794253544198), powerIntervalFromScaled (44196732513443623/125000000000000000:ℚ) (2155116229736,2160178800246)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21813821302461,21894990416583)⟩,⟨powerIntervalFromScaled (406687117446255781/1000000000000000000:ℚ) (2649683167144,2655068794328), powerIntervalFromScaled (44724238340467577/100000000000000000:ℚ) (3048841418498,3054383041391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540), powerIntervalFromScaled (64166217079/51394944000:ℚ) (15937150796567,15972560519069)⟩,⟨powerIntervalFromScaled (14500060634672423/100000000000000000:ℚ) (578125482787,580650435247), powerIntervalFromScaled (175993688554144219/1000000000000000000:ℚ) (769502429252,772525417932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325), powerIntervalFromScaled (1948955811/1370531840:ℚ) (20946767495856,21020649983371)⟩,⟨powerIntervalFromScaled (317587368100755781/1000000000000000000:ℚ) (1839311261319,1844078643877), powerIntervalFromScaled (35980834008347577/100000000000000000:ℚ) (2211447182777,2216554641170)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21813821302461,21894990416583), powerIntervalFromScaled (149579984927/102789888000:ℚ) (21985608682047,22068241335156)⟩,⟨powerIntervalFromScaled (410080991073977361/1000000000000000000:ℚ) (2682389541993,2687791235463), powerIntervalFromScaled (90196338263617591/200000000000000000:ℚ) (3086545462336,3092097514237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (15937150796567,15972560519069), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16058854888658,16095118071235)⟩,⟨powerIntervalFromScaled (29266127014802409/200000000000000000:ℚ) (585970639909,588517728505), powerIntervalFromScaled (177586059515422639/1000000000000000000:ℚ) (779802320911,782849859001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (20946767495856,21020649983371), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21142748626501,21218263293383)⟩,⟨powerIntervalFromScaled (323375610413477361/1000000000000000000:ℚ) (1889011182713,1893830186853), powerIntervalFromScaled (73196777428157591/200000000000000000:ℚ) (2267705800760,2272855897976)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (21985608682047,22068241335156), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22158102054192,22242210747166)⟩,⟨powerIntervalFromScaled (413390633283292759/1000000000000000000:ℚ) (2714408575763,2719825406938), powerIntervalFromScaled (454636488222404847/1000000000000000000:ℚ) (3123541517502,3129103117897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16058854888658,16095118071235), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16181044043724,16218168537420)⟩,⟨powerIntervalFromScaled (147767732752195153/1000000000000000000:ℚ) (594485585625,597056518081), powerIntervalFromScaled (179284746055607241/1000000000000000000:ℚ) (790838471777,793912082823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21142748626501,21218263293383), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21339685974198,21416849570865)⟩,⟨powerIntervalFromScaled (329104627728692759/1000000000000000000:ℚ) (1938621530217,1943490066918), powerIntervalFromScaled (372100370592304847/1000000000000000000:ℚ) (2323873761086,2329064297982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22158102054192,22242210747166), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797)⟩,⟨powerIntervalFromScaled (416615913195582837/1000000000000000000:ℚ) (2745729120773,2751160200437), powerIntervalFromScaled (91641325405117931/200000000000000000:ℚ) (3159817620679,3165387933038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16181044043724,16218168537420), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375)⟩,⟨powerIntervalFromScaled (29862411263322069/200000000000000000:ℚ) (603679909253,606276378109), powerIntervalFromScaled (181089887851217163/1000000000000000000:ℚ) (802620938697,805722125462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21339685974198,21416849570865), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457)⟩,⟨powerIntervalFromScaled (334774305196182837/1000000000000000000:ℚ) (1988124612575,1993040637972), powerIntervalFromScaled (75631532238317931/200000000000000000:ℚ) (2379933170269,2385161997527)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22505207826418,22592306227265)⟩,⟨powerIntervalFromScaled (104939175316765117/250000000000000000:ℚ) (2776340344124,2781784821505), powerIntervalFromScaled (115422990533678119/250000000000000000:ℚ) (3195362117853,3200940348704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16426878242684,16465748994222)⟩,⟨powerIntervalFromScaled (37740940292396881/250000000000000000:ℚ) (613563775305,616187456353), powerIntervalFromScaled (45750405803209883/250000000000000000:ℚ) (815160279388,818290522204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457), powerIntervalFromScaled (148770293573/102789888000:ℚ) (21736431008141,21816942916950)⟩,⟨powerIntervalFromScaled (85096132305065117/250000000000000000:ℚ) (2037503179253,2042464694586), powerIntervalFromScaled (96038907775803119/250000000000000000:ℚ) (2435866547021,2441131565025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22505207826418,22592306227265), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22679820749441,22768432880821)⟩,⟨powerIntervalFromScaled (422812869262144283/1000000000000000000:ℚ) (2806231722661,2811688784500), powerIntervalFromScaled (232546174712957717/500000000000000000:ℚ) (3230163659451,3235749057440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16426878242684,16465748994222), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16550523635115,16590279374463)⟩,⟨powerIntervalFromScaled (76361500604942283/500000000000000000:ℚ) (624147911065,626800461736), powerIntervalFromScaled (185020089111255717/1000000000000000000:ℚ) (828467541860,831628296960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (21736431008141,21816942916950), powerIntervalFromScaled (14941994551/10278988800:ℚ) (21936239533921,22018450925299)⟩,⟨powerIntervalFromScaled (345935187434444283/1000000000000000000:ℚ) (2086740402401,2091745453932), powerIntervalFromScaled (195047076936857717/500000000000000000:ℚ) (2491656806458,2496955965133)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22679820749441,22768432880821), powerIntervalFromScaled (304736940169/205579776000:ℚ) (22855140710920,22945279198757)⟩,⟨powerIntervalFromScaled (212892145114341747/500000000000000000:ℚ) (2835393038230,2840861907840), powerIntervalFromScaled (7318869472113151/15625000000000000:ℚ) (3264211195735,3269803050682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16550523635115,16590279374463), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16674654787605,16715303447982)⟩,⟨powerIntervalFromScaled (4830935276945573/31250000000000000:ℚ) (635443593579,638126651302), powerIntervalFromScaled (93572710601958253/500000000000000000:ℚ) (842554253470,845746951288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (21936239533921,22018450925299), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22137005955847,22220933780642)⟩,⟨powerIntervalFromScaled (175713084338341747/500000000000000000:ℚ) (2135819860059,2140866538950), powerIntervalFromScaled (12374159512616927/31250000000000000:ℚ) (2547287245330,2552618543958)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (22855140710920,22945279198757), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416)⟩,⟨powerIntervalFromScaled (4286708384722721/10000000000000000:ℚ) (2863814373191,2869294309511), powerIntervalFromScaled (471637711231555831/1000000000000000000:ℚ) (3297493972462,3303091614407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16674654787605,16715303447982), powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046)⟩,⟨powerIntervalFromScaled (156564695105444169/1000000000000000000:ℚ) (647462636141,650177816657), powerIntervalFromScaled (1893777538592279/10000000000000000:ℚ) (857432409648,860658453093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22137005955847,22220933780642), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311)⟩,⟨powerIntervalFromScaled (3568573629649721/10000000000000000:ℚ) (2184725520488,2189811962643), powerIntervalFromScaled (401792358921055831/1000000000000000000:ℚ) (2602741528194,2608103015199)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23385345414955,23480139037559)⟩,⟨powerIntervalFromScaled (416515338612633883/1000000000000000000:ℚ) (2744750695842,2750181338697), powerIntervalFromScaled (246341554762413171/500000000000000000:ℚ) (3516991574898,3522614751912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17049964531396,17093339757842)⟩,⟨powerIntervalFromScaled (72998409223436829/500000000000000000:ℚ) (583998421922,586539960884), powerIntervalFromScaled (206674271101466117/1000000000000000000:ℚ) (975511349146,978988536402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028)⟩,⟨powerIntervalFromScaled (347271610554433883/1000000000000000000:ℚ) (2098651700191,2103667015192), powerIntervalFromScaled (214046406535863171/500000000000000000:ℚ) (2858115739247,2863593491345)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23385345414955,23480139037559), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219)⟩,⟨powerIntervalFromScaled (105387690760796119/250000000000000000:ℚ) (2793874959994,2799326878901), powerIntervalFromScaled (19954400846692467/40000000000000000:ℚ) (3582275926388,3587902595733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17049964531396,17093339757842), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876)⟩,⟨powerIntervalFromScaled (6015518854679533/40000000000000000:ℚ) (610112349523,612726556067), powerIntervalFromScaled (52996831328178881/250000000000000000:ℚ) (1012756603375,1016308330677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585)⟩,⟨powerIntervalFromScaled (89380474064096119/250000000000000000:ℚ) (2190733850972,2195825061963), powerIntervalFromScaled (17585085260156467/40000000000000000:ℚ) (2972519544913,2978037865064)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24102199193538,24203378297564)⟩,⟨powerIntervalFromScaled (106561038413175871/250000000000000000:ℚ) (2839914788228,2845385447553), powerIntervalFromScaled (1971460606645093/3906250000000000:ℚ) (3644289447536,3649917749060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17557188588908,17604311532605)⟩,⟨powerIntervalFromScaled (4850398787336131/31250000000000000:ℚ) (639226498888,641919704295), powerIntervalFromScaled (54432765564699129/250000000000000000:ℚ) (1053523887730,1057154800809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176)⟩,⟨powerIntervalFromScaled (91882684870850871/250000000000000000:ℚ) (2281868711017,2287029203846), powerIntervalFromScaled (3522819690330811/7812500000000000:ℚ) (3085931504851,3091483392594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24102199193538,24203378297564), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165)⟩,⟨powerIntervalFromScaled (430594566446608391/1000000000000000000:ℚ) (2882806360547,2888293451261), powerIntervalFromScaled (2040734877511971/4000000000000000:ℚ) (3702957981153,3708586341155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17557188588908,17604311532605), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046)⟩,⟨powerIntervalFromScaled (641889345735629/4000000000000000:ℚ) (671458703005,674236999919), powerIntervalFromScaled (223906494016391609/1000000000000000000:ℚ) (1097929962652,1101644382335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176), powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497)⟩,⟨powerIntervalFromScaled (377297318622008391/1000000000000000000:ℚ) (2371944577909,2377168073251), powerIntervalFromScaled (1847892971244771/4000000000000000:ℚ) (3198236291821,3203815136460)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165), powerIntervalFromScaled (158503137431/102789888000:ℚ) (24830398386263,24938168916188)⟩,⟨powerIntervalFromScaled (434601074753811147/1000000000000000000:ℚ) (2922490309467,2927991733167), powerIntervalFromScaled (515328380663616861/1000000000000000000:ℚ) (3758211636476,3763838751706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18072206680609,18123206856898)⟩,⟨powerIntervalFromScaled (166167825265383139/1000000000000000000:ℚ) (706933903605,709803115088), powerIntervalFromScaled (230514614873888853/1000000000000000000:ℚ) (1146097444231,1149899336316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185)⟩,⟨powerIntervalFromScaled (386820828218011147/1000000000000000000:ℚ) (2460854688538,2466135237005), powerIntervalFromScaled (472783180563316861/1000000000000000000:ℚ) (3309323088991,3314922663712)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (24830398386263,24938168916188), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25198757549956,25309901626587)⟩,⟨powerIntervalFromScaled (438262768618209759/1000000000000000000:ℚ) (2958911638081,2964425490826), powerIntervalFromScaled (260063432766029091/500000000000000000:ℚ) (3809984706761,3815609528238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18072206680609,18123206856898), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18332641850117,18385629608665)⟩,⟨powerIntervalFromScaled (86150168130070909/500000000000000000:ℚ) (745783638370,748749285953), powerIntervalFromScaled (237556401947190241/1000000000000000000:ℚ) (1198154449435,1202047394122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238)⟩,⟨powerIntervalFromScaled (396100478388609759/1000000000000000000:ℚ) (2548496920110,2553828896822), powerIntervalFromScaled (241674916598579091/500000000000000000:ℚ) (3419085342370,3424699797989)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25198757549956,25309901626587), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25569959086092,25684528918295)⟩,⟨powerIntervalFromScaled (220789377109902063/500000000000000000:ℚ) (2992019649192,2997544205158), powerIntervalFromScaled (524578158797753687/1000000000000000000:ℚ) (3858215596478,3863837313149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18332641850117,18385629608665), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18595029544629,18650037739770)⟩,⟨powerIntervalFromScaled (178870959054746313/1000000000000000000:ℚ) (788145542957,791212813841), powerIntervalFromScaled (122516407882047937/500000000000000000:ℚ) (1254234249104,1258221410078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434)⟩,⟨powerIntervalFromScaled (202567747132602063/500000000000000000:ℚ) (2634773524503,2640151623195), powerIntervalFromScaled (493672317511653687/1000000000000000000:ℚ) (3527420538659,3533044397026)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25569959086092,25684528918295), powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405)⟩,⟨powerIntervalFromScaled (444548153325244583/1000000000000000000:ℚ) (3021767884762,3027301579738), powerIntervalFromScaled (528681263080026159/1000000000000000000:ℚ) (3902846757376,3908464779617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18595029544629,18650037739770), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676)⟩,⟨powerIntervalFromScaled (185880764992873841/1000000000000000000:ℚ) (834162873269,837336586825), powerIntervalFromScaled (252944800821055417/1000000000000000000:ℚ) (1314474931617,1318559024857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733)⟩,⟨powerIntervalFromScaled (413925115464344583/1000000000000000000:ℚ) (2719590891375,2725010118106), powerIntervalFromScaled (503749766912826159/1000000000000000000:ℚ) (3634230005254,3639858152372)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26700637667778,26825800394100)⟩,⟨powerIntervalFromScaled (411754533070171231/1000000000000000000:ℚ) (2698564855543,2703974268882), powerIntervalFromScaled (57076762717585469/100000000000000000:ℚ) (4370061879077,4375595990010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19393920956007,19455189149613)⟩,⟨powerIntervalFromScaled (16629349727284531/100000000000000000:ℚ) (707723292500,710594495446), powerIntervalFromScaled (296708855806228769/1000000000000000000:ℚ) (1663639879998,1668207929607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759)⟩,⟨powerIntervalFromScaled (387053025889871231/1000000000000000000:ℚ) (2463035602027,2468317487486), powerIntervalFromScaled (55809480074175469/100000000000000000:ℚ) (4227588690091,4233156879873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26700637667778,26825800394100), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (207341883388787231/500000000000000000:ℚ) (2726952213637,2732374817226), powerIntervalFromScaled (577805042770478729/1000000000000000000:ℚ) (4449834561849,4455346475943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19393920956007,19455189149613), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (182120030353021271/1000000000000000000:ℚ) (809369997748,812486860382), powerIntervalFromScaled (157993952199762769/500000000000000000:ℚ) (1825653256705,1830406095475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (201064854250687231/500000000000000000:ℚ) (2605968080715,2611331268188), powerIntervalFromScaled (577805042770478729/1000000000000000000:ℚ) (4449834561849,4455346475943)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T11Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T11Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T11Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T11Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T11Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T11Pack4Fast.wy smallRowParametersB0T11Pack4Fast.wz smallRowParametersB0T11Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T12Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7872220273129/8000000000000:ℚ),(4601436273129/8000000000000:ℚ),(-74511/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (31885837/160609200:ℚ) (329925451645,335303082401)⟩,⟨powerIntervalFromScaled (16496272582137231/500000000000000000:ℚ) (64997932666,65500289980), powerIntervalFromScaled (70715758810147577/100000000000000000:ℚ) (5995939696475,6000630321829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (85987307/3212184000:ℚ) (4811800343,4989203976)⟩,⟨powerIntervalFromScaled (240590017037231/500000000000000000:ℚ) (126605936,128807614), powerIntervalFromScaled (55838343008077577/100000000000000000:ℚ) (4230816597685,4236384095703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (3978399/2141456000:ℚ) (17281771,18403411)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55838343008077577/100000000000000000:ℚ) (4230816597685,4236384095703)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (329925451645,335303082401), powerIntervalFromScaled (12240313/200761500:ℚ) (27326657470,28101881119)⟩,⟨powerIntervalFromScaled (508542609987933111/1000000000000000000:ℚ) (3685388085383,3691016577969), powerIntervalFromScaled (224998571340507311/250000000000000000:ℚ) (8559515002549,8561550652529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/3212184000:ℚ) (4811800343,4989203976), powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196)⟩,⟨powerIntervalFromScaled (485478845680233111/1000000000000000000:ℚ) (3441340150203,3446956960356), powerIntervalFromScaled (216740724379882311/250000000000000000:ℚ) (8099849435529,8102459486282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (17281771,18403411), powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467)⟩,⟨powerIntervalFromScaled (464536888753133111/1000000000000000000:ℚ) (3224470445461,3230054710362), powerIntervalFromScaled (216615562236207311/250000000000000000:ℚ) (8092945573645,8095563953392)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (27326657470,28101881119), powerIntervalFromScaled (306312941/1606092000:ℚ) (303133053596,308197665759)⟩,⟨powerIntervalFromScaled (208456809966835241/250000000000000000:ℚ) (7647038190432,7650175121060), powerIntervalFromScaled (491297401029849861/500000000000000000:ℚ) (9744134141410,9744520273832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196), powerIntervalFromScaled (1776981197/6424368000:ℚ) (664214895583,672806357527)⟩,⟨powerIntervalFromScaled (199341592672635241/250000000000000000:ℚ) (7158604200326,7162263455338), powerIntervalFromScaled (479949945381649861/500000000000000000:ℚ) (9413737961603,9414607487836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833)⟩,⟨powerIntervalFromScaled (188891124939985241/250000000000000000:ℚ) (6611585417686,6615769006869), powerIntervalFromScaled (469594561847899861/500000000000000000:ℚ) (9115454311923,9116745058038)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (303133053596,308197665759), powerIntervalFromScaled (1433642201/6424368000:ℚ) (422248264158,428629215364)⟩,⟨powerIntervalFromScaled (941061342642432831/1000000000000000000:ℚ) (9142291085827,9143544537411), powerIntervalFromScaled (978892112654281887/1000000000000000000:ℚ) (9689979162701,9690445715359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (664214895583,672806357527), powerIntervalFromScaled (310303069/1027898880:ℚ) (798828003040,808453273635)⟩,⟨powerIntervalFromScaled (903078936815332831/1000000000000000000:ℚ) (8602857302499,8604836814755), powerIntervalFromScaled (942783928455581887/1000000000000000000:ℚ) (9167005456263,9168224456390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1276864553479,1289380539872)⟩,⟨powerIntervalFromScaled (854986210191632831/1000000000000000000:ℚ) (7935214785420,7938020990398), powerIntervalFromScaled (901267759969781887/1000000000000000000:ℚ) (8577399977973,8579412503524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (422248264158,428629215364), powerIntervalFromScaled (821016319/3212184000:ℚ) (562255097060,569977730061)⟩,⟨powerIntervalFromScaled (950935639089782227/1000000000000000000:ℚ) (9284251522868,9285305702423), powerIntervalFromScaled (494282642800080749/500000000000000000:ℚ) (9831662318221,9831917500843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (798828003040,808453273635), powerIntervalFromScaled (1401204777/4282912000:ℚ) (946561391913,957196632434)⟩,⟨powerIntervalFromScaled (912213748852482227/1000000000000000000:ℚ) (8731623500487,8733434272286), powerIntervalFromScaled (475453655855980749/500000000000000000:ℚ) (9283843258510,9284898015928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1276864553479,1289380539872), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856)⟩,⟨powerIntervalFromScaled (857394805610282227/1000000000000000000:ℚ) (7968236292490,7971003568668), powerIntervalFromScaled (451551828334030749/500000000000000000:ℚ) (8603204925188,8605183985847)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (562255097060,569977730061), powerIntervalFromScaled (74016923/256974720:ℚ) (723468654619,732529827408)⟩,⟨powerIntervalFromScaled (956403457065667579/1000000000000000000:ℚ) (9363164019286,9364105991856), powerIntervalFromScaled (99387998952649719/100000000000000000:ℚ) (9909788772145,9909926065708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (946561391913,957196632434), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1107531757254,1119142286061)⟩,⟨powerIntervalFromScaled (917742211200367579/1000000000000000000:ℚ) (8809853027759,8811559865875), powerIntervalFromScaled (95544936004119719/100000000000000000:ℚ) (9349378813611,9350340461028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258)⟩,⟨powerIntervalFromScaled (855759346980667579/1000000000000000000:ℚ) (7945809561791,7948603299489), powerIntervalFromScaled (90091817348419719/100000000000000000:ℚ) (8572489104465,8574507985220)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (723468654619,732529827408), powerIntervalFromScaled (3909236587/12848736000:ℚ) (812116937295,821838065109)⟩,⟨powerIntervalFromScaled (241732813980465787/250000000000000000:ℚ) (9515708340131,9516430536487), powerIntervalFromScaled (986573422111142411/1000000000000000000:ℚ) (9802433241530,9802732286220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1107531757254,1119142286061), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1193015116235,1205097074192)⟩,⟨powerIntervalFromScaled (232151338753390787/250000000000000000:ℚ) (8964223992638,8965722635049), powerIntervalFromScaled (948167111847642411/1000000000000000000:ℚ) (9244377902451,9245488390092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1847547719883,1862393788211)⟩,⟨powerIntervalFromScaled (215718920902915787/250000000000000000:ℚ) (8043542999535,8046220716920), powerIntervalFromScaled (886465734065842411/1000000000000000000:ℚ) (8370262404786,8372539229450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (812116937295,821838065109), powerIntervalFromScaled (257351689/803046000:ℚ) (906170094168,916540920014)⟩,⟨powerIntervalFromScaled (38653938668681967/40000000000000000:ℚ) (9507243142794,9507977633663), powerIntervalFromScaled (246491519426787333/250000000000000000:ℚ) (9793526512347,9793838896325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1193015116235,1205097074192), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171)⟩,⟨powerIntervalFromScaled (37142546540053967/40000000000000000:ℚ) (8963629882558,8965129334054), powerIntervalFromScaled (236969064953287333/250000000000000000:ℚ) (9240192130277,9241308513706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1847547719883,1862393788211), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424)⟩,⟨powerIntervalFromScaled (34359076827041967/40000000000000000:ℚ) (7989950927017,7992692490038), powerIntervalFromScaled (220605749862087333/250000000000000000:ℚ) (8313973532528,8316320835076)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (15/64:ℚ) (468287765457,475131362883)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (906170094168,916540920014), powerIntervalFromScaled (4326017461/12848736000:ℚ) (1005659103240,1016666493318)⟩,⟨powerIntervalFromScaled (482333201436385161/500000000000000000:ℚ) (9482824268803,9483594160159), powerIntervalFromScaled (984264647560379567/1000000000000000000:ℚ) (9768588885370,9768938551719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1374043015312,1387029299929)⟩,⟨powerIntervalFromScaled (463815061105835161/500000000000000000:ℚ) (8950330111267,8951847659218), powerIntervalFromScaled (946696855642979567/1000000000000000000:ℚ) (9223225105045,9224365357383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2106964273894,2122572767411)⟩,⟨powerIntervalFromScaled (427037887731735161/500000000000000000:ℚ) (7922744377877,7925565229585), powerIntervalFromScaled (877380112398979567/1000000000000000000:ℚ) (8243931049660,8246365237639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (468287765457,475131362883), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (4326017461/12848736000:ℚ) (1005659103240,1016666493318), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1110613576244,1122241633210)⟩,⟨powerIntervalFromScaled (961885748018046973/1000000000000000000:ℚ) (9442501372331,9443329510273), powerIntervalFromScaled (981469952496289007/1000000000000000000:ℚ) (9727671966136,9728082593639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1374043015312,1387029299929), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1469612319891,1483029159557)⟩,⟨powerIntervalFromScaled (925806995383346973/1000000000000000000:ℚ) (8924375164078,8925927940923), powerIntervalFromScaled (944631561289089007/1000000000000000000:ℚ) (9193537818590,9194719719793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2106964273894,2122572767411), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2243409339972,2259356623023)⟩,⟨powerIntervalFromScaled (848174249036746973/1000000000000000000:ℚ) (7842063606843,7844978493282), powerIntervalFromScaled (871339435430889007/1000000000000000000:ℚ) (8160281961824,8162818722512)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1110613576244,1122241633210), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1337031245688,1349842400436)⟩,⟨powerIntervalFromScaled (946352459870863607/1000000000000000000:ℚ) (9218272491247,9219419701854), powerIntervalFromScaled (983650786678069033/1000000000000000000:ℚ) (9759596647174,9759959733315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1469612319891,1483029159557), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757)⟩,⟨powerIntervalFromScaled (912821698438763607/1000000000000000000:ℚ) (8740215163886,8742014573165), powerIntervalFromScaled (947750912313369033/1000000000000000000:ℚ) (9238388391028,9239507314186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2243409339972,2259356623023), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397)⟩,⟨powerIntervalFromScaled (826698737674763607/1000000000000000000:ℚ) (7550728135767,7553971929436), powerIntervalFromScaled (870371210305269033/1000000000000000000:ℚ) (8146899943993,8149452992925)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1337031245688,1349842400436), powerIntervalFromScaled (144618763/321218400:ℚ) (1856628962453,1871504512738)⟩,⟨powerIntervalFromScaled (907005005082633071/1000000000000000000:ℚ) (8658124344153,8660031790147), powerIntervalFromScaled (195993879657011027/200000000000000000:ℚ) (9705725336491,9706168553579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371)⟩,⟨powerIntervalFromScaled (881139590319333071/1000000000000000000:ℚ) (8296129669288,8298499192404), powerIntervalFromScaled (189316086278851027/200000000000000000:ℚ) (9221550759850,9222693365046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695)⟩,⟨powerIntervalFromScaled (776695602086933071/1000000000000000000:ℚ) (6886353997829,6890282511896), powerIntervalFromScaled (172137569691451027/200000000000000000:ℚ) (8013454967952,8016168597355)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1856628962453,1871504512738), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (471013551877462769/500000000000000000:ℚ) (9156144451879,9157378604627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (458118484729762769/500000000000000000:ℚ) (8788531077383,8790266348819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (162086825340928823/250000000000000000:ℚ) (5274634002969,5279794843953), powerIntervalFromScaled (405979980903762769/500000000000000000:ℚ) (7352852592235,7356310029616)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (674132563/803046000:ℚ) (6912741261498,6924848126868)⟩,⟨powerIntervalFromScaled (1088012968283/2500000000000:ℚ) (2928489134897,2933992653262), powerIntervalFromScaled (436123625605014839/500000000000000000:ℚ) (8172835484768,8175356935172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968)⟩,⟨powerIntervalFromScaled (663343144129/1250000000000:ℚ) (3924587864754,3930203804174), powerIntervalFromScaled (436123625605014839/500000000000000000:ℚ) (8172835484768,8175356935172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8489964557589,8496553888090)⟩,⟨powerIntervalFromScaled (278034611191/1000000000000:ℚ) (1511416068728,1515788499822), powerIntervalFromScaled (362854330063614839/500000000000000000:ℚ) (6229578197638,6234087263001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6912741261498,6924848126868), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (174864716851739759/250000000000000000:ℚ) (5899828793089,5904590098792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (55138444202412667/250000000000000000:ℚ) (1073747970203,1077417263532), powerIntervalFromScaled (198795531975439759/250000000000000000:ℚ) (7129675410779,7133364038372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8489964557589,8496553888090), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135434134449464759/250000000000000000:ℚ) (4045950542852,4051551501418)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (524841727376566889/1000000000000000000:ℚ) (3861077561146,3866699064498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (776530273998666889/1000000000000000000:ℚ) (6884190255560,6888120844595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (151408550855807311/250000000000000000:ℚ) (4769809761118,4775211056469)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23046269383676,23138079218893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (57155126363567577/100000000000000000:ℚ) (4378921745975,4384453500772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420)⟩,⟨powerIntervalFromScaled (3695089581162423/100000000000000000:ℚ) (76831909128,77405932559), powerIntervalFromScaled (547034760639091609/1000000000000000000:ℚ) (4104498731388,4110090462485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861)⟩,⟨powerIntervalFromScaled (8409119845908391/1000000000000000000:ℚ) (8640453044,8734136870), powerIntervalFromScaled (61875758403247577/100000000000000000:ℚ) (4923167357617,4928503864750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23046269383676,23138079218893), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (24623469183687231/500000000000000000:ℚ) (117409349464,118209874286), powerIntervalFromScaled (781627614589416861/1000000000000000000:ℚ) (6951002796093,6954868836193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (277191259070062769/500000000000000000:ℚ) (4186143033605,4191719769775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (48020431140087231/500000000000000000:ℚ) (314710557865,316379061452), powerIntervalFromScaled (781627614589416861/1000000000000000000:ℚ) (6951002796093,6954868836193)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T12Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T12Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (322836769/535364000:ℚ) (3439571780105,3457013208187)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (172850660409462769/500000000000000000:ℚ) (2084658240976,2089661487730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (120138137/321218400:ℚ) (1255387527536,1267794912794)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3439571780105,3457013208187), powerIntervalFromScaled (120138137/160609200:ℚ) (5419398669894,5435155773879)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130626699777857311/250000000000000000:ℚ) (3835747543907,3841370822313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1255387527536,1267794912794), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (259091020641933111/1000000000000000000:ℚ) (1361896057651,1366053471213), powerIntervalFromScaled (185231306092082311/250000000000000000:ℚ) (6423358780960,6427707081052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779)⟩,⟨powerIntervalFromScaled (197092860721933111/1000000000000000000:ℚ) (909494107965,912833764322), powerIntervalFromScaled (179946720235757311/250000000000000000:ℚ) (6154684522326,6159253269687)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5419398669894,5435155773879), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5988453520096,6003023779903)⟩,⟨powerIntervalFromScaled (66086157113235241/250000000000000000:ℚ) (1402857570854,1407076278506), powerIntervalFromScaled (388665197179469547/1000000000000000000:ℚ) (2478195070677,2483486168044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (713423611/1284873600:ℚ) (2889799575818,2906851542705)⟩,⟨powerIntervalFromScaled (143490463043185241/250000000000000000:ℚ) (4406212344392,4411736669768), powerIntervalFromScaled (679992335533969547/1000000000000000000:ℚ) (5659056448774,5663984229536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020)⟩,⟨powerIntervalFromScaled (124653495960310241/250000000000000000:ℚ) (3579668135728,3585294700674), powerIntervalFromScaled (618072584420169547/1000000000000000000:ℚ) (4915123909248,4920463997874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5988453520096,6003023779903), powerIntervalFromScaled (878544601/1070728000:ℚ) (6587469549758,6600514267867)⟩,⟨powerIntervalFromScaled (5378352509668403/20000000000000000:ℚ) (1438829704992,1443100728530), powerIntervalFromScaled (193241057898549861/500000000000000000:ℚ) (2457674454550,2462953048098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2889799575818,2906851542705), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426)⟩,⟨powerIntervalFromScaled (11939977356550403/20000000000000000:ℚ) (4669756393517,4675195910820), powerIntervalFromScaled (348173755112449861/500000000000000000:ℚ) (5861128974092,5865918066502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610)⟩,⟨powerIntervalFromScaled (10140289654182403/20000000000000000:ℚ) (3669052044401,3674680545386), powerIntervalFromScaled (310521022370949861/500000000000000000:ℚ) (4950022750481,4955347154489)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6587469549758,6600514267867), powerIntervalFromScaled (431016251/513949440:ℚ) (6898259902272,6910410085732)⟩,⟨powerIntervalFromScaled (292883255605632831/1000000000000000000:ℚ) (1632072939530,1636602243399), powerIntervalFromScaled (350458463038081887/1000000000000000000:ℚ) (2127143626674,2132183073421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3519453733499,3536915357120)⟩,⟨powerIntervalFromScaled (630232728466832831/1000000000000000000:ℚ) (5058540318567,5063813560946), powerIntervalFromScaled (678973840491881887/1000000000000000000:ℚ) (5646548491747,5651484498767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011)⟩,⟨powerIntervalFromScaled (532444369777732831/1000000000000000000:ℚ) (3943924918572,3949538850751), powerIntervalFromScaled (588981037755081887/1000000000000000000:ℚ) (4577472539391,4582944407543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6898259902272,6910410085732), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7216596085815,7227761425026)⟩,⟨powerIntervalFromScaled (285157269593282227/1000000000000000000:ℚ) (1568920187970,1573369153374), powerIntervalFromScaled (170482060894380749/500000000000000000:ℚ) (2042626713846,2047592843601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3519453733499,3536915357120), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245)⟩,⟨powerIntervalFromScaled (631798378671382227/1000000000000000000:ℚ) (5077102033274,5082366166146), powerIntervalFromScaled (339422369333030749/500000000000000000:ℚ) (5644963652779,5649900699099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359)⟩,⟨powerIntervalFromScaled (525880633159982227/1000000000000000000:ℚ) (3872365204977,3877985835400), powerIntervalFromScaled (290508320527030749/500000000000000000:ℚ) (4486394037816,4491895046407)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7216596085815,7227761425026), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7378599430239,7389237914266)⟩,⟨powerIntervalFromScaled (290732648379867579/1000000000000000000:ℚ) (1614413065610,1618920286948), powerIntervalFromScaled (319070281072255561/1000000000000000000:ℚ) (1852003324771,1856784083367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3858828662479,3876282515512)⟩,⟨powerIntervalFromScaled (642028188255267579/1000000000000000000:ℚ) (5198920658079,5204122450012), powerIntervalFromScaled (666342154188355561/1000000000000000000:ℚ) (5492165508212,5497199534794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4960821883817,4977330827975)⟩,⟨powerIntervalFromScaled (531923357008967579/1000000000000000000:ℚ) (3938229259926,3943843798420), powerIntervalFromScaled (560349226395355561/1000000000000000000:ℚ) (4252822351513,4258385033376)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7378599430239,7389237914266), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7542495869707,7552584244649)⟩,⟨powerIntervalFromScaled (2221944878549117/7812500000000000:ℚ) (1562846149034,1567287184781), powerIntervalFromScaled (31224555620859719/100000000000000000:ℚ) (1793825538313,1798543876344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3858828662479,3876282515512), powerIntervalFromScaled (331943657/513949440:ℚ) (3975610158596,3993027966055)⟩,⟨powerIntervalFromScaled (10005696442401359/15625000000000000:ℚ) (5179046605981,5184258868981), powerIntervalFromScaled (66422263298459719/100000000000000000:ℚ) (5466396525381,5471446272237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4960821883817,4977330827975), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732)⟩,⟨powerIntervalFromScaled (16437214738937093/31250000000000000:ℚ) (3873563562608,3879184097401), powerIntervalFromScaled (55402331085079719/100000000000000000:ℚ) (4182139669741,4187717198314)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7542495869707,7552584244649), powerIntervalFromScaled (267237269/302323200:ℚ) (7708287573695,7717802364099)⟩,⟨powerIntervalFromScaled (69333706505715787/250000000000000000:ℚ) (1505803885306,1510168669568), powerIntervalFromScaled (304670700602342411/1000000000000000000:ℚ) (1729958887823,1734605372206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3975610158596,3993027966055), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4094224689986,4111589249932)⟩,⟨powerIntervalFromScaled (159489034359890787/250000000000000000:ℚ) (5150318268485,5155545461527), powerIntervalFromScaled (661359271713442411/1000000000000000000:ℚ) (5431646135154,5436716787284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5282833240261,5298834177113)⟩,⟨powerIntervalFromScaled (129807911180365787/250000000000000000:ℚ) (3800308426232,3805933758571), powerIntervalFromScaled (546870692101042411/1000000000000000000:ℚ) (4102681618564,4108273655337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7708287573695,7717802364099), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7875976691768,7884894202463)⟩,⟨powerIntervalFromScaled (10780525538885967/40000000000000000:ℚ) (1443535712342,1447813477441), powerIntervalFromScaled (74087253516787333/250000000000000000:ℚ) (1660662342086,1665226776456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4094224689986,4111589249932), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026)⟩,⟨powerIntervalFromScaled (25392226752633967/40000000000000000:ℚ) (5112816701233,5118063015086), powerIntervalFromScaled (164438825609512333/250000000000000000:ℚ) (5388009312858,5393105734831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5282833240261,5298834177113), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928)⟩,⟨powerIntervalFromScaled (20465932981025967/40000000000000000:ℚ) (3718660948885,3724289082518), powerIntervalFromScaled (134723611852637333/250000000000000000:ℚ) (4014655942647,4020261303447)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (15/64:ℚ) (468287765457,475131362883)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7875976691768,7884894202463), powerIntervalFromScaled (7726969997/8565824000:ℚ) (8045565353969,8053861671863)⟩,⟨powerIntervalFromScaled (130473442509135161/500000000000000000:ℚ) (1376321175150,1380500386511), powerIntervalFromScaled (287283987800379567/1000000000000000000:ℚ) (1586223859276,1590695217742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4336964070763,4354169413879)⟩,⟨powerIntervalFromScaled (315458055408335161/500000000000000000:ℚ) (5066639525742,5071908806061), powerIntervalFromScaled (653414150147479567/1000000000000000000:ℚ) (5335597688899,5340724348526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5615514747170,5630893316771)⟩,⟨powerIntervalFromScaled (251621860263735161/500000000000000000:ℚ) (3628842020326,3634470067243), powerIntervalFromScaled (530097849227479567/1000000000000000000:ℚ) (3918293959132,3923910520496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (468287765457,475131362883), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (8045565353969,8053861671863), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8217055671186,8224706667035)⟩,⟨powerIntervalFromScaled (251639244635546973/1000000000000000000:ℚ) (1304471937884,1308540233518), powerIntervalFromScaled (277479327423389007/1000000000000000000:ℚ) (1506962215371,1511328580523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4336964070763,4354169413879), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4461094441081,4478193264507)⟩,⟨powerIntervalFromScaled (626290584888346973/1000000000000000000:ℚ) (5011901116236,5017196787516), powerIntervalFromScaled (648339455743989007/1000000000000000000:ℚ) (5274539780815,5279700673798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5615514747170,5630893316771), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5785867475236,5800890901417)⟩,⟨powerIntervalFromScaled (494020821197346973/1000000000000000000:ℚ) (3531097094956,3536721182276), powerIntervalFromScaled (520484388103289007/1000000000000000000:ℚ) (3813851321239,3819475928066)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8217055671186,8224706667035), powerIntervalFromScaled (397992053/428291200:ℚ) (8565749620630,8572036728696)⟩,⟨powerIntervalFromScaled (224133027044863607/1000000000000000000:ℚ) (1099570123584,1103287574248), powerIntervalFromScaled (273006577183869033/1000000000000000000:ℚ) (1471242001635,1475558983491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4461094441081,4478193264507), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123)⟩,⟨powerIntervalFromScaled (608164629402163607/1000000000000000000:ℚ) (4799257923951,4804647355666), powerIntervalFromScaled (648602700194369033/1000000000000000000:ℚ) (5277701517682,5282860664380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5785867475236,5800890901417), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6134617745205,6148840858144)⟩,⟨powerIntervalFromScaled (466452614100063607/1000000000000000000:ℚ) (3244119413811,3249707524485), powerIntervalFromScaled (516125396778869033/1000000000000000000:ℚ) (3766795178283,3772421988227)⟩⟩])

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8565749620630,8572036728696), powerIntervalFromScaled (12172632653/12848736000:ℚ) (8922075057678,8926899209964)⟩,⟨powerIntervalFromScaled (201465535360033071/1000000000000000000:ℚ) (939437283054,942840197774), powerIntervalFromScaled (248668468086046797/1000000000000000000:ℚ) (1281802343442,1285834401122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4976083347824,4992570399171)⟩,⟨powerIntervalFromScaled (594898416439333071/1000000000000000000:ℚ) (4645523148922,4650971433503), powerIntervalFromScaled (633754420402446797/1000000000000000000:ℚ) (5100322863585,5105575454444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6134617745205,6148840858144), powerIntervalFromScaled (492774913/604646400:ℚ) (6494121653699,6507421663642)⟩,⟨powerIntervalFromScaled (443413289992233071/1000000000000000000:ℚ) (3010387312967,3015917564833), powerIntervalFromScaled (491781655628546797/1000000000000000000:ℚ) (3507496458867,3513118974422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (12172632653/12848736000:ℚ) (8922075057678,8926899209964), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9286048215604,9289308675389)⟩,⟨powerIntervalFromScaled (17589199597632523/100000000000000000:ℚ) (768846155857,771867573203), powerIntervalFromScaled (44293003417211027/200000000000000000:ℚ) (1080303229383,1083984837208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4976083347824,4992570399171), powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203)⟩,⟨powerIntervalFromScaled (57874675519492523/100000000000000000:ℚ) (4460544616423,4466053383139), powerIntervalFromScaled (123212837614291027/200000000000000000:ℚ) (4891565254515,4896915717205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (492774913/604646400:ℚ) (6494121653699,6507421663642), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846)⟩,⟨powerIntervalFromScaled (41715665823062523/100000000000000000:ℚ) (2750991606563,2756425026469), powerIntervalFromScaled (92852071496791027/200000000000000000:ℚ) (3221637336520,3227221031837)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9286048215604,9289308675389), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (7876163295028823/250000000000000000:ℚ) (60717661661,61193310139), powerIntervalFromScaled (99542589219912769/500000000000000000:ℚ) (923098281399,926466862402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (301610249146912769/500000000000000000:ℚ) (4741774494716,4747186826353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (220624441074462769/500000000000000000:ℚ) (2988720765872,2994244280602)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2978909721893/10000000000000:ℚ) (1673433492965,1678013376233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380)⟩,⟨powerIntervalFromScaled (110947766281/500000000000:ℚ) (1083404735220,1087092148179), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15163088075986,15193175385060)⟩,⟨powerIntervalFromScaled (197463775961267579/1000000000000000000:ℚ) (912021895475,915366949755), powerIntervalFromScaled (82778827485662333/250000000000000000:ℚ) (1956131100841,1961016653197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9794869319061,9795831509523)⟩,⟨powerIntervalFromScaled (52154769402762667/250000000000000000:ℚ) (989092452671,992597068247), powerIntervalFromScaled (320355763145032421/1000000000000000000:ℚ) (1863028358688,1867820628384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826), powerIntervalFromScaled (1172335571/1027898880:ℚ) (13179934572810,13197275103201)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32881320439187333/250000000000000000:ℚ) (500598831677,502895877322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15163088075986,15193175385060), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16125261886176,16161992620617)⟩,⟨powerIntervalFromScaled (244853071777432831/1000000000000000000:ℚ) (1252876325598,1256861251279), powerIntervalFromScaled (195804687038830749/500000000000000000:ℚ) (2505956875037,2511264475186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9794869319061,9795831509523), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069)⟩,⟨powerIntervalFromScaled (83954918438569251/500000000000000000:ℚ) (717901362654,720798122408), powerIntervalFromScaled (291968803915067169/1000000000000000000:ℚ) (1624556277214,1629076217922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/1027898880:ℚ) (13179934572810,13197275103201), powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900)⟩,⟨powerIntervalFromScaled (46537721459832831/1000000000000000000:ℚ) (108000707294,108750968404), powerIntervalFromScaled (101677007002980749/500000000000000000:ℚ) (952465594242,955895573456)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16125261886176,16161992620617), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16617986933670,16658227409529)⟩,⟨powerIntervalFromScaled (157377591568748771/500000000000000000:ℚ) (1815149340066,1819890887375), powerIntervalFromScaled (197885104379799861/500000000000000000:ℚ) (2545360721597,2550690938496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069), powerIntervalFromScaled (13421754811/12848736000:ℚ) (10959548918121,10964331770816)⟩,⟨powerIntervalFromScaled (86809677555850139/500000000000000000:ℚ) (754226894102,757213084227), powerIntervalFromScaled (120683508556801229/500000000000000000:ℚ) (1226634088462,1230575370897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900), powerIntervalFromScaled (61962960739/51394944000:ℚ) (14809646917370,14837366421651)⟩,⟨powerIntervalFromScaled (63882051920898771/500000000000000000:ℚ) (479611137084,481843427972), powerIntervalFromScaled (106842054985899861/500000000000000000:ℚ) (1024745798749,1028321070179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16617986933670,16658227409529), powerIntervalFromScaled (331943657/256974720:ℚ) (17118485636724,17162362961970)⟩,⟨powerIntervalFromScaled (6707754912742403/20000000000000000:ℚ) (1993504778400,1998425850541), powerIntervalFromScaled (52498809734670701/125000000000000000:ℚ) (2778623187425,2784068643190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13421754811/12848736000:ℚ) (10959548918121,10964331770816), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499)⟩,⟨powerIntervalFromScaled (19910810071216799/125000000000000000:ℚ) (664146846775,666906052905), powerIntervalFromScaled (4609121118355597/20000000000000000:ℚ) (1145667677757,1149468803290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (14809646917370,14837366421651), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15375028054603,15406554213665)⟩,⟨powerIntervalFromScaled (3091074880142403/20000000000000000:ℚ) (635224039839,637906507549), powerIntervalFromScaled (30551200380858201/125000000000000000:ℚ) (1249528054086,1253507458504)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17118485636724,17162362961970), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17626768987700,17674411568114)⟩,⟨powerIntervalFromScaled (177227847542168441/500000000000000000:ℚ) (2163055452230,2168124484232), powerIntervalFromScaled (442666220980269547/1000000000000000000:ℚ) (3002903162865,3008431114610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11773443327620,11782599972677)⟩,⟨powerIntervalFromScaled (146514938563430453/1000000000000000000:ℚ) (587060439760,589610590581), powerIntervalFromScaled (110562483009231559/500000000000000000:ℚ) (1077855472738,1081532489435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15375028054603,15406554213665), powerIntervalFromScaled (12838749773/10278988800:ℚ) (15951514300693,15987024517169)⟩,⟨powerIntervalFromScaled (90054968436118441/500000000000000000:ℚ) (796217657318,799303890956), powerIntervalFromScaled (273927515885769547/1000000000000000000:ℚ) (1478574172824,1482901398680)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (31/64:ℚ) (2166373970497,2182134982580)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17626768987700,17674411568114), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17883833303453,17933407065185)⟩,⟨powerIntervalFromScaled (19445485945971799/50000000000000000:ℚ) (2480496961672,2485789445395), powerIntervalFromScaled (437681686864869039/1000000000000000000:ℚ) (2953122153495,2958634076586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11773443327620,11782599972677), powerIntervalFromScaled (9335954979/8565824000:ℚ) (11981692347016,11992012155929)⟩,⟨powerIntervalFromScaled (156457804060730961/1000000000000000000:ℚ) (646810206047,649523651677), powerIntervalFromScaled (9821142354428201/50000000000000000:ℚ) (904933705560,908263596230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (15951514300693,15987024517169), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16243927939980,16281497428837)⟩,⟨powerIntervalFromScaled (11069212510936799/50000000000000000:ℚ) (1079721690895,1083402208729), powerIntervalFromScaled (272490723230069039/1000000000000000000:ℚ) (1467140105351,1471451331938)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2166373970497,2182134982580), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17883833303453,17933407065185), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (99412584197135241/250000000000000000:ℚ) (2563230805887,2568570971314), powerIntervalFromScaled (447448710280923807/1000000000000000000:ℚ) (3050917946450,3056460162188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9335954979/8565824000:ℚ) (11981692347016,11992012155929), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (151653228547176193/1000000000000000000:ℚ) (617704866048,620339875533), powerIntervalFromScaled (48140939713789759/250000000000000000:ℚ) (878811580887,882084849444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16243927939980,16281497428837), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919)⟩,⟨powerIntervalFromScaled (58414950110310241/250000000000000000:ℚ) (1169256294174,1173099130879), powerIntervalFromScaled (285890084512923807/1000000000000000000:ℚ) (1574875693576,1579332398939)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (33/64:ℚ) (2471864543558,2488291914613)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18403813936216,18457347963377)⟩,⟨powerIntervalFromScaled (405992593182206603/1000000000000000000:ℚ) (2643006085659,2648388357219), powerIntervalFromScaled (114204693364907311/250000000000000000:ℚ) (3145699619315,3151266617237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (28473607063/25697472000:ℚ) (12403932107251,12416663206134)⟩,⟨powerIntervalFromScaled (36812425566167689/250000000000000000:ℚ) (591411637304,593973983685), powerIntervalFromScaled (189106716395393397/1000000000000000000:ℚ) (855621509081,858843515132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919), powerIntervalFromScaled (131733679919/102789888000:ℚ) (16837108285439,16878932224254)⟩,⟨powerIntervalFromScaled (245620322962706603/1000000000000000000:ℚ) (1258676036314,1262670493251), powerIntervalFromScaled (74744299886832311/250000000000000000:ℚ) (1682449015381,1687039714572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2471864543558,2488291914613), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18403813936216,18457347963377), powerIntervalFromScaled (1017399767/755808000:ℚ) (18666732916724,18722296343496)⟩,⟨powerIntervalFromScaled (103483698167907519/250000000000000000:ℚ) (2719684750534,2725104020513), powerIntervalFromScaled (232894970818553949/500000000000000000:ℚ) (3237318243334,3242905043506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28473607063/25697472000:ℚ) (12403932107251,12416663206134), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12617926006314,12631905598734)⟩,⟨powerIntervalFromScaled (71624566419546051/500000000000000000:ℚ) (567846626492,570342328437), powerIntervalFromScaled (46513347556217481/250000000000000000:ℚ) (835306696948,838483005822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (16837108285439,16878932224254), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17137879749794,17181899427464)⟩,⟨powerIntervalFromScaled (64316056898482519/250000000000000000:ℚ) (1347744874190,1351880676584), powerIntervalFromScaled (155875125016953949/500000000000000000:ℚ) (1789626634025,1794340356307)⟩⟩])

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (69/128:ℚ) (2714929431110,2731757564087)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18666732916724,18722296343496), powerIntervalFromScaled (23138685073/17131648000:ℚ) (18798925151650,18855515663543)⟩,⟨powerIntervalFromScaled (430925722927873097/1000000000000000000:ℚ) (2886079783257,2891568087719), powerIntervalFromScaled (460988704483688703/1000000000000000000:ℚ) (3188179759716,3193756439465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12617926006314,12631905598734), powerIntervalFromScaled (11529165463/10278988800:ℚ) (12725642145720,12740256776824)⟩,⟨powerIntervalFromScaled (150537184188211297/1000000000000000000:ℚ) (611006164899,613622827919), powerIntervalFromScaled (173954968113126903/1000000000000000000:ℚ) (756380096333,759371501979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17137879749794,17181899427464), powerIntervalFromScaled (266813542027/205579776000:ℚ) (17289311836802,17334446634206)⟩,⟨powerIntervalFromScaled (278040406234873097/1000000000000000000:ℚ) (1511462572315,1515835066639), powerIntervalFromScaled (308881801549988703/1000000000000000000:ℚ) (1765372204170,1770058967961)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2714929431110,2731757564087), powerIntervalFromScaled (35/64:ℚ) (2798619323582,2815561044515)⟩ ![
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (18798925151650,18855515663543), powerIntervalFromScaled (34824463141/25697472000:ℚ) (18931606102121,18989231982000)⟩,⟨powerIntervalFromScaled (86938902347217593/200000000000000000:ℚ) (2923417877379,2928919626197), powerIntervalFromScaled (46507332118315641/100000000000000000:ℚ) (3229968575213,3235553934629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11529165463/10278988800:ℚ) (12725642145720,12740256776824), powerIntervalFromScaled (28939349189/25697472000:ℚ) (12833838004139,12849094898732)⟩,⟨powerIntervalFromScaled (14894038714364359/100000000000000000:ℚ) (601462973002,604053304284), powerIntervalFromScaled (34526757771382407/200000000000000000:ℚ) (747915226201,750886073720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (266813542027/205579776000:ℚ) (17289311836802,17334446634206), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17441441883839,17487703347278)⟩,⟨powerIntervalFromScaled (56746636050257593/200000000000000000:ℚ) (1557367610804,1561801463327), powerIntervalFromScaled (31492045771095641/100000000000000000:ℚ) (1816556495926,1821299561279)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2798619323582,2815561044515), powerIntervalFromScaled (71/128:ℚ) (2883646896749,2900691858833)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (18931606102121,18989231982000), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19064775931841,19123445481997)⟩,⟨powerIntervalFromScaled (438362489983361423/1000000000000000000:ℚ) (2959905558377,2965419740655), powerIntervalFromScaled (234528522849340721/500000000000000000:ℚ) (3270893894919,3276486953277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28939349189/25697472000:ℚ) (12833838004139,12849094898732), powerIntervalFromScaled (19370523147/17131648000:ℚ) (12942513775012,12958420180450)⟩,⟨powerIntervalFromScaled (73722742228009279/500000000000000000:ℚ) (592572787649,595138380198), powerIntervalFromScaled (171414319814838577/1000000000000000000:ℚ) (740129344529,743081153347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17441441883839,17487703347278), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17594270182132,17641669892341)⟩,⟨powerIntervalFromScaled (289346068155161423/1000000000000000000:ℚ) (1603059966998,1607552836063), powerIntervalFromScaled (160439743366540721/500000000000000000:ℚ) (1867526161617,1872323098702)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2883646896749,2900691858833), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19064775931841,19123445481997), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19198434804021,19258156346117)⟩,⟨powerIntervalFromScaled (55241182695558131/125000000000000000:ℚ) (2995528182767,3001053840036), powerIntervalFromScaled (472939657712212019/1000000000000000000:ℚ) (3310940069165,3316539903059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19370523147/17131648000:ℚ) (12942513775012,12958420180450), powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200)⟩,⟨powerIntervalFromScaled (146052693179487981/1000000000000000000:ℚ) (584328385274,586870853433), powerIntervalFromScaled (21287094264804369/125000000000000000:ℚ) (733017200644,735951508571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17594270182132,17641669892341), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850)⟩,⟨powerIntervalFromScaled (36859860824195631/125000000000000000:ℚ) (1648515551864,1653065153132), powerIntervalFromScaled (326758682485512019/1000000000000000000:ℚ) (1918256705440,1923105147192)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (73/128:ℚ) (3057723414695,3074943002071)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19198434804021,19258156346117), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19332582881384,19393364756405)⟩,⟨powerIntervalFromScaled (445395233001555401/1000000000000000000:ℚ) (3030271544522,3035807769419), powerIntervalFromScaled (238360469933275019/500000000000000000:ℚ) (3350091881986,3355697624020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200), powerIntervalFromScaled (58577311567/51394944000:ℚ) (13161305824389,13178533083438)⟩,⟨powerIntervalFromScaled (72381113715074981/500000000000000000:ℚ) (576723016407,579243994490), powerIntervalFromScaled (169281282292544599/1000000000000000000:ℚ) (726574018623,729492380498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850), powerIntervalFromScaled (271275118279/205579776000:ℚ) (17902022691976,17951733775065)⟩,⟨powerIntervalFromScaled (300331454781855401/1000000000000000000:ℚ) (1693710989422,1698315095771), powerIntervalFromScaled (166278920866275019/500000000000000000:ℚ) (1968724309479,1973621951403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (3057723414695,3074943002071), powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19332582881384,19393364756405), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19467220326166,19529070894367)⟩,⟨powerIntervalFromScaled (224379806687096701/500000000000000000:ℚ) (3064121868081,3069667803012), powerIntervalFromScaled (96080135536991909/200000000000000000:ℚ) (3388334544231,3393945381691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58577311567/51394944000:ℚ) (13161305824389,13178533083438), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13271422486300,13289321132859)⟩,⟨powerIntervalFromScaled (28714859693168091/200000000000000000:ℚ) (569750423500,572251564447), powerIntervalFromScaled (84184046162653299/500000000000000000:ℚ) (720795510108,723699496451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (17902022691976,17951733775065), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18056947480575,18107831758061)⟩,⟨powerIntervalFromScaled (152851797216696701/500000000000000000:ℚ) (1738623584885,1743280026234), powerIntervalFromScaled (67655352810871909/200000000000000000:ℚ) (2018905804995,2023850404910)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742), powerIntervalFromScaled (75/128:ℚ) (3237175387809,3254525786024)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19467220326166,19529070894367), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19602347300124,19665274940977)⟩,⟨powerIntervalFromScaled (56502801781557443/125000000000000000:ℚ) (3097065801769,3102620637563), powerIntervalFromScaled (30248666218512421/62500000000000000:ℚ) (3425653687098,3431268860614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13271422486300,13289321132859), powerIntervalFromScaled (59043053693/51394944000:ℚ) (13382019827488,13400597198401)⟩,⟨powerIntervalFromScaled (8905569672587579/62500000000000000:ℚ) (563404858203,565887832248), powerIntervalFromScaled (20944671216767557/125000000000000000:ℚ) (715677886467,718569082133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18056947480575,18107831758061), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18212571674547,18264640863736)⟩,⟨powerIntervalFromScaled (38874391211669943/125000000000000000:ℚ) (1783231295319,1787937958382), powerIntervalFromScaled (21494703235756171/62500000000000000:ℚ) (2068778645895,2073768023612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3237175387809,3254525786024), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19602347300124,19665274940977), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19737963964531,19801977076675)⟩,⟨powerIntervalFromScaled (22759172481634309/50000000000000000:ℚ) (3129090411626,3134653386179), powerIntervalFromScaled (487454676359666879/1000000000000000000:ℚ) (3462035356022,3467654158214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59043053693/51394944000:ℚ) (13382019827488,13400597198401), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257)⟩,⟨powerIntervalFromScaled (141506882082133121/1000000000000000000:ℚ) (557681098006,560147591368), powerIntervalFromScaled (8342464881545691/50000000000000000:ℚ) (711217870261,714097873108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18212571674547,18264640863736), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821)⟩,⟨powerIntervalFromScaled (15810294353749309/50000000000000000:ℚ) (1827512702545,1832267530524), powerIntervalFromScaled (349473109874266879/1000000000000000000:ℚ) (2118320884123,2123352921072)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (77/128:ℚ) (3422018823668,3439454642485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19737963964531,19801977076675), powerIntervalFromScaled (71279023723/51394944000:ℚ) (19874070480185,19939177481376)⟩,⟨powerIntervalFromScaled (91648507174941807/200000000000000000:ℚ) (3160183175604,3165753572500), powerIntervalFromScaled (245414260998193767/500000000000000000:ℚ) (3497466004948,3503087779062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257), powerIntervalFromScaled (19836265273/17131648000:ℚ) (13604657307007,13624614225874)⟩,⟨powerIntervalFromScaled (70313901776906233/500000000000000000:ℚ) (552574462159,555026175751), powerIntervalFromScaled (33248811356698193/200000000000000000:ℚ) (707412705955,710283125518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18525919421039,18580393720888)⟩,⟨powerIntervalFromScaled (64267139079541807/200000000000000000:ℚ) (1871446988079,1876247980296), powerIntervalFromScaled (177475072973793767/500000000000000000:ℚ) (2167511146846,2172583785658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3422018823668,3439454642485), powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (19874070480185,19939177481376), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20010667007412,20076876334472)⟩,⟨powerIntervalFromScaled (230599745821387049/500000000000000000:ℚ) (3190331978120,3195909125256), powerIntervalFromScaled (123524998180245827/250000000000000000:ℚ) (3531932490932,3537556629459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19836265273/17131648000:ℚ) (13604657307007,13624614225874), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13716697823319,13737355609960)⟩,⟨powerIntervalFromScaled (34963019932554173/250000000000000000:ℚ) (548080826784,550519474940), powerIntervalFromScaled (82870912837512951/500000000000000000:ℚ) (704260169827,707122625990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18525919421039,18580393720888), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18683643542163,18739338108360)⟩,⟨powerIntervalFromScaled (163192192864087049/500000000000000000:ℚ) (1915013909910,1919859121394), powerIntervalFromScaled (90086542527445827/250000000000000000:ℚ) (2216328615247,2221439859281)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758), powerIntervalFromScaled (79/128:ℚ) (3612269354260,3629743660873)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20010667007412,20076876334472), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20147753706065,20215073814832)⟩,⟨powerIntervalFromScaled (464054137848212663/1000000000000000000:ℚ) (3219525104966,3225108373150), powerIntervalFromScaled (248634443688078533/500000000000000000:ℚ) (3565422069063,3571048012353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13716697823319,13737355609960), powerIntervalFromScaled (11994907589/10278988800:ℚ) (13829219774875,13850585854494)⟩,⟨powerIntervalFromScaled (69589954328821467/500000000000000000:ℚ) (544196639099,546623948313), powerIntervalFromScaled (165342780561087337/1000000000000000000:ℚ) (701758579023,704614700708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18683643542163,18739338108360), powerIntervalFromScaled (277967482657/205579776000:ℚ) (18842068205885,18898994890521)⟩,⟨powerIntervalFromScaled (331351791323312663/1000000000000000000:ℚ) (1958193780958,1963081321977), powerIntervalFromScaled (182830497472528533/500000000000000000:ℚ) (2264753004782,2269900917617)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3612269354260,3629743660873), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20147753706065,20215073814832), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20285330735530,20353770100808)⟩,⟨powerIntervalFromScaled (233403148796760337/500000000000000000:ℚ) (3247751238516,3253340040066), powerIntervalFromScaled (25016750363512703/50000000000000000:ℚ) (3597922387698,3603549622557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11994907589/10278988800:ℚ) (13829219774875,13850585854494), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724)⟩,⟨powerIntervalFromScaled (6930574296907297/50000000000000000:ℚ) (540918930659,543336638341), powerIntervalFromScaled (82523547762739663/500000000000000000:ℚ) (699906799729,702758223575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (18842068205885,18898994890521), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519)⟩,⟨powerIntervalFromScaled (168118873787760337/500000000000000000:ℚ) (2000967449049,2005895484609), powerIntervalFromScaled (18544721772067703/50000000000000000:ℚ) (2312764546775,2317947251668)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (81/128:ℚ) (3807942254224,3825406604945)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20285330735530,20353770100808), powerIntervalFromScaled (962806773/685265920:ℚ) (20423398254728,20492965370237)⟩,⟨powerIntervalFromScaled (93891159223991459/200000000000000000:ℚ) (3274999453267,3280593240593), powerIntervalFromScaled (251649078058565257/500000000000000000:ℚ) (3629421483996,3635049542276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724), powerIntervalFromScaled (60440280071/51394944000:ℚ) (14055708732405,14078513761178)⟩,⟨powerIntervalFromScaled (69073502394384743/500000000000000000:ℚ) (538245329555,540655182801), powerIntervalFromScaled (32970988506408541/200000000000000000:ℚ) (698704254406,701552623455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19161020287019,19220446898382)⟩,⟨powerIntervalFromScaled (68208418392031459/200000000000000000:ℚ) (2043316278286,2048283027582), powerIntervalFromScaled (188023154465815257/500000000000000000:ℚ) (2360343971266,2365559650563)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3807942254224,3825406604945), powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20423398254728,20492965370237), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20561956422119,20632659800445)⟩,⟨powerIntervalFromScaled (236001230377710047/500000000000000000:ℚ) (3301259211655,3306857475837), powerIntervalFromScaled (31634883748619609/62500000000000000:ℚ) (3659907779729,3665536236904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60440280071/51394944000:ℚ) (14055708732405,14078513761178), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14169676111092,14193211839667)⟩,⟨powerIntervalFromScaled (8611666006242891/62500000000000000:ℚ) (536174071487,538577825850), powerIntervalFromScaled (82383245738439953/500000000000000000:ℚ) (698150928067,700997890449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19161020287019,19220446898382), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19321548264848,19382242751021)⟩,⟨powerIntervalFromScaled (172882331992260047/500000000000000000:ℚ) (2085222131682,2090225867520), powerIntervalFromScaled (23819777189719609/62500000000000000:ℚ) (2407472490955,2412719385484)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074), powerIntervalFromScaled (83/128:ℚ) (4009052457762,4026456928287)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20561956422119,20632659800445), powerIntervalFromScaled (72676250101/51394944000:ℚ) (20701005395702,20772853568252)⟩,⟨powerIntervalFromScaled (474446120865903297/1000000000000000000:ℚ) (3326520360172,3332122629521), powerIntervalFromScaled (508914767205004889/1000000000000000000:ℚ) (3689370077354,3694998551092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14169676111092,14193211839667), powerIntervalFromScaled (20302007399/17131648000:ℚ) (14284125670457,14308399611292)⟩,⟨powerIntervalFromScaled (137530628490995111/1000000000000000000:ℚ) (534704009649,537103427929), powerIntervalFromScaled (164781910236796703/1000000000000000000:ℚ) (698247373562,701094581176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19321548264848,19382242751021), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19482777906124,19544752252241)⟩,⟨powerIntervalFromScaled (350405305138803297/1000000000000000000:ℚ) (2126667354963,2131706403144), powerIntervalFromScaled (386104635603904889/1000000000000000000:ℚ) (2454131786202,2459408194627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (4009052457762,4026456928287), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (20701005395702,20772853568252), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20840545333020,20913546849969)⟩,⟨powerIntervalFromScaled (238393303903278021/500000000000000000:ℚ) (3350773125727,3356378964346), powerIntervalFromScaled (255783924193768511/500000000000000000:ℚ) (3717797556352,3723425705069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20302007399/17131648000:ℚ) (14284125670457,14308399611292), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444)⟩,⟨powerIntervalFromScaled (68689554182481489/500000000000000000:ℚ) (533834623380,536231474410), powerIntervalFromScaled (82450682358971979/500000000000000000:ℚ) (698994715867,701843823058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19482777906124,19544752252241), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750)⟩,⟨powerIntervalFromScaled (177481929424378021/500000000000000000:ℚ) (2167634761433,2172707500109), powerIntervalFromScaled (195505367332818511/500000000000000000:ℚ) (2500303990974,2505608269128)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (85/128:ℚ) (4215614574367,4232907788715)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20840545333020,20913546849969), powerIntervalFromScaled (4302470131/3023232000:ℚ) (20980576391164,21054739821408)⟩,⟨powerIntervalFromScaled (95804750975279633/200000000000000000:ℚ) (3374008112294,3379617118621), powerIntervalFromScaled (102823439259987513/200000000000000000:ℚ) (3745179769811,3750807291223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14514472069584,14540245058818)⟩,⟨powerIntervalFromScaled (27466455991812487/200000000000000000:ℚ) (533566025508,535962082944), powerIntervalFromScaled (33025003780120367/200000000000000000:ℚ) (700394655328,703247317559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19807343288877,19871913442163)⟩,⟨powerIntervalFromScaled (71888034086039633/200000000000000000:ℚ) (2208107617821,2213212476826), powerIntervalFromScaled (79166911675087513/200000000000000000:ℚ) (2545971679669,2551302239858)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4215614574367,4232907788715), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (20980576391164,21054739821408), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21121098726772,21196432657879)⟩,⟨powerIntervalFromScaled (96231479454835289/200000000000000000:ℚ) (3396216297800,3401828103147), powerIntervalFromScaled (516562625851107777/1000000000000000000:ℚ) (3771506641248,3777133270907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14514472069584,14540245058818), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14630369276942,14656903145409)⟩,⟨powerIntervalFromScaled (137390325395892223/1000000000000000000:ℚ) (533898968379,536296009491), powerIntervalFromScaled (33090606976764711/200000000000000000:ℚ) (702449469898,705307342407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19807343288877,19871913442163), powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014)⟩,⟨powerIntervalFromScaled (72766817409095289/200000000000000000:ℚ) (2248069631042,2253205091192), powerIntervalFromScaled (400575934964607777/1000000000000000000:ℚ) (2591117854761,2596473165045)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21121098726772,21196432657879), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21403617854697,21481318624692)⟩,⟨powerIntervalFromScaled (235506070579838767/500000000000000000:ℚ) (3291039561055,3296636121058), powerIntervalFromScaled (533173263085568239/1000000000000000000:ℚ) (3951897560504,3957510622864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14630369276942,14656903145409), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777)⟩,⟨powerIntervalFromScaled (125789492805931761/1000000000000000000:ℚ) (468709318528,470907421246), powerIntervalFromScaled (89030401911661233/500000000000000000:ℚ) (782881635303,785936472218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809)⟩,⟨powerIntervalFromScaled (177985113382688767/500000000000000000:ℚ) (2176712842782,2181792885891), powerIntervalFromScaled (421842932997268239/1000000000000000000:ℚ) (2796733910847,2802187027079)⟩⟩])

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21403617854697,21481318624692), powerIntervalFromScaled (12384391257/8565824000:ℚ) (21688103960989,21768206143032)⟩,⟨powerIntervalFromScaled (474453977879667093/1000000000000000000:ℚ) (3326601681584,3332203963352), powerIntervalFromScaled (537642988423416347/1000000000000000000:ℚ) (4000900855412,4006508033351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15098789084503,15128442669783)⟩,⟨powerIntervalFromScaled (126333358901483653/1000000000000000000:ℚ) (471703927474,473911459664), powerIntervalFromScaled (179546545435332907/1000000000000000000:ℚ) (792543793757,795621412499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069)⟩,⟨powerIntervalFromScaled (364038267387667093/1000000000000000000:ℚ) (2249932235850,2255069095641), powerIntervalFromScaled (431055062527116347/1000000000000000000:ℚ) (2887358607489,2892847384582)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (21688103960989,21768206143032), powerIntervalFromScaled (18693022417/12848736000:ℚ) (21974558282801,22057096597729)⟩,⟨powerIntervalFromScaled (477478547730079063/1000000000000000000:ℚ) (3357954073444,3363560917291), powerIntervalFromScaled (270847115754328977/500000000000000000:ℚ) (4045484128722,4051085155622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15098789084503,15128442669783), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840)⟩,⟨powerIntervalFromScaled (63649735490121023/500000000000000000:ℚ) (477038631751,479262889829), powerIntervalFromScaled (181452939918520937/1000000000000000000:ℚ) (804997422080,808104138524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069), powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918)⟩,⟨powerIntervalFromScaled (371773669241079063/1000000000000000000:ℚ) (2320862454675,2326050876641), powerIntervalFromScaled (219967428863778977/500000000000000000:ℚ) (2975591532828,2981110848299)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (21974558282801,22057096597729), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22262982050324,22347991365910)⟩,⟨powerIntervalFromScaled (480084623416717981/1000000000000000000:ℚ) (3385044371573,3390654796707), powerIntervalFromScaled (68165699803010229/125000000000000000:ℚ) (4085581938355,4091176791312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15574947138387,15607843379687)⟩,⟨powerIntervalFromScaled (16086150024777271/125000000000000000:ℚ) (484746331589,486994594277), powerIntervalFromScaled (183781193717982019/1000000000000000000:ℚ) (820291560473,823433607965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914)⟩,⟨powerIntervalFromScaled (379175298467217981/1000000000000000000:ℚ) (2389393478957,2394628567372), powerIntervalFromScaled (56060128540560229/125000000000000000:ℚ) (3061314313092,3066859464506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22262982050324,22347991365910), powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088)⟩,⟨powerIntervalFromScaled (482271003132233111/1000000000000000000:ℚ) (3407826004240,3413439184351), powerIntervalFromScaled (548535724493945817/1000000000000000000:ℚ) (4121134440848,4126723316385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15574947138387,15607843379687), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540)⟩,⟨powerIntervalFromScaled (130503888760854183/1000000000000000000:ℚ) (494870725992,497150234643), powerIntervalFromScaled (186532488061466889/1000000000000000000:ℚ) (838483871334,841667376584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283)⟩,⟨powerIntervalFromScaled (386242045893233111/1000000000000000000:ℚ) (2455421197033,2460698401674), powerIntervalFromScaled (456692312413445817/1000000000000000000:ℚ) (3144414202880,3149980894223)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23140082226409,23232715208949)⟩,⟨powerIntervalFromScaled (456143356463782837/1000000000000000000:ℚ) (3138836291551,3144401643217), powerIntervalFromScaled (58101486264127577/100000000000000000:ℚ) (4486373766428,4491874781192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375)⟩,⟨powerIntervalFromScaled (10808544691612423/100000000000000000:ℚ) (374676432368,376562437403), powerIntervalFromScaled (217601133047317163/1000000000000000000:ℚ) (1052595965708,1056225103641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797)⟩,⟨powerIntervalFromScaled (365079672953082837/1000000000000000000:ℚ) (2259440040526,2264584008168), powerIntervalFromScaled (49943323642607577/100000000000000000:ℚ) (3588353906170,3593980807579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23140082226409,23232715208949), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23734685153412,23832577580482)⟩,⟨powerIntervalFromScaled (4571649900211721/10000000000000000:ℚ) (3149219613086,3154787446436), powerIntervalFromScaled (146429774364103119/250000000000000000:ℚ) (4540098569499,4545582733644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375), powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046)⟩,⟨powerIntervalFromScaled (28364129946796881/250000000000000000:ℚ) (402483653952,404465360497), powerIntervalFromScaled (2264713889315279/10000000000000000:ℚ) (1116546566876,1120295170532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416)⟩,⟨powerIntervalFromScaled (3762869355483721/10000000000000000:ℚ) (2362573875359,2367791063839), powerIntervalFromScaled (128686471637453119/250000000000000000:ℚ) (3751942406627,3757569725896)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23734685153412,23832577580482), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24337194814867,24440489622571)⟩,⟨powerIntervalFromScaled (114121184222221119/250000000000000000:ℚ) (3142304663747,3147870850212), powerIntervalFromScaled (294359084013013171/500000000000000000:ℚ) (4574457026045,4579929903644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876)⟩,⟨powerIntervalFromScaled (60273599221736829/500000000000000000:ℚ) (440162352219,442269065020), powerIntervalFromScaled (59264147787428881/250000000000000000:ℚ) (1194435019285,1198321575064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219)⟩,⟨powerIntervalFromScaled (96533254641096119/250000000000000000:ℚ) (2454398104224,2459674677187), powerIntervalFromScaled (264350397045413171/500000000000000000:ℚ) (3903059599958,3908677602705)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24337194814867,24440489622571), powerIntervalFromScaled (4964344433/3212184000:ℚ) (24947620655123,25056461912433)⟩,⟨powerIntervalFromScaled (454094128579508391/1000000000000000000:ℚ) (3118042446071,3123602669775), powerIntervalFromScaled (18437571149626369/31250000000000000:ℚ) (4589193776203,4594661691836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046)⟩,⟨powerIntervalFromScaled (2021361167979003/15625000000000000:ℚ) (488520607609,490780556041), powerIntervalFromScaled (249365054683591609/1000000000000000000:ℚ) (1287106389399,1291146980359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165)⟩,⟨powerIntervalFromScaled (394610161227908391/1000000000000000000:ℚ) (2534354935367,2539678929781), powerIntervalFromScaled (16915279408163869/31250000000000000:ℚ) (4041016802421,4046618479662)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (24947620655123,25056461912433), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26192258149992,26312628991172)⟩,⟨powerIntervalFromScaled (382314310228344583/1000000000000000000:ℚ) (2418650960056,2423905050434), powerIntervalFromScaled (652774388162016861/1000000000000000000:ℚ) (5327887693864,5333018735404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676)⟩,⟨powerIntervalFromScaled (86845238087583139/1000000000000000000:ℚ) (271260755712,272760849203), powerIntervalFromScaled (331075484660555417/1000000000000000000:ℚ) (1955783798653,1960669015843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165), powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405)⟩,⟨powerIntervalFromScaled (334040204967144583/1000000000000000000:ℚ) (1981692370927,1986602333458), powerIntervalFromScaled (627716789985316861/1000000000000000000:ℚ) (5028758350022,5034045990832)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26192258149992,26312628991172), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (181922907499487231/500000000000000000:ℚ) (2248176604082,2253312144681), powerIntervalFromScaled (64830371331045469/100000000000000000:ℚ) (5274110538097,5279271667935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (184721445704262769/500000000000000000:ℚ) (2299415551828,2304588737647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (169510248733937231/500000000000000000:ℚ) (2025461681701,2030412274369), powerIntervalFromScaled (64830371331045469/100000000000000000:ℚ) (5274110538097,5279271667935)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T12Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T12Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T12Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T12Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T12Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T12Pack4Fast.wy smallRowParametersB0T12Pack4Fast.wz smallRowParametersB0T12Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T13Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8579529273129/8000000000000:ℚ),(3232257273129/8000000000000:ℚ),(-1244/15625:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (3978399/1070728000:ℚ) (74603904,78897144)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265124555869257311/250000000000000000:ℚ) (10904354622282,10905800235865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1049220092207,1060491132061), powerIntervalFromScaled (379754819/3212184000:ℚ) (110510380685,112895347886)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (243128272582007311/250000000000000000:ℚ) (9596909228704,9597512909594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (12240313/200761500:ℚ) (27326657470,28101881119)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265124555869257311/250000000000000000:ℚ) (10904354622282,10905800235865)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB0T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (74603904,78897144), powerIntervalFromScaled (1530954473/12848736000:ℚ) (112350483558,114766180243)⟩,⟨powerIntervalFromScaled (213292597104735241/250000000000000000:ℚ) (7910349385473,7913184765632), powerIntervalFromScaled (492660003708149861/500000000000000000:ℚ) (9784054733919,9784381289870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (110510380685,112895347886), powerIntervalFromScaled (3002232961/12848736000:ℚ) (465277663322,472091698828)⟩,⟨powerIntervalFromScaled (204359459140110241/250000000000000000:ℚ) (7426197838988,7429577023470), powerIntervalFromScaled (487138214869099861/500000000000000000:ℚ) (9622607365317,9623173319986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (27326657470,28101881119), powerIntervalFromScaled (306312941/1606092000:ℚ) (303133053596,308197665759)⟩,⟨powerIntervalFromScaled (208456809966835241/250000000000000000:ℚ) (7647038190432,7650175121060), powerIntervalFromScaled (491297401029849861/500000000000000000:ℚ) (9744134141410,9744520273832)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (112350483558,114766180243), powerIntervalFromScaled (1515040877/8565824000:ℚ) (258554725745,263072788354)⟩,⟨powerIntervalFromScaled (957616985343432831/1000000000000000000:ℚ) (9380707063096,9381623952672), powerIntervalFromScaled (509777531830080749/500000000000000000:ℚ) (10289559740483,10290009470257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (465277663322,472091698828), powerIntervalFromScaled (7487679607/25697472000:ℚ) (741316994799,750515019686)⟩,⟨powerIntervalFromScaled (908872762210232831/1000000000000000000:ℚ) (8684456701630,8686329621496), powerIntervalFromScaled (492131172841880749/500000000000000000:ℚ) (9768555160977,9768904877678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (303133053596,308197665759), powerIntervalFromScaled (821016319/3212184000:ℚ) (562255097060,569977730061)⟩,⟨powerIntervalFromScaled (926926491172732831/1000000000000000000:ℚ) (8940309986083,8941841148080), powerIntervalFromScaled (500238403328180749/500000000000000000:ℚ) (10007028607736,10007039373443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (258554725745,263072788354), powerIntervalFromScaled (1507084079/6424368000:ℚ) (469189107709,476041539087)⟩,⟨powerIntervalFromScaled (982052285897767579/1000000000000000000:ℚ) (9736193295470,9736591248869), powerIntervalFromScaled (260330574715537333/250000000000000000:ℚ) (10614984675645,10615954738082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (741316994799,750515019686), powerIntervalFromScaled (747574441/2141456000:ℚ) (1085461840487,1096945643028)⟩,⟨powerIntervalFromScaled (919961875503667579/1000000000000000000:ℚ) (8841325261522,8842989986758), powerIntervalFromScaled (248261517989187333/250000000000000000:ℚ) (9897516946066,9897672819659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (562255097060,569977730061), powerIntervalFromScaled (257351689/803046000:ℚ) (906170094168,916540920014)⟩,⟨powerIntervalFromScaled (938002347805067579/1000000000000000000:ℚ) (9098456004973,9099770310921), powerIntervalFromScaled (252738065432662333/250000000000000000:ℚ) (10161847230248,10162097041846)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (469189107709,476041539087), powerIntervalFromScaled (7511550001/25697472000:ℚ) (746312352142,755548309211)⟩,⟨powerIntervalFromScaled (495389110641735161/500000000000000000:ℚ) (9864168361470,9864374608732), powerIntervalFromScaled (1047793233531569033/1000000000000000000:ℚ) (10712352957542,10713481700836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1085461840487,1096945643028), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1499086509935,1512630073603)⟩,⟨powerIntervalFromScaled (457535022422135161/500000000000000000:ℚ) (8772012907165,8773770151685), powerIntervalFromScaled (986165960253769033/1000000000000000000:ℚ) (9796457509285,9796765504978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (906170094168,916540920014), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1337031245688,1349842400436)⟩,⟨powerIntervalFromScaled (465674406080485161/500000000000000000:ℚ) (9003346558015,9004791789512), powerIntervalFromScaled (1004095134885669033/1000000000000000000:ℚ) (10060418102664,10060510891724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (746312352142,755548309211), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1091565100337,1103084160150)⟩,⟨powerIntervalFromScaled (983847040341433071/1000000000000000000:ℚ) (9762471209479,9762830007070), powerIntervalFromScaled (207808257527931027/200000000000000000:ℚ) (10580730463562,10581645027052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1499086509935,1512630073603), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1983374510678,1998639945024)⟩,⟨powerIntervalFromScaled (894291461854033071/1000000000000000000:ℚ) (8479571108963,8481709423390), powerIntervalFromScaled (192752774372071027/200000000000000000:ℚ) (9469730390130,9470519224398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1337031245688,1349842400436), powerIntervalFromScaled (144618763/321218400:ℚ) (1856628962453,1871504512738)⟩,⟨powerIntervalFromScaled (907005005082633071/1000000000000000000:ℚ) (8658124344153,8660031790147), powerIntervalFromScaled (195993879657011027/200000000000000000:ℚ) (9705725336491,9706168553579)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1091565100337,1103084160150), powerIntervalFromScaled (747574441/1606092000:ℚ) (1991752150007,2007041970487)⟩,⟨powerIntervalFromScaled (228168447203228823/250000000000000000:ℚ) (8738124624998,8739926800212), powerIntervalFromScaled (509266744983262769/500000000000000000:ℚ) (10274367193284,10274793013017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1983374510678,1998639945024), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (464676274466212769/500000000000000000:ℚ) (8974873767501,8976357896400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1856628962453,1871504512738), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (471013551877462769/500000000000000000:ℚ) (9156144451879,9157378604627)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T13Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1991752150007,2007041970487), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4659574733740,4676469435600)⟩,⟨powerIntervalFromScaled (16501076411/25000000000:ℚ) (5415696254537,5420776388251), powerIntervalFromScaled (494935866397364839/500000000000000000:ℚ) (9850848672452,9851074991291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (306420629/377904000:ℚ) (6424747114829,6438232750112)⟩,⟨powerIntervalFromScaled (151208351559/312500000000:ℚ) (3424484188464,3430099235568), powerIntervalFromScaled (436123625605014839/500000000000000000:ℚ) (8172835484768,8175356935172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (674132563/803046000:ℚ) (6912741261498,6924848126868)⟩,⟨powerIntervalFromScaled (1088012968283/2500000000000:ℚ) (2928489134897,2933992653262), powerIntervalFromScaled (436123625605014839/500000000000000000:ℚ) (8172835484768,8175356935172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4659574733740,4676469435600), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8525969746488,8532415888722)⟩,⟨powerIntervalFromScaled (83740159922787667/250000000000000000:ℚ) (1989758359145,1994675919394), powerIntervalFromScaled (231193880045689759/250000000000000000:ℚ) (8909701340015,8911273982805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6424747114829,6438232750112), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714)⟩,⟨powerIntervalFromScaled (24535342197987667/250000000000000000:ℚ) (324923922522,326630625618), powerIntervalFromScaled (187064570518464759/250000000000000000:ℚ) (6517425444650,6521692468084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6912741261498,6924848126868), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (174864716851739759/250000000000000000:ℚ) (5899828793089,5904590098792)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB0T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8525969746488,8532415888722), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13609801889061,13629790893215)⟩,⟨powerIntervalFromScaled (6484233389142689/250000000000000000:ℚ) (45566092387,45943205972), powerIntervalFromScaled (891430227251366889/1000000000000000000:ℚ) (8439552727002,8441742001743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (654411747765966889/1000000000000000000:ℚ) (5347627260002,5352747048728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (524841727376566889/1000000000000000000:ℚ) (3861077561146,3866699064498)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13609801889061,13629790893215), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16615384335493,16655606086801)⟩,⟨powerIntervalFromScaled (7669604957352423/100000000000000000:ℚ) (225794062002,227106409291), powerIntervalFromScaled (618645164001091609/1000000000000000000:ℚ) (4921847000600,4927184097026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085), powerIntervalFromScaled (5944789937/4282912000:ℚ) (19908313003789,19973695918046)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (320630934358691609/1000000000000000000:ℚ) (1865391126900,1870185850520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23046269383676,23138079218893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (57155126363567577/100000000000000000:ℚ) (4378921745975,4384453500772)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16615384335493,16655606086801), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296920783225462769/500000000000000000:ℚ) (4633345491082,4638798108512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (19908313003789,19973695918046), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23544746757850,23640951256282)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (385606614673016861/1000000000000000000:ℚ) (2449460360639,2454733875761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23046269383676,23138079218893), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (24623469183687231/500000000000000000:ℚ) (117409349464,118209874286), powerIntervalFromScaled (781627614589416861/1000000000000000000:ℚ) (6951002796093,6954868836193)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB0T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T13Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T13Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3104102846978,3121360914767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32059825274397577/100000000000000000:ℚ) (1865110454408,1869904886767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1049220092207,1060491132061), powerIntervalFromScaled (49037531/100380750:ℚ) (2205631301503,2221488835184)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40820133252567577/100000000000000000:ℚ) (2664259493326,2669652356635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (322836769/535364000:ℚ) (3439571780105,3457013208187)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (172850660409462769/500000000000000000:ℚ) (2084658240976,2089661487730)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3104102846978,3121360914767), powerIntervalFromScaled (19124323/30232320:ℚ) (3804974879920,3822439743789)⟩,⟨powerIntervalFromScaled (129108823720933111/1000000000000000000:ℚ) (487081463960,489336961874), powerIntervalFromScaled (199485667197815257/500000000000000000:ℚ) (2575810612412,2581157666819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2205631301503,2221488835184), powerIntervalFromScaled (120138137/214145600:ℚ) (2953455054404,2970575868868)⟩,⟨powerIntervalFromScaled (214295211213033111/1000000000000000000:ℚ) (1029074872174,1032658592015), powerIntervalFromScaled (244409244471565257/500000000000000000:ℚ) (3476343503809,3481963572587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3439571780105,3457013208187), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4370543219915,4387721387976)⟩,⟨powerIntervalFromScaled (72580659302233111/1000000000000000000:ℚ) (208139580552,209375376364), powerIntervalFromScaled (182712220541465257/500000000000000000:ℚ) (2262590546472,2267736855857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3804974879920,3822439743789), powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357)⟩,⟨powerIntervalFromScaled (123794850325660337/500000000000000000:ℚ) (1273602200663,1277620999556), powerIntervalFromScaled (121491622282482311/250000000000000000:ℚ) (3446444094414,3452061413486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2953455054404,2970575868868), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501)⟩,⟨powerIntervalFromScaled (161993635018460337/500000000000000000:ℚ) (1894288035238,1899112401813), powerIntervalFromScaled (142779617920382311/250000000000000000:ℚ) (4374027844121,4379560903761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4370543219915,4387721387976), powerIntervalFromScaled (120138137/160609200:ℚ) (5419398669894,5435155773879)⟩,⟨powerIntervalFromScaled (81947674799560337/500000000000000000:ℚ) (692708857633,695541949279), powerIntervalFromScaled (107352413782607311/250000000000000000:ℚ) (2871103544018,2876586248920)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4997861743911,5014317170382)⟩,⟨powerIntervalFromScaled (90803822351260241/250000000000000000:ℚ) (2242427781908,2247558988119), powerIntervalFromScaled (472481852803469547/1000000000000000000:ℚ) (3306209991101,3311809063447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4292236940953,4309476567163)⟩,⟨powerIntervalFromScaled (108424837431735241/250000000000000000:ℚ) (2913543583600,2919041848292), powerIntervalFromScaled (548927683087169547/1000000000000000000:ℚ) (4125482228518,4131070340810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5419398669894,5435155773879), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5988453520096,6003023779903)⟩,⟨powerIntervalFromScaled (66086157113235241/250000000000000000:ℚ) (1402857570854,1407076278506), powerIntervalFromScaled (388665197179469547/1000000000000000000:ℚ) (2478195070677,2483486168044)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4997861743911,5014317170382), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5433608585487,5449339375899)⟩,⟨powerIntervalFromScaled (7680702293604403/20000000000000000:ℚ) (2434738564222,2440002871949), powerIntervalFromScaled (242770646707799861/500000000000000000:ℚ) (3441993626266,3447610502223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4292236940953,4309476567163), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4797145378276,4813875006409)⟩,⟨powerIntervalFromScaled (8951631032584403/20000000000000000:ℚ) (3052255138042,3057797734402), powerIntervalFromScaled (278051886855699861/500000000000000000:ℚ) (4205343556270,4210916410760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5988453520096,6003023779903), powerIntervalFromScaled (878544601/1070728000:ℚ) (6587469549758,6600514267867)⟩,⟨powerIntervalFromScaled (5378352509668403/20000000000000000:ℚ) (1438829704992,1443100728530), powerIntervalFromScaled (193241057898549861/500000000000000000:ℚ) (2457674454550,2462953048098)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5433608585487,5449339375899), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5658677171711,5673968041295)⟩,⟨powerIntervalFromScaled (416527460049332831/1000000000000000000:ℚ) (2744868611481,2750299307007), powerIntervalFromScaled (465844559465181887/1000000000000000000:ℚ) (3237878625414,3243465534389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4797145378276,4813875006409), powerIntervalFromScaled (3101375929/4282912000:ℚ) (5060695421832,5077057095989)⟩,⟨powerIntervalFromScaled (476218554579932831/1000000000000000000:ℚ) (3344881581185,3350486577504), powerIntervalFromScaled (529490880186281887/1000000000000000000:ℚ) (3911672838910,3917290037869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6587469549758,6600514267867), powerIntervalFromScaled (431016251/513949440:ℚ) (6898259902272,6910410085732)⟩,⟨powerIntervalFromScaled (292883255605632831/1000000000000000000:ℚ) (1632072939530,1636602243399), powerIntervalFromScaled (350458463038081887/1000000000000000000:ℚ) (2127143626674,2132183073421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5658677171711,5673968041295), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5888556151433,5903353992245)⟩,⟨powerIntervalFromScaled (417598012871382227/1000000000000000000:ℚ) (2755289241779,2760724561433), powerIntervalFromScaled (232461197422430749/500000000000000000:ℚ) (3228421359936,3234006412796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (5060695421832,5077057095989), powerIntervalFromScaled (190739977/256974720:ℚ) (5331670408533,5347586044566)⟩,⟨powerIntervalFromScaled (473174807639282227/1000000000000000000:ℚ) (3313370505449,3318970726627), powerIntervalFromScaled (262360284916380749/500000000000000000:ℚ) (3859761884526,3865383486346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6898259902272,6910410085732), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7216596085815,7227761425026)⟩,⟨powerIntervalFromScaled (285157269593282227/1000000000000000000:ℚ) (1568920187970,1573369153374), powerIntervalFromScaled (170482060894380749/500000000000000000:ℚ) (2042626713846,2047592843601)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5888556151433,5903353992245), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6123255521737,6137506215830)⟩,⟨powerIntervalFromScaled (415905818223467579/1000000000000000000:ℚ) (2738823474332,2744251459626), powerIntervalFromScaled (46124988408919719/100000000000000000:ℚ) (3190846573872,3196423832432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5331670408533,5347586044566), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5610090558170,5625480038226)⟩,⟨powerIntervalFromScaled (467108435983867579/1000000000000000000:ℚ) (3250854806590,3256444193604), powerIntervalFromScaled (51693845837919719/100000000000000000:ℚ) (3775558029615,3781184497051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7216596085815,7227761425026), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7542495869707,7552584244649)⟩,⟨powerIntervalFromScaled (274398015341567579/1000000000000000000:ℚ) (1482324649752,1486657093977), powerIntervalFromScaled (32844589065099719/100000000000000000:ℚ) (1932896122013,1937759042411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6123255521737,6137506215830), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147)⟩,⟨powerIntervalFromScaled (102867926879515787/250000000000000000:ℚ) (2695829054734,2701237172822), powerIntervalFromScaled (113713054815737333/250000000000000000:ℚ) (3125729717893,3131291861984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5610090558170,5625480038226), powerIntervalFromScaled (1557/2000:ℚ) (5895975655718,5910756867631)⟩,⟨powerIntervalFromScaled (114509843917415787/250000000000000000:ℚ) (3158115168391,3163685086195), powerIntervalFromScaled (126542178904912333/250000000000000000:ℚ) (3660020664461,3665649122390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7542495869707,7552584244649), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7875976691768,7884894202463)⟩,⟨powerIntervalFromScaled (65156410546615787/250000000000000000:ℚ) (1373820736652,1377996186253), powerIntervalFromScaled (78232046116487333/250000000000000000:ℚ) (1799617644457,1804342324924)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6856373505825,6868648174346)⟩,⟨powerIntervalFromScaled (189734117384985161/500000000000000000:ℚ) (2392118959583,2397355841172), powerIntervalFromScaled (458433632831269033/1000000000000000000:ℚ) (3162128787185,3167699632930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5895975655718,5910756867631), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6490217775446,6503528324354)⟩,⟨powerIntervalFromScaled (207990109884585161/500000000000000000:ℚ) (2739546763398,2744975074040), powerIntervalFromScaled (505114578730669033/1000000000000000000:ℚ) (3648774299556,3654402656230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7875976691768,7884894202463), powerIntervalFromScaled (397992053/428291200:ℚ) (8565749620630,8572036728696)⟩,⟨powerIntervalFromScaled (104564689667485161/500000000000000000:ℚ) (992666045391,996177830539), powerIntervalFromScaled (307114475125669033/1000000000000000000:ℚ) (1750481662596,1755151623503)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6856373505825,6868648174346), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7369396890148,7380065755626)⟩,⟨powerIntervalFromScaled (356148880793833071/1000000000000000000:ℚ) (2178325694962,2183407029741), powerIntervalFromScaled (85607034454271027/200000000000000000:ℚ) (2857547671211,2863025204623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6490217775446,6503528324354), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7114547056717,7126035476263)⟩,⟨powerIntervalFromScaled (381551908730133071/1000000000000000000:ℚ) (2411534361640,2416783880057), powerIntervalFromScaled (92930149061851027/200000000000000000:ℚ) (3225637158303,3231221656659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8565749620630,8572036728696), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9286048215604,9289308675389)⟩,⟨powerIntervalFromScaled (165224588817533071/1000000000000000000:ℚ) (701018193188,703872437464), powerIntervalFromScaled (51419512158171027/200000000000000000:ℚ) (1346456171340,1350589994408)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7369396890148,7380065755626), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (195375155492712769/500000000000000000:ℚ) (2497846125429,2503148953089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7114547056717,7126035476263), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (208117647164262769/500000000000000000:ℚ) (2742026919274,2747456343315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9286048215604,9289308675389), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (7876163295028823/250000000000000000:ℚ) (60717661661,61193310139), powerIntervalFromScaled (99542589219912769/500000000000000000:ℚ) (923098281399,926466862402)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220)⟩,⟨powerIntervalFromScaled (20863481489/500000000000:ℚ) (91933201509,92594643709), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (429021187/401523000:ℚ) (11492472056308,11500087362745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2978909721893/10000000000000:ℚ) (1673433492965,1678013376233)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11502965244134,11510637527318)⟩,⟨powerIntervalFromScaled (9284618957887667/250000000000000000:ℚ) (77408369919,77985808975), powerIntervalFromScaled (140184877749632421/1000000000000000000:ℚ) (550007218953,552451475067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11492472056308,11500087362745), powerIntervalFromScaled (473147337/428291200:ℚ) (12326512567565,12338796321607)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (76476354562732421/1000000000000000000:ℚ) (224839936141,226148201978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15163088075986,15193175385060)⟩,⟨powerIntervalFromScaled (197463775961267579/1000000000000000000:ℚ) (912021895475,915366949755), powerIntervalFromScaled (82778827485662333/250000000000000000:ℚ) (1956131100841,1961016653197)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11502965244134,11510637527318), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12170224038343,12181611838604)⟩,⟨powerIntervalFromScaled (3214352061819251/500000000000000000:ℚ) (5812630204,5879215516), powerIntervalFromScaled (121159211407767169/1000000000000000000:ℚ) (443465157628,445582585859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12326512567565,12338796321607), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13191208298186,13208617439284)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48135927972180749/500000000000000000:ℚ) (315828569326,317501278942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15163088075986,15193175385060), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16125261886176,16161992620617)⟩,⟨powerIntervalFromScaled (244853071777432831/1000000000000000000:ℚ) (1252876325598,1256861251279), powerIntervalFromScaled (195804687038830749/500000000000000000:ℚ) (2505956875037,2511264475186)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12170224038343,12181611838604), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12511250163117,12524605190750)⟩,⟨powerIntervalFromScaled (8796006559150139/500000000000000000:ℚ) (25689255118,25924568161), powerIntervalFromScaled (40374300822901229/500000000000000000:ℚ) (243625705813,245013219738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13191208298186,13208617439284), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13635082964858,13655229775193)⟩,⟨powerIntervalFromScaled (10674912169248771/500000000000000000:ℚ) (34187534755,34485621169), powerIntervalFromScaled (47735222662999861/500000000000000000:ℚ) (311955219959,313613331728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16125261886176,16161992620617), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16617986933670,16658227409529)⟩,⟨powerIntervalFromScaled (157377591568748771/500000000000000000:ℚ) (1815149340066,1819890887375), powerIntervalFromScaled (197885104379799861/500000000000000000:ℚ) (2545360721597,2550690938496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12511250163117,12524605190750), powerIntervalFromScaled (567930197/503872000:ℚ) (12857216127925,12872612373160)⟩,⟨powerIntervalFromScaled (1123072625454299/125000000000000000:ℚ) (9527368977,9629230577), powerIntervalFromScaled (1505718628363597/20000000000000000:ℚ) (219692712223,220978851943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13635082964858,13655229775193), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14086658393481,14109661418924)⟩,⟨powerIntervalFromScaled (741946975118403/20000000000000000:ℚ) (77281861470,77858551511), powerIntervalFromScaled (14340040446595701/125000000000000000:ℚ) (409119387094,411123487728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16617986933670,16658227409529), powerIntervalFromScaled (331943657/256974720:ℚ) (17118485636724,17162362961970)⟩,⟨powerIntervalFromScaled (6707754912742403/20000000000000000:ℚ) (1993504778400,1998425850541), powerIntervalFromScaled (52498809734670701/125000000000000000:ℚ) (2778623187425,2784068643190)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12857216127925,12872612373160), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13208128353470,13225640554860)⟩,⟨powerIntervalFromScaled (2210880345130453/1000000000000000000:ℚ) (1202465140,1219173046), powerIntervalFromScaled (35835627897781559/500000000000000000:ℚ) (204301338163,205520193153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14086658393481,14109661418924), powerIntervalFromScaled (614351017/513949440:ℚ) (14545946541689,14571925727391)⟩,⟨powerIntervalFromScaled (25636485380018441/500000000000000000:ℚ) (124609072299,125447271898), powerIntervalFromScaled (132417636907969547/1000000000000000000:ℚ) (505620648755,507932986316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17118485636724,17162362961970), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17626768987700,17674411568114)⟩,⟨powerIntervalFromScaled (177227847542168441/500000000000000000:ℚ) (2163055452230,2168124484232), powerIntervalFromScaled (442666220980269547/1000000000000000000:ℚ) (3002903162865,3008431114610)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (31/64:ℚ) (2166373970497,2182134982580)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13208128353470,13225640554860), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13385441300165,13404039738323)⟩,⟨powerIntervalFromScaled (15255045821330961/1000000000000000000:ℚ) (20814804385,21012225605), powerIntervalFromScaled (2647717225178201/50000000000000000:ℚ) (130687993472,131557503426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14545946541689,14571925727391), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14778486577270,14805999255083)⟩,⟨powerIntervalFromScaled (4041373715916799/50000000000000000:ℚ) (243977070432,245366044853), powerIntervalFromScaled (124940905854669039/1000000000000000000:ℚ) (464049177973,466232548335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17626768987700,17674411568114), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17883833303453,17933407065185)⟩,⟨powerIntervalFromScaled (19445485945971799/50000000000000000:ℚ) (2480496961672,2485789445395), powerIntervalFromScaled (437681686864869039/1000000000000000000:ℚ) (2953122153495,2958634076586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2166373970497,2182134982580), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13385441300165,13404039738323), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (13620143978776193/1000000000000000000:ℚ) (17607463348,17779011958), powerIntervalFromScaled (13047215885064759/250000000000000000:ℚ) (127908857760,128764108544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14778486577270,14805999255083), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (21778916042560241/250000000000000000:ℚ) (272508580549,274013651965), powerIntervalFromScaled (132213761292323807/1000000000000000000:ℚ) (504471893855,506780740121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17883833303453,17933407065185), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (99412584197135241/250000000000000000:ℚ) (2563230805887,2568570971314), powerIntervalFromScaled (447448710280923807/1000000000000000000:ℚ) (3050917946450,3056460162188)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (33/64:ℚ) (2471864543558,2488291914613)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13743784793930,13764612682321)⟩,⟨powerIntervalFromScaled (3113688661492689/250000000000000000:ℚ) (15429502644,15582976872), powerIntervalFromScaled (51892872287993397/1000000000000000000:ℚ) (126839417277,127689156368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15249365866730,15280037208615)⟩,⟨powerIntervalFromScaled (93003729336206603/1000000000000000000:ℚ) (300130450784,301743536915), powerIntervalFromScaled (34771924495857311/250000000000000000:ℚ) (543664488710,546090241136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18403813936216,18457347963377)⟩,⟨powerIntervalFromScaled (405992593182206603/1000000000000000000:ℚ) (2643006085659,2648388357219), powerIntervalFromScaled (114204693364907311/250000000000000000:ℚ) (3145699619315,3151266617237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2471864543558,2488291914613), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13743784793930,13764612682321), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13924816900637,13946788184824)⟩,⟨powerIntervalFromScaled (5880437115046051/500000000000000000:ℚ) (14177554409,14320428278), powerIntervalFromScaled (13017030389242481/250000000000000000:ℚ) (127472257397,128325259692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15249365866730,15280037208615), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15487708009287,15520004862395)⟩,⟨powerIntervalFromScaled (24622496430757519/250000000000000000:ℚ) (326629169849,328342202406), powerIntervalFromScaled (72780396763503949/500000000000000000:ℚ) (581425581191,583959865071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18403813936216,18457347963377), powerIntervalFromScaled (1017399767/755808000:ℚ) (18666732916724,18722296343496)⟩,⟨powerIntervalFromScaled (103483698167907519/250000000000000000:ℚ) (2719684750534,2725104020513), powerIntervalFromScaled (232894970818553949/500000000000000000:ℚ) (3237318243334,3242905043506)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (35/64:ℚ) (2798619323582,2815561044515)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13924816900637,13946788184824), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14107090279682,14130224194240)⟩,⟨powerIntervalFromScaled (11540442446611297/1000000000000000000:ℚ) (13787046795,13926579998), powerIntervalFromScaled (10543262673042407/200000000000000000:ℚ) (129821740275,130686815497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15487708009287,15520004862395), powerIntervalFromScaled (125027083/100774400:ℚ) (15727987060140,15761940435083)⟩,⟨powerIntervalFromScaled (20714559499957593/200000000000000000:ℚ) (351815598422,353620562641), powerIntervalFromScaled (151631181637688703/1000000000000000000:ℚ) (617572308504,620206956024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18666732916724,18722296343496), powerIntervalFromScaled (34824463141/25697472000:ℚ) (18931606102121,18989231982000)⟩,⟨powerIntervalFromScaled (84295057648697593/200000000000000000:ℚ) (2793136574868,2798588183814), powerIntervalFromScaled (474360336329388703/1000000000000000000:ℚ) (3325632517536,3331234651104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2798619323582,2815561044515), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14107090279682,14130224194240), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14290605700001,14314921569535)⟩,⟨powerIntervalFromScaled (5897672773759279/500000000000000000:ℚ) (14238939770,14382337251), powerIntervalFromScaled (6729887956429369/125000000000000000:ℚ) (133924085022,134810084375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15727987060140,15761940435083), powerIntervalFromScaled (8028694307/6424368000:ℚ) (15970204439764,16005845514278)⟩,⟨powerIntervalFromScaled (13531321799295631/125000000000000000:ℚ) (375521728351,377410688074), powerIntervalFromScaled (78648524463390721/500000000000000000:ℚ) (651938400845,654665455813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (18931606102121,18989231982000), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19198434804021,19258156346117)⟩,⟨powerIntervalFromScaled (53576559824058131/125000000000000000:ℚ) (2863238848932,2868718565448), powerIntervalFromScaled (241264066055340721/500000000000000000:ℚ) (3410508473834,3416121962981)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14290605700001,14314921569535), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14475363926273,14500881164967)⟩,⟨powerIntervalFromScaled (6263709638624981/500000000000000000:ℚ) (15562573968,15717165483), powerIntervalFromScaled (27719052382053299/500000000000000000:ℚ) (139836931878,140752751607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (15970204439764,16005845514278), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16214361559327,16251721677289)⟩,⟨powerIntervalFromScaled (56260884606096701/500000000000000000:ℚ) (397598222364,399563334580), powerIntervalFromScaled (81278315977475019/500000000000000000:ℚ) (684372643705,687184360777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19198434804021,19258156346117), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19467220326166,19529070894367)⟩,⟨powerIntervalFromScaled (217672402818946701/500000000000000000:ℚ) (2929876106423,2935380106413), powerIntervalFromScaled (245145776831375019/500000000000000000:ℚ) (3491819215112,3497440552480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14475363926273,14500881164967), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14661365718964,14688103830142)⟩,⟨powerIntervalFromScaled (858653224206329/62500000000000000:ℚ) (17833701619,18007102979), powerIntervalFromScaled (2875744387620691/50000000000000000:ℚ) (147638442792,148593022640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16214361559327,16251721677289), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16460459820818,16499570491282)⟩,⟨powerIntervalFromScaled (5819243777649309/50000000000000000:ℚ) (417912516262,419946037800), powerIntervalFromScaled (10463013407918671/62500000000000000:ℚ) (714737637614,717626477192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19467220326166,19529070894367), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19737963964531,19801977076675)⟩,⟨powerIntervalFromScaled (22083537611844309/50000000000000000:ℚ) (2992939884048,2998464729477), powerIntervalFromScaled (31103054566624921/62500000000000000:ℚ) (3569444682490,3575070810117)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14661365718964,14688103830142), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14848611834379,14876590410069)⟩,⟨powerIntervalFromScaled (7715092567156233/500000000000000000:ℚ) (21168531233,21368756911), powerIntervalFromScaled (30035492239662951/500000000000000000:ℚ) (157426026913,158428341998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16460459820818,16499570491282), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16708500617172,16749393513411)⟩,⟨powerIntervalFromScaled (59919212853037049/500000000000000000:ℚ) (436347338102,438441626362), powerIntervalFromScaled (85925062599943767/500000000000000000:ℚ) (742908790351,745867410045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19737963964531,19801977076675), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20010667007412,20076876334472)⟩,⟨powerIntervalFromScaled (223794420038687049/500000000000000000:ℚ) (3052328509612,3057871126830), powerIntervalFromScaled (252299203652993767/500000000000000000:ℚ) (3643271448531,3648899736362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14848611834379,14876590410069), powerIntervalFromScaled (1040238779/856582400:ℚ) (15037103024705,15066341745207)⟩,⟨powerIntervalFromScaled (8802159793171467/500000000000000000:ℚ) (25715787981,25951303108), powerIntervalFromScaled (31553944787539663/500000000000000000:ℚ) (169314800079,170373845376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16708500617172,16749393513411), powerIntervalFromScaled (826156537/642436800:ℚ) (16958485332391,17001192290957)⟩,⟨powerIntervalFromScaled (61440494352110337/500000000000000000:ℚ) (452799544562,454947053662), powerIntervalFromScaled (87940367494328533/500000000000000000:ℚ) (768773494144,771794737462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20010667007412,20076876334472), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20285330735530,20353770100808)⟩,⟨powerIntervalFromScaled (226548813864110337/500000000000000000:ℚ) (3107946915544,3113504573210), powerIntervalFromScaled (255569257986878533/500000000000000000:ℚ) (3713192533701,3718820757692)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15037103024705,15066341745207), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15417823618559,15449642020543)⟩,⟨powerIntervalFromScaled (517089426134743/500000000000000000:ℚ) (391718906,397843326), powerIntervalFromScaled (44801814646571979/500000000000000000:ℚ) (284075009248,285625810157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (16958485332391,17001192290957), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17464292011493,17510723252840)⟩,⟨powerIntervalFromScaled (51267300737728021/500000000000000000:ℚ) (346622200714,348408441976), powerIntervalFromScaled (102536972188715257/500000000000000000:ℚ) (964381367070,967835860500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20285330735530,20353770100808), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20840545333020,20913546849969)⟩,⟨powerIntervalFromScaled (217609570894678021/500000000000000000:ℚ) (2928627749443,2934131315987), powerIntervalFromScaled (272678152045165257/500000000000000000:ℚ) (4085921536092,4091516334182)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15417823618559,15449642020543), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15803533437512,15838011290851)⟩,⟨powerIntervalFromScaled (1511131351152487/200000000000000000:ℚ) (7377779280,7459574074), powerIntervalFromScaled (49657684830811233/500000000000000000:ℚ) (330677964412,332405970511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17464292011493,17510723252840), powerIntervalFromScaled (2831478811/2141456000:ℚ) (17977890756005,18028175562638)⟩,⟨powerIntervalFromScaled (52665734815888767/500000000000000000:ℚ) (360669685127,362506299328), powerIntervalFromScaled (42292154084587513/200000000000000000:ℚ) (1009045319229,1012589714443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20840545333020,20913546849969), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21403617854697,21481318624692)⟩,⟨powerIntervalFromScaled (221478400892238767/500000000000000000:ℚ) (3005813492149,3011342341717), powerIntervalFromScaled (111355015325667513/200000000000000000:ℚ) (4212839586895,4218410889546)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15803533437512,15838011290851), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16194238355636,16231456121306)⟩,⟨powerIntervalFromScaled (16032013749183653/1000000000000000000:ℚ) (22398580401,22608488341), powerIntervalFromScaled (110978504617620937/1000000000000000000:ℚ) (389574669408,391512327700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (17977890756005,18028175562638), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18499292328333,18553561256245)⟩,⟨powerIntervalFromScaled (106457227231679063/1000000000000000000:ℚ) (366374485902,368231315406), powerIntervalFromScaled (216178499744716347/1000000000000000000:ℚ) (1042453148801,1046062801244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21403617854697,21481318624692), powerIntervalFromScaled (18693022417/12848736000:ℚ) (21974558282801,22057096597729)⟩,⟨powerIntervalFromScaled (449029937100879063/1000000000000000000:ℚ) (3066846959721,3072393651392), powerIntervalFromScaled (566532033893116347/1000000000000000000:ℚ) (4322274206166,4327820550638)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16194238355636,16231456121306), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085)⟩,⟨powerIntervalFromScaled (3309404657302271/125000000000000000:ℚ) (46968990170,47355518972), powerIntervalFromScaled (124603366336566889/1000000000000000000:ℚ) (462199710037,464377213720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18499292328333,18553561256245), powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602)⟩,⟨powerIntervalFromScaled (105902030933133111/1000000000000000000:ℚ) (363557407495,365404271679), powerIntervalFromScaled (27401960524160229/125000000000000000:ℚ) (1064145389537,1067796532998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (21974558282801,22057096597729), powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088)⟩,⟨powerIntervalFromScaled (453428626379933111/1000000000000000000:ℚ) (3111299084890,3116857600149), powerIntervalFromScaled (71826955442735229/125000000000000000:ℚ) (4413623428167,4419145691326)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17396381530989,17442308614145)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1978488140712279/10000000000000000:ℚ) (914648323211,917998974686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602), powerIntervalFromScaled (527069327/377904000:ℚ) (20110419676819,20177436831657)⟩,⟨powerIntervalFromScaled (460075032714721/10000000000000000:ℚ) (106189215225,106929657430), powerIntervalFromScaled (27548702491207577/100000000000000000:ℚ) (1491017183038,1495361666160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23734685153412,23832577580482)⟩,⟨powerIntervalFromScaled (3984944160676721/10000000000000000:ℚ) (2571266647200,2576611224097), powerIntervalFromScaled (64100109979457577/100000000000000000:ℚ) (5186647852780,5191856124639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17396381530989,17442308614145), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18222890794038,18275038778450)⟩,⟨powerIntervalFromScaled (13913458193036829/500000000000000000:ℚ) (50551514364,50961798142), powerIntervalFromScaled (239987199808291609/1000000000000000000:ℚ) (1216296744336,1220220599788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20110419676819,20177436831657), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21223710238727,21299901724646)⟩,⟨powerIntervalFromScaled (31416614774708391/1000000000000000000:ℚ) (60467358861,60941431394), powerIntervalFromScaled (137329689116763171/500000000000000000:ℚ) (1484409366975,1488744705567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23734685153412,23832577580482), powerIntervalFromScaled (4964344433/3212184000:ℚ) (24947620655123,25056461912433)⟩,⟨powerIntervalFromScaled (393843162434008391/1000000000000000000:ℚ) (2527086596704,2532406441657), powerIntervalFromScaled (325157698506113171/500000000000000000:ℚ) (5298287035578,5303434741832)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18222890794038,18275038778450), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216545460298212769/500000000000000000:ℚ) (2907511879560,2913007990808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21223710238727,21299901724646), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23544746757850,23640951256282)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (385606614673016861/1000000000000000000:ℚ) (2449460360639,2454733875761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (24947620655123,25056461912433), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (119691032756037231/500000000000000000:ℚ) (1211772097314,1215688282724), powerIntervalFromScaled (781627614589416861/1000000000000000000:ℚ) (6951002796093,6954868836193)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T13Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T13Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T13Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T13Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T13Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T13Pack4Fast.wy smallRowParametersB0T13Pack4Fast.wz smallRowParametersB0T13Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T14Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8688271273129/8000000000000:ℚ),(5323375273129/8000000000000:ℚ),(-361347/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (3978399/1070728000:ℚ) (74603904,78897144)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265124555869257311/250000000000000000:ℚ) (10904354622282,10905800235865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (227931016364082311/250000000000000000:ℚ) (8724705180447,8726525092380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1049220092207,1060491132061), powerIntervalFromScaled (379754819/3212184000:ℚ) (110510380685,112895347886)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (243128272582007311/250000000000000000:ℚ) (9596909228704,9597512909594)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB0T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (74603904,78897144), powerIntervalFromScaled (1530954473/12848736000:ℚ) (112350483558,114766180243)⟩,⟨powerIntervalFromScaled (213292597104735241/250000000000000000:ℚ) (7910349385473,7913184765632), powerIntervalFromScaled (492660003708149861/500000000000000000:ℚ) (9784054733919,9784381289870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196), powerIntervalFromScaled (1776981197/6424368000:ℚ) (664214895583,672806357527)⟩,⟨powerIntervalFromScaled (199341592672635241/250000000000000000:ℚ) (7158604200326,7162263455338), powerIntervalFromScaled (479949945381649861/500000000000000000:ℚ) (9413737961603,9414607487836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (110510380685,112895347886), powerIntervalFromScaled (3002232961/12848736000:ℚ) (465277663322,472091698828)⟩,⟨powerIntervalFromScaled (204359459140110241/250000000000000000:ℚ) (7426197838988,7429577023470), powerIntervalFromScaled (487138214869099861/500000000000000000:ℚ) (9622607365317,9623173319986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (112350483558,114766180243), powerIntervalFromScaled (1507084079/6424368000:ℚ) (469189107709,476041539087)⟩,⟨powerIntervalFromScaled (936320110270132831/1000000000000000000:ℚ) (9074378695889,9075726290245), powerIntervalFromScaled (263985680770212333/250000000000000000:ℚ) (10835384434593,10836715621559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (664214895583,672806357527), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171)⟩,⟨powerIntervalFromScaled (854485368961732831/1000000000000000000:ℚ) (7928353879474,7931168146422), powerIntervalFromScaled (250189070469587333/250000000000000000:ℚ) (10011149090534,10011166171096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (465277663322,472091698828), powerIntervalFromScaled (747574441/2141456000:ℚ) (1085461840487,1096945643028)⟩,⟨powerIntervalFromScaled (874229699876032831/1000000000000000000:ℚ) (8200270951711,8202758839377), powerIntervalFromScaled (255162501276112333/250000000000000000:ℚ) (10305851403681,10306326811508)⟩⟩])

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (469189107709,476041539087), powerIntervalFromScaled (7511550001/25697472000:ℚ) (746312352142,755548309211)⟩,⟨powerIntervalFromScaled (495389110641735161/500000000000000000:ℚ) (9864168361470,9864374608732), powerIntervalFromScaled (1047793233531569033/1000000000000000000:ℚ) (10712352957542,10713481700836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757)⟩,⟨powerIntervalFromScaled (448909025364435161/500000000000000000:ℚ) (8528979342683,8531054341893), powerIntervalFromScaled (966527342968269033/1000000000000000000:ℚ) (9509841118361,9510571837257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1085461840487,1096945643028), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1499086509935,1512630073603)⟩,⟨powerIntervalFromScaled (457535022422135161/500000000000000000:ℚ) (8772012907165,8773770151685), powerIntervalFromScaled (986165960253769033/1000000000000000000:ℚ) (9796457509285,9796765504978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (746312352142,755548309211), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1091565100337,1103084160150)⟩,⟨powerIntervalFromScaled (983847040341433071/1000000000000000000:ℚ) (9762471209479,9762830007070), powerIntervalFromScaled (207808257527931027/200000000000000000:ℚ) (10580730463562,10581645027052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371)⟩,⟨powerIntervalFromScaled (881139590319333071/1000000000000000000:ℚ) (8296129669288,8298499192404), powerIntervalFromScaled (189316086278851027/200000000000000000:ℚ) (9221550759850,9222693365046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1499086509935,1512630073603), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1983374510678,1998639945024)⟩,⟨powerIntervalFromScaled (894291461854033071/1000000000000000000:ℚ) (8479571108963,8481709423390), powerIntervalFromScaled (192752774372071027/200000000000000000:ℚ) (9469730390130,9470519224398)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1091565100337,1103084160150), powerIntervalFromScaled (747574441/1606092000:ℚ) (1991752150007,2007041970487)⟩,⟨powerIntervalFromScaled (228168447203228823/250000000000000000:ℚ) (8738124624998,8739926800212), powerIntervalFromScaled (509266744983262769/500000000000000000:ℚ) (10274367193284,10274793013017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (458118484729762769/500000000000000000:ℚ) (8788531077383,8790266348819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1983374510678,1998639945024), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (464676274466212769/500000000000000000:ℚ) (8974873767501,8976357896400)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T14Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1991752150007,2007041970487), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3178712583267,3196025677635)⟩,⟨powerIntervalFromScaled (1616174864473/2000000000000:ℚ) (7301143784239,7304655719462), powerIntervalFromScaled (235706699784421177/250000000000000000:ℚ) (9167620807125,9168838948164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (51477517/75580800:ℚ) (4446977008705,4464088779587)⟩,⟨powerIntervalFromScaled (6812811220413/10000000000000:ℚ) (5674896597659,5679813900037), powerIntervalFromScaled (206300579388246177/250000000000000000:ℚ) (7530560721194,7533826655330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (2978362567/4282912000:ℚ) (4646469096534,4663378529829)⟩,⟨powerIntervalFromScaled (6613521470171/10000000000000:ℚ) (5431559757448,5436630461119), powerIntervalFromScaled (206300579388246177/250000000000000000:ℚ) (7530560721194,7533826655330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3178712583267,3196025677635), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4659574733740,4676469435600)⟩,⟨powerIntervalFromScaled (134812106717228973/200000000000000000:ℚ) (5586334634143,5591309648648), powerIntervalFromScaled (435587844734364839/500000000000000000:ℚ) (8158018300970,8160557819283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4446977008705,4464088779587), powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968)⟩,⟨powerIntervalFromScaled (108938398489868973/200000000000000000:ℚ) (4078576432195,4084172407340), powerIntervalFromScaled (372174623462464839/500000000000000000:ℚ) (6467226396171,6471537053192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/4282912000:ℚ) (4646469096534,4663378529829), powerIntervalFromScaled (306420629/377904000:ℚ) (6424747114829,6438232750112)⟩,⟨powerIntervalFromScaled (99576840426988973/200000000000000000:ℚ) (3571936662174,3577562900519), powerIntervalFromScaled (362200019071014839/500000000000000000:ℚ) (6213002707167,6217525100471)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4659574733740,4676469435600), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6440286979051,6453731340733)⟩,⟨powerIntervalFromScaled (135707273622512667/250000000000000000:ℚ) (4058001658102,4063600822594), powerIntervalFromScaled (805498262447167169/1000000000000000000:ℚ) (7266637050346,7270185042596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7697124378560,7706678322829)⟩,⟨powerIntervalFromScaled (104383599070112667/250000000000000000:ℚ) (2754669649765,2760104696165), powerIntervalFromScaled (675904870166167169/1000000000000000000:ℚ) (5608913042726,5613873546212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6424747114829,6438232750112), powerIntervalFromScaled (11901515071/12848736000:ℚ) (8507957132322,8514474998446)⟩,⟨powerIntervalFromScaled (84188682179687667/250000000000000000:ℚ) (2005510729788,2010442983816), powerIntervalFromScaled (628981024338267169/1000000000000000000:ℚ) (5043716405561,5048996848318)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6440286979051,6453731340733), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8525969746488,8532415888722)⟩,⟨powerIntervalFromScaled (208405471660550139/500000000000000000:ℚ) (2747626762994,2753058688321), powerIntervalFromScaled (186676073912914759/250000000000000000:ℚ) (6497454469172,6501738922605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7697124378560,7706678322829), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (151202040219800139/500000000000000000:ℚ) (1710993781828,1715618240345), powerIntervalFromScaled (155255138925189759/250000000000000000:ℚ) (4949769912653,4955094431650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11901515071/12848736000:ℚ) (8507957132322,8514474998446), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714)⟩,⟨powerIntervalFromScaled (89995836210950139/500000000000000000:ℚ) (795446002917,798530429251), powerIntervalFromScaled (134984320081139759/250000000000000000:ℚ) (4026129596358,4031733386293)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB0T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8525969746488,8532415888722), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10916568419305,10921128160476)⟩,⟨powerIntervalFromScaled (74200801707617689/250000000000000000:ℚ) (1664420879416,1668989875941), powerIntervalFromScaled (347686049182089663/500000000000000000:ℚ) (5849013489772,5853811201060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585)⟩,⟨powerIntervalFromScaled (49931964204892689/250000000000000000:ℚ) (927500570805,930878445775), powerIntervalFromScaled (290236072555739663/500000000000000000:ℚ) (4480188935315,4485691827041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10896154541342,10900608597714), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13586887425165,13606733590087)⟩,⟨powerIntervalFromScaled (7060665967342689/250000000000000000:ℚ) (51670383459,52088004802), powerIntervalFromScaled (229176809439389663/500000000000000000:ℚ) (3161314095739,3166884753760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10916568419305,10921128160476), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13609801889061,13629790893215)⟩,⟨powerIntervalFromScaled (91509645792534743/500000000000000000:ℚ) (815276460891,818406971533), powerIntervalFromScaled (652370359969666889/1000000000000000000:ℚ) (5323020462255,5328154261271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585), powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646)⟩,⟨powerIntervalFromScaled (55476668070984743/500000000000000000:ℚ) (389444254361,391381464337), powerIntervalFromScaled (555815183125466889/1000000000000000000:ℚ) (4202122364887,4207695879961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13586887425165,13606733590087), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (385338459383666889/1000000000000000000:ℚ) (2446946259268,2452218211612)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13609801889061,13629790893215), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16615384335493,16655606086801)⟩,⟨powerIntervalFromScaled (7669604957352423/100000000000000000:ℚ) (225794062002,227106409291), powerIntervalFromScaled (618645164001091609/1000000000000000000:ℚ) (4921847000600,4927184097026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420)⟩,⟨powerIntervalFromScaled (3695089581162423/100000000000000000:ℚ) (76831909128,77405932559), powerIntervalFromScaled (547034760639091609/1000000000000000000:ℚ) (4104498731388,4110090462485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085), powerIntervalFromScaled (5944789937/4282912000:ℚ) (19908313003789,19973695918046)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (320630934358691609/1000000000000000000:ℚ) (1865391126900,1870185850520)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16615384335493,16655606086801), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18236249231210,18288499260252)⟩,⟨powerIntervalFromScaled (149638584929983139/1000000000000000000:ℚ) (605629760479,608231617167), powerIntervalFromScaled (450909321734655417/1000000000000000000:ℚ) (3085814330584,3091366186977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851)⟩,⟨powerIntervalFromScaled (128831361370083139/1000000000000000000:ℚ) (485537028450,487787742978), powerIntervalFromScaled (411450273423855417/1000000000000000000:ℚ) (2695621757017,2701029776788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (19908313003789,19973695918046), powerIntervalFromScaled (37151953307/25697472000:ℚ) (21686607855938,21766697361937)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (198181225238516861/1000000000000000000:ℚ) (916917729954,920273208467)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18236249231210,18288499260252), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (215877538439612769/500000000000000000:ℚ) (2894283055552,2899774376767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (205553092309162769/500000000000000000:ℚ) (2692294640237,2697701078687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (21686607855938,21766697361937), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23544746757850,23640951256282)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25228271339405469/100000000000000000:ℚ) (1309399027354,1313475118903)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T14Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T14Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3104102846978,3121360914767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32059825274397577/100000000000000000:ℚ) (1865110454408,1869904886767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (120138137/321218400:ℚ) (1255387527536,1267794912794)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1049220092207,1060491132061), powerIntervalFromScaled (49037531/100380750:ℚ) (2205631301503,2221488835184)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40820133252567577/100000000000000000:ℚ) (2664259493326,2669652356635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3104102846978,3121360914767), powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357)⟩,⟨powerIntervalFromScaled (51531571764133111/1000000000000000000:ℚ) (125537941459,126380954289), powerIntervalFromScaled (139013423106032311/250000000000000000:ℚ) (4204784501691,4210357471100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1255387527536,1267794912794), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (259091020641933111/1000000000000000000:ℚ) (1361896057651,1366053471213), powerIntervalFromScaled (185231306092082311/250000000000000000:ℚ) (6423358780960,6427707081052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2205631301503,2221488835184), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501)⟩,⟨powerIntervalFromScaled (127929141149733111/1000000000000000000:ℚ) (480525962992,482761105375), powerIntervalFromScaled (161475211742907311/250000000000000000:ℚ) (5245279580991,5250456497279)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5433608585487,5449339375899)⟩,⟨powerIntervalFromScaled (79928267213335241/250000000000000000:ℚ) (1857513604021,1862300128349), powerIntervalFromScaled (263602128220649861/500000000000000000:ℚ) (3886761674401,3892381118509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426)⟩,⟨powerIntervalFromScaled (133169205500160241/250000000000000000:ℚ) (3946466919120,3952080576639), powerIntervalFromScaled (367357369585899861/500000000000000000:ℚ) (6344038023210,6348453224921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4797145378276,4813875006409)⟩,⟨powerIntervalFromScaled (95814876450585241/250000000000000000:ℚ) (2427483226911,2432742946919), powerIntervalFromScaled (301825043362499861/500000000000000000:ℚ) (4746760278099,4752170665522)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5433608585487,5449339375899), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5888556151433,5903353992245)⟩,⟨powerIntervalFromScaled (393588864954332831/1000000000000000000:ℚ) (2524678275049,2529996738053), powerIntervalFromScaled (243714626733630749/500000000000000000:ℚ) (3461768817967,3467387595709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245)⟩,⟨powerIntervalFromScaled (607789230754332831/1000000000000000000:ℚ) (4794885480548,4800276691266), powerIntervalFromScaled (350279267246980749/500000000000000000:ℚ) (5913526357372,5918277735085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4797145378276,4813875006409), powerIntervalFromScaled (190739977/256974720:ℚ) (5331670408533,5347586044566)⟩,⟨powerIntervalFromScaled (449165659722232831/1000000000000000000:ℚ) (3068215453091,3073762523388), powerIntervalFromScaled (275537787094180749/500000000000000000:ℚ) (4149333876265,4154917677044)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5888556151433,5903353992245), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6123255521737,6137506215830)⟩,⟨powerIntervalFromScaled (415905818223467579/1000000000000000000:ℚ) (2738823474332,2744251459626), powerIntervalFromScaled (46124988408919719/100000000000000000:ℚ) (3190846573872,3196423832432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245), powerIntervalFromScaled (331943657/513949440:ℚ) (3975610158596,3993027966055)⟩,⟨powerIntervalFromScaled (630353643200967579/1000000000000000000:ℚ) (5059973053089,5065245596028), powerIntervalFromScaled (67571776376709719/100000000000000000:ℚ) (5606621143361,5611583126180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5331670408533,5347586044566), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5610090558170,5625480038226)⟩,⟨powerIntervalFromScaled (467108435983867579/1000000000000000000:ℚ) (3250854806590,3256444193604), powerIntervalFromScaled (51693845837919719/100000000000000000:ℚ) (3775558029615,3781184497051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6123255521737,6137506215830), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147)⟩,⟨powerIntervalFromScaled (102867926879515787/250000000000000000:ℚ) (2695829054734,2701237172822), powerIntervalFromScaled (113713054815737333/250000000000000000:ℚ) (3125729717893,3131291861984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3975610158596,3993027966055), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026)⟩,⟨powerIntervalFromScaled (156479543132540787/250000000000000000:ℚ) (5007502342771,5012800095303), powerIntervalFromScaled (167404188894262333/250000000000000000:ℚ) (5532054640745,5537063969119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5610090558170,5625480038226), powerIntervalFromScaled (1557/2000:ℚ) (5895975655718,5910756867631)⟩,⟨powerIntervalFromScaled (114509843917415787/250000000000000000:ℚ) (3158115168391,3163685086195), powerIntervalFromScaled (126542178904912333/250000000000000000:ℚ) (3660020664461,3665649122390)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6607154603129,6620144684507)⟩,⟨powerIntervalFromScaled (202159291876935161/500000000000000000:ℚ) (2626934694336,2632308783166), powerIntervalFromScaled (445757351349089007/1000000000000000000:ℚ) (3033909127943,3039446423906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4461094441081,4478193264507)⟩,⟨powerIntervalFromScaled (309256862876935161/500000000000000000:ℚ) (4920303422266,4925641206923), powerIntervalFromScaled (660568355990589007/1000000000000000000:ℚ) (5422060013697,5427136372998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5895975655718,5910756867631), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6189345070733,6203433945740)⟩,⟨powerIntervalFromScaled (222994828815285161/500000000000000000:ℚ) (3036243452759,3041781432537), powerIntervalFromScaled (492438297248489007/1000000000000000000:ℚ) (3514412120484,3520035121687)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6607154603129,6620144684507), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6856373505825,6868648174346)⟩,⟨powerIntervalFromScaled (394471882479863607/1000000000000000000:ℚ) (2533044061900,2538367310302), powerIntervalFromScaled (433996683989569033/1000000000000000000:ℚ) (2916492693662,2921992004294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4461094441081,4478193264507), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123)⟩,⟨powerIntervalFromScaled (608164629402163607/1000000000000000000:ℚ) (4799257923951,4804647355666), powerIntervalFromScaled (648602700194369033/1000000000000000000:ℚ) (5277701517682,5282860664380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6189345070733,6203433945740), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6490217775446,6503528324354)⟩,⟨powerIntervalFromScaled (430983867479063607/1000000000000000000:ℚ) (2886654655430,2892143172463), powerIntervalFromScaled (475777637229169033/1000000000000000000:ℚ) (3340310928109,3345915260044)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6856373505825,6868648174346), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7369396890148,7380065755626)⟩,⟨powerIntervalFromScaled (356148880793833071/1000000000000000000:ℚ) (2178325694962,2183407029741), powerIntervalFromScaled (85607034454271027/200000000000000000:ℚ) (2857547671211,2863025204623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123), powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203)⟩,⟨powerIntervalFromScaled (568079348036133071/1000000000000000000:ℚ) (4339711975457,4345253949003), powerIntervalFromScaled (128436702621451027/200000000000000000:ℚ) (5200777468032,5205978275729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6490217775446,6503528324354), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7114547056717,7126035476263)⟩,⟨powerIntervalFromScaled (381551908730133071/1000000000000000000:ℚ) (2411534361640,2416783880057), powerIntervalFromScaled (92930149061851027/200000000000000000:ℚ) (3225637158303,3231221656659)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7369396890148,7380065755626), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (195375155492712769/500000000000000000:ℚ) (2497846125429,2503148953089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (301610249146912769/500000000000000000:ℚ) (4741774494716,4747186826353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7114547056717,7126035476263), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (208117647164262769/500000000000000000:ℚ) (2742026919274,2747456343315)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9617273920649,9619052790602)⟩,⟨powerIntervalFromScaled (828923604699/5000000000000:ℚ) (704529248651,707392385358), powerIntervalFromScaled (74149515595371177/250000000000000000:ℚ) (1662722928036,1667289865179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7663006996442,7672680129830)⟩,⟨powerIntervalFromScaled (360421987017/1000000000000:ℚ) (2217017020953,2222128797534), powerIntervalFromScaled (125657337824596177/250000000000000000:ℚ) (3622304165540,3627932074445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (1066432811/1070728000:ℚ) (9915546482734,9915945049464)⟩,⟨powerIntervalFromScaled (170119368817/1250000000000:ℚ) (526487897510,528862967019), powerIntervalFromScaled (74149515595371177/250000000000000000:ℚ) (1662722928036,1667289865179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9617273920649,9619052790602), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220)⟩,⟨powerIntervalFromScaled (11148888024828973/200000000000000000:ℚ) (140979082799,141900617976), powerIntervalFromScaled (113659777865264839/500000000000000000:ℚ) (1122724938104,1126484781075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7663006996442,7672680129830), powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380)⟩,⟨powerIntervalFromScaled (47182601941628973/200000000000000000:ℚ) (1185938902850,1189810798129), powerIntervalFromScaled (211373124075614839/500000000000000000:ℚ) (2805579023119,2811035815387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1070728000:ℚ) (9915546482734,9915945049464), powerIntervalFromScaled (429021187/401523000:ℚ) (11492472056308,11500087362745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (98746149761014839/500000000000000000:ℚ) (912216377246,915561846385)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12170224038343,12181611838604)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (185917053377267169/1000000000000000000:ℚ) (834403280000,837577539235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069)⟩,⟨powerIntervalFromScaled (32880544364112667/250000000000000000:ℚ) (500581390160,502878382559), powerIntervalFromScaled (366087938772667169/1000000000000000000:ℚ) (2268657600181,2273808400253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11492472056308,11500087362745), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13191208298186,13208617439284)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33164878841262333/250000000000000000:ℚ) (506984626662,509301104426)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12170224038343,12181611838604), powerIntervalFromScaled (567930197/503872000:ℚ) (12857216127925,12872612373160)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2187770877911597/20000000000000000:ℚ) (381363728420,383273029093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499)⟩,⟨powerIntervalFromScaled (66546597221700139/500000000000000000:ℚ) (509433154060,511757049951), powerIntervalFromScaled (5400139187267597/20000000000000000:ℚ) (1447441861387,1451725204372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13191208298186,13208617439284), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14086658393481,14109661418924)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (70456804849549861/500000000000000000:ℚ) (554233069584,556689591466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12857216127925,12872612373160), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26252845191064759/250000000000000000:ℚ) (359052908748,360883768723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (104438338099330453/1000000000000000000:ℚ) (356164316358,357984867780), powerIntervalFromScaled (63616272746789759/250000000000000000:ℚ) (1326154205278,1330256596017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14086658393481,14109661418924), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (4483211447835241/250000000000000000:ℚ) (26427349086,26668268126), powerIntervalFromScaled (179428651740169547/1000000000000000000:ℚ) (791775705217,794851519562)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13924816900637,13946788184824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17511820579742481/250000000000000000:ℚ) (197504783689,198693367787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12617926006314,12631905598734)⟩,⟨powerIntervalFromScaled (31431365751167689/250000000000000000:ℚ) (468357165739,470554157668), powerIntervalFromScaled (51815281606592481/250000000000000000:ℚ) (979603133448,983088614753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15487708009287,15520004862395)⟩,⟨powerIntervalFromScaled (18712329826307519/250000000000000000:ℚ) (217814523184,219092543341), powerIntervalFromScaled (40771115840357311/250000000000000000:ℚ) (687655569098,690475722269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13924816900637,13946788184824), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14290605700001,14314921569535)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9008305194491869/125000000000000000:ℚ) (205966433542,207192651229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12617926006314,12631905598734), powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200)⟩,⟨powerIntervalFromScaled (117739578150611297/1000000000000000000:ℚ) (425113216001,427170618701), powerIntervalFromScaled (25344441373529369/125000000000000000:ℚ) (948330492571,951751911443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15487708009287,15520004862395), powerIntervalFromScaled (8028694307/6424368000:ℚ) (15970204439764,16005845514278)⟩,⟨powerIntervalFromScaled (10527833663633131/125000000000000000:ℚ) (259255826915,260707573141), powerIntervalFromScaled (176021689557188703/1000000000000000000:ℚ) (769683165533,772706586803)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14290605700001,14314921569535), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14661365718964,14688103830142)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3799535518980691/50000000000000000:ℚ) (222735435804,224034677231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257)⟩,⟨powerIntervalFromScaled (55689693274124981/500000000000000000:ℚ) (391653809945,393598606489), powerIntervalFromScaled (9994215763585691/50000000000000000:ℚ) (928573319403,931953454268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (15970204439764,16005845514278), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16460459820818,16499570491282)⟩,⟨powerIntervalFromScaled (4598458179834309/50000000000000000:ℚ) (295215081384,296809242271), powerIntervalFromScaled (93670756677125019/500000000000000000:ℚ) (843857809164,847053444561)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14661365718964,14688103830142), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14848611834379,14876590410069)⟩,⟨powerIntervalFromScaled (7715092567156233/500000000000000000:ℚ) (21168531233,21368756911), powerIntervalFromScaled (30035492239662951/500000000000000000:ℚ) (157426026913,158428341998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13716697823319,13737355609960)⟩,⟨powerIntervalFromScaled (64676832572606233/500000000000000000:ℚ) (488445635420,490705352163), powerIntervalFromScaled (88448876290412951/500000000000000000:ℚ) (775344742844,778381682213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16460459820818,16499570491282), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16708500617172,16749393513411)⟩,⟨powerIntervalFromScaled (59919212853037049/500000000000000000:ℚ) (436347338102,438441626362), powerIntervalFromScaled (85925062599943767/500000000000000000:ℚ) (742908790351,745867410045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14848611834379,14876590410069), powerIntervalFromScaled (1040238779/856582400:ℚ) (15037103024705,15066341745207)⟩,⟨powerIntervalFromScaled (8802159793171467/500000000000000000:ℚ) (25715787981,25951303108), powerIntervalFromScaled (31553944787539663/500000000000000000:ℚ) (169314800079,170373845376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13716697823319,13737355609960), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724)⟩,⟨powerIntervalFromScaled (63903988617321467/500000000000000000:ℚ) (479854278830,482087327847), powerIntervalFromScaled (88149645340539663/500000000000000000:ℚ) (771475720254,774503428474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16708500617172,16749393513411), powerIntervalFromScaled (826156537/642436800:ℚ) (16958485332391,17001192290957)⟩,⟨powerIntervalFromScaled (61440494352110337/500000000000000000:ℚ) (452799544562,454947053662), powerIntervalFromScaled (87940367494328533/500000000000000000:ℚ) (768773494144,771794737462)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15037103024705,15066341745207), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15226840038065,15257358671524)⟩,⟨powerIntervalFromScaled (10131256877084743/500000000000000000:ℚ) (31648768060,31928484843), powerIntervalFromScaled (33313531123439953/500000000000000000:ℚ) (183435891340,184560658558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14169676111092,14193211839667)⟩,⟨powerIntervalFromScaled (63338598469934743/500000000000000000:ℚ) (473600323228,475813811730), powerIntervalFromScaled (88057514908189953/500000000000000000:ℚ) (770285741808,773310604871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (16958485332391,17001192290957), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17210415341666,17254968361458)⟩,⟨powerIntervalFromScaled (62755584260860047/500000000000000000:ℚ) (467179204557,469372477912), powerIntervalFromScaled (89749227619615257/500000000000000000:ℚ) (792230452584,795307335361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15226840038065,15257358671524), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15417823618559,15449642020543)⟩,⟨powerIntervalFromScaled (23406387565895111/1000000000000000000:ℚ) (39158582228,39491814595), powerIntervalFromScaled (35314963978571979/500000000000000000:ℚ) (199934699532,201134146750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14169676111092,14193211839667), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444)⟩,⟨powerIntervalFromScaled (125962861375795111/1000000000000000000:ℚ) (469663243999,471864353629), powerIntervalFromScaled (88173160327221979/500000000000000000:ℚ) (771779540291,774807974472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17210415341666,17254968361458), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17464292011493,17510723252840)⟩,⟨powerIntervalFromScaled (63863801201478021/500000000000000000:ℚ) (479408880231,481640540327), powerIntervalFromScaled (182701735663804889/1000000000000000000:ℚ) (813189130765,816314825749)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15417823618559,15449642020543), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15610054506311,15643192619390)⟩,⟨powerIntervalFromScaled (5407504780372487/200000000000000000:ℚ) (48448964085,48845355509), powerIntervalFromScaled (15023575997264711/200000000000000000:ℚ) (218969184006,220252198786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14630369276942,14656903145409)⟩,⟨powerIntervalFromScaled (25133294259992487/200000000000000000:ℚ) (468032797184,470228765604), powerIntervalFromScaled (35398896463444711/200000000000000000:ℚ) (775970681059,779009111079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17464292011493,17510723252840), powerIntervalFromScaled (33744874669/25697472000:ℚ) (17720116699789,17768458483541)⟩,⟨powerIntervalFromScaled (25905791861415289/200000000000000000:ℚ) (489423069366,491685805323), powerIntervalFromScaled (37097812502647513/200000000000000000:ℚ) (831569308545,834737128437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15610054506311,15643192619390), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15803533437512,15838011290851)⟩,⟨powerIntervalFromScaled (31157470298531761/1000000000000000000:ℚ) (59732521961,60201958613), powerIntervalFromScaled (40046140443211233/500000000000000000:ℚ) (240708250793,242083607763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14630369276942,14656903145409), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777)⟩,⟨powerIntervalFromScaled (125789492805931761/1000000000000000000:ℚ) (468709318528,470907421246), powerIntervalFromScaled (89030401911661233/500000000000000000:ℚ) (782881635303,785936472218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (17720116699789,17768458483541), powerIntervalFromScaled (2831478811/2141456000:ℚ) (17977890756005,18028175562638)⟩,⟨powerIntervalFromScaled (65456969230688767/500000000000000000:ℚ) (497167783185,499454336581), powerIntervalFromScaled (187858956880168239/1000000000000000000:ℚ) (847300721610,850504100828)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15803533437512,15838011290851), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16194238355636,16231456121306)⟩,⟨powerIntervalFromScaled (16032013749183653/1000000000000000000:ℚ) (22398580401,22608488341), powerIntervalFromScaled (110978504617620937/1000000000000000000:ℚ) (389574669408,391512327700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840)⟩,⟨powerIntervalFromScaled (102461668595783653/1000000000000000000:ℚ) (346258304010,348043228916), powerIntervalFromScaled (204970586214120937/1000000000000000000:ℚ) (963663947227,967116971124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (17977890756005,18028175562638), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18499292328333,18553561256245)⟩,⟨powerIntervalFromScaled (106457227231679063/1000000000000000000:ℚ) (366374485902,368231315406), powerIntervalFromScaled (216178499744716347/1000000000000000000:ℚ) (1042453148801,1046062801244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16194238355636,16231456121306), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085)⟩,⟨powerIntervalFromScaled (3309404657302271/125000000000000000:ℚ) (46968990170,47355518972), powerIntervalFromScaled (124603366336566889/1000000000000000000:ℚ) (462199710037,464377213720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540)⟩,⟨powerIntervalFromScaled (13052996214114771/125000000000000000:ℚ) (356091984999,357912277831), powerIntervalFromScaled (210437190754766889/1000000000000000000:ℚ) (1001843475847,1005373583225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18499292328333,18553561256245), powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602)⟩,⟨powerIntervalFromScaled (105902030933133111/1000000000000000000:ℚ) (363557407495,365404271679), powerIntervalFromScaled (27401960524160229/125000000000000000:ℚ) (1064145389537,1067796532998)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085), powerIntervalFromScaled (13230439789/10278988800:ℚ) (16990656679435,17033598384842)⟩,⟨powerIntervalFromScaled (3889681976942423/100000000000000000:ℚ) (82879021650,83488553297), powerIntervalFromScaled (140199873675117163/1000000000000000000:ℚ) (550094073780,552538582494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375)⟩,⟨powerIntervalFromScaled (10808544691612423/100000000000000000:ℚ) (374676432368,376562437403), powerIntervalFromScaled (217601133047317163/1000000000000000000:ℚ) (1052595965708,1056225103641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602), powerIntervalFromScaled (1179165737/856582400:ℚ) (19565546349581,19628180212402)⟩,⟨powerIntervalFromScaled (103656443667582837/1000000000000000000:ℚ) (352235107460,354041578912), powerIntervalFromScaled (22056136298657577/100000000000000000:ℚ) (1073802490320,1077471886321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (16990656679435,17033598384842), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17396381530989,17442308614145)⟩,⟨powerIntervalFromScaled (13326949794321881/250000000000000000:ℚ) (131977724239,132853820563), powerIntervalFromScaled (1577775646762279/10000000000000000:ℚ) (654880461423,657615296165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375), powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046)⟩,⟨powerIntervalFromScaled (28364129946796881/250000000000000000:ℚ) (402483653952,404465360497), powerIntervalFromScaled (2264713889315279/10000000000000000:ℚ) (1116546566876,1120295170532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19565546349581,19628180212402), powerIntervalFromScaled (527069327/377904000:ℚ) (20110419676819,20177436831657)⟩,⟨powerIntervalFromScaled (997114023383721/10000000000000000:ℚ) (332626346215,334361530790), powerIntervalFromScaled (55051255643478119/250000000000000000:ℚ) (1071242517767,1074907088263)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17396381530989,17442308614145), powerIntervalFromScaled (67647347827/51394944000:ℚ) (17807124376028,17856119998850)⟩,⟨powerIntervalFromScaled (34859397173036829/500000000000000000:ℚ) (196139060701,197321519115), powerIntervalFromScaled (44336406338353881/250000000000000000:ℚ) (778244296807,781288134855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876)⟩,⟨powerIntervalFromScaled (60273599221736829/500000000000000000:ℚ) (440162352219,442269065020), powerIntervalFromScaled (59264147787428881/250000000000000000:ℚ) (1194435019285,1198321575064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20110419676819,20177436831657), powerIntervalFromScaled (18153228181/12848736000:ℚ) (20663137594868,20734673555133)⟩,⟨powerIntervalFromScaled (23514547307396119/250000000000000000:ℚ) (305167203714,306799554296), powerIntervalFromScaled (109068280641113171/500000000000000000:ℚ) (1056421556095,1060058004456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (17807124376028,17856119998850), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18222890794038,18275038778450)⟩,⟨powerIntervalFromScaled (1377188072035253/15625000000000000:ℚ) (277252048096,278775962842), powerIntervalFromScaled (198912915304391609/1000000000000000000:ℚ) (921919443023,925285529847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046)⟩,⟨powerIntervalFromScaled (2021361167979003/15625000000000000:ℚ) (488520607609,490780556041), powerIntervalFromScaled (249365054683591609/1000000000000000000:ℚ) (1287106389399,1291146980359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (20663137594868,20734673555133), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21223710238727,21299901724646)⟩,⟨powerIntervalFromScaled (86688406579608391/1000000000000000000:ℚ) (270537936243,272035142175), powerIntervalFromScaled (3349160281395997/15625000000000000:ℚ) (1029436756712,1033021181524)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18222890794038,18275038778450), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19069516391930,19128223176196)⟩,⟨powerIntervalFromScaled (65666193335583139/1000000000000000000:ℚ) (179544162321,180650989135), powerIntervalFromScaled (290158675880155417/1000000000000000000:ℚ) (1609710335202,1614211626355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676)⟩,⟨powerIntervalFromScaled (86845238087583139/1000000000000000000:ℚ) (271260755712,272760849203), powerIntervalFromScaled (331075484660555417/1000000000000000000:ℚ) (1955783798653,1960669015843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21223710238727,21299901724646), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22368459664922,22454377128301)⟩,⟨powerIntervalFromScaled (9923268588744583/1000000000000000000:ℚ) (11032674773,11148129875), powerIntervalFromScaled (266949201874916861/1000000000000000000:ℚ) (1423309674613,1427558297600)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19069516391930,19128223176196), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (174214180403612769/500000000000000000:ℚ) (2108979247320,2114003377389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (184721445704262769/500000000000000000:ℚ) (2299415551828,2304588737647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22368459664922,22454377128301), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23544746757850,23640951256282)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25228271339405469/100000000000000000:ℚ) (1309399027354,1313475118903)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T14Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T14Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T14Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T14Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T14Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T14Pack4Fast.wy smallRowParametersB0T14Pack4Fast.wz smallRowParametersB0T14Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7584828273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5526796273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-14799/62500:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7872220273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4601436273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-74511/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8579529273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3232257273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-1244/15625:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8688271273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5323375273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-361347/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB0T11Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB0T12Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB0T13Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB0T14Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
