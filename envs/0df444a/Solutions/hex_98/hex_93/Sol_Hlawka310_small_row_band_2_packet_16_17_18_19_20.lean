-- Prove2me | solution 1 for Hlawka310.small_row_band_2_packet_16_17_18_19_20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:10:40.583295+00:00
-- url     : https://prove2.me/submissions/89808504-9f6d-4a85-b85d-65ddd1e5cca5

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

def smallRowParametersB2T16Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8681479273129/8000000000000:ℚ),(5324359273129/8000000000000:ℚ),(-357333/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (3978399/1070728000:ℚ) (66705576,70544290)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265272005632517783/250000000000000000:ℚ) (10910415176404,10911847928553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (228501419646642783/250000000000000000:ℚ) (8760493281816,8762237919970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1027036109663,1038068842461), powerIntervalFromScaled (379754819/3212184000:ℚ) (105890532565,108175797040)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (243466809304742783/250000000000000000:ℚ) (9617786052539,9618350073369)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB2T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (66705576,70544290), powerIntervalFromScaled (1530954473/12848736000:ℚ) (107670562857,109985634528)⟩,⟨powerIntervalFromScaled (214317458403426071/250000000000000000:ℚ) (7972035284547,7974754575789), powerIntervalFromScaled (197617250182419081/200000000000000000:ℚ) (9825159280614,9825420063042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005), powerIntervalFromScaled (1776981197/6424368000:ℚ) (647359699117,655733143098)⟩,⟨powerIntervalFromScaled (200673770689176071/250000000000000000:ℚ) (7236478928392,7240001877833), powerIntervalFromScaled (192707025106859081/200000000000000000:ℚ) (9467992513812,9468771404092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (105890532565,108175797040), powerIntervalFromScaled (3002232961/12848736000:ℚ) (451943228206,458561979646)⟩,⟨powerIntervalFromScaled (205603049775476071/250000000000000000:ℚ) (7499588625443,7502836452261), powerIntervalFromScaled (195500773642639081/200000000000000000:ℚ) (9670688454877,9671175750051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (107670562857,109985634528), powerIntervalFromScaled (1507084079/6424368000:ℚ) (455778739295,462435314401)⟩,⟨powerIntervalFromScaled (940473444237983611/1000000000000000000:ℚ) (9136379883228,9137621700024), powerIntervalFromScaled (1058065425223234071/1000000000000000000:ℚ) (10864775322901,10866133436606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (647359699117,655733143098), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842)⟩,⟨powerIntervalFromScaled (859774117693883611/1000000000000000000:ℚ) (8006332033579,8009011287038), powerIntervalFromScaled (1004096511597234071/1000000000000000000:ℚ) (10060255410244,10060346489963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (451943228206,458561979646), powerIntervalFromScaled (747574441/2141456000:ℚ) (1062853644787,1074098260610)⟩,⟨powerIntervalFromScaled (879307149617083611/1000000000000000000:ℚ) (8275454075311,8277811566852), powerIntervalFromScaled (1023638158688334071/1000000000000000000:ℚ) (10349278319628,10349813791143)⟩⟩])

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (455778739295,462435314401), powerIntervalFromScaled (7511550001/25697472000:ℚ) (728177763827,737189297063)⟩,⟨powerIntervalFromScaled (248572982865602167/250000000000000000:ℚ) (9916107668789,9916233375991), powerIntervalFromScaled (1050220075890291743/1000000000000000000:ℚ) (10746599761196,10747765960923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374)⟩,⟨powerIntervalFromScaled (225582416232827167/250000000000000000:ℚ) (8596290851363,8598247595307), powerIntervalFromScaled (970085002376791743/1000000000000000000:ℚ) (9562864308054,9563507520622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1062853644787,1074098260610), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1472362089925,1485664210633)⟩,⟨powerIntervalFromScaled (229861110026352167/250000000000000000:ℚ) (8837319038545,8838962844698), powerIntervalFromScaled (989512585341091743/1000000000000000000:ℚ) (9846039383643,9846269266691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (728177763827,737189297063), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1068886591176,1080166329392)⟩,⟨powerIntervalFromScaled (197448591609526319/200000000000000000:ℚ) (9812821005153,9813100015025), powerIntervalFromScaled (1041425760747474469/1000000000000000000:ℚ) (10614621706186,10615575896707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146)⟩,⟨powerIntervalFromScaled (177071585974446319/200000000000000000:ℚ) (8359397127971,8361651545592), powerIntervalFromScaled (949961322772974469/1000000000000000000:ℚ) (9272350711795,9273404866247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1472362089925,1485664210633), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1953192539534,1968225672368)⟩,⟨powerIntervalFromScaled (179687404750006319/200000000000000000:ℚ) (8541769509370,8543795642358), powerIntervalFromScaled (967007328137674469/1000000000000000000:ℚ) (9518247929030,9518955125235)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1068886591176,1080166329392), powerIntervalFromScaled (747574441/1606092000:ℚ) (1961521059256,1976578808717)⟩,⟨powerIntervalFromScaled (916303117490098363/1000000000000000000:ℚ) (8792919749567,8794621951717), powerIntervalFromScaled (510400670441312769/500000000000000000:ℚ) (10307159419634,10307629364033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (459664163182862769/500000000000000000:ℚ) (8835676617683,8837322590005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1953192539534,1968225672368), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (466185373023412769/500000000000000000:ℚ) (9020770977527,9022169963684)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T16Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1961521059256,1976578808717), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3144367245216,3161493275147)⟩,⟨powerIntervalFromScaled (8115406724853/10000000000000:ℚ) (7354143935852,7357545594912), powerIntervalFromScaled (945266895712601637/1000000000000000000:ℚ) (9204994392135,9206141886756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (51477517/75580800:ℚ) (4412949994332,4429930830768)⟩,⟨powerIntervalFromScaled (427935573077/625000000000:ℚ) (5726684601709,5731490292788), powerIntervalFromScaled (828052290977701637/1000000000000000000:ℚ) (7575403399827,7578569353389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (2978362567/4282912000:ℚ) (4612833948690,4629620976933)⟩,⟨powerIntervalFromScaled (6647279023067/10000000000000:ℚ) (5482585022906,5487545553183), powerIntervalFromScaled (828052290977701637/1000000000000000000:ℚ) (7575403399827,7578569353389)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3144367245216,3161493275147), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4625968216214,4642741067450)⟩,⟨powerIntervalFromScaled (676862356124825531/1000000000000000000:ℚ) (5630509578702,5635378182109), powerIntervalFromScaled (218233103577422833/250000000000000000:ℚ) (8187311049330,8189775394333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4412949994332,4429930830768), powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679)⟩,⟨powerIntervalFromScaled (547046623201925531/1000000000000000000:ℚ) (4115768299193,4121270066188), powerIntervalFromScaled (186518534849522833/250000000000000000:ℚ) (6497906976922,6502123584612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/4282912000:ℚ) (4612833948690,4629620976933), powerIntervalFromScaled (306420629/377904000:ℚ) (6397860526847,6411289726801)⟩,⟨powerIntervalFromScaled (500007490189725531/1000000000000000000:ℚ) (3605656064722,3611194897665), powerIntervalFromScaled (181521435990572833/250000000000000000:ℚ) (6243328252549,6247755388925)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4625968216214,4642741067450), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6413482218910,6426870624562)⟩,⟨powerIntervalFromScaled (543860456034865929/1000000000000000000:ℚ) (4080538004876,4086045533981), powerIntervalFromScaled (806066202700516389/1000000000000000000:ℚ) (7281250184482,7284727319669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7678052007326,7687582278291)⟩,⟨powerIntervalFromScaled (417789290661965929/1000000000000000000:ℚ) (2767984019969,2773339170799), powerIntervalFromScaled (676030626402216389/1000000000000000000:ℚ) (5620330173884,5625205292247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6397860526847,6411289726801), powerIntervalFromScaled (11901515071/12848736000:ℚ) (8494936364623,8501444255658)⟩,⟨powerIntervalFromScaled (336403092925265929/1000000000000000000:ℚ) (2012244390639,2017105043818), powerIntervalFromScaled (628876971637216389/1000000000000000000:ℚ) (5053002450678,5058195306160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6413482218910,6426870624562), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8513092068306,8519528474246)⟩,⟨powerIntervalFromScaled (83066846221140919/200000000000000000:ℚ) (2744079275854,2749424063296), powerIntervalFromScaled (186440845260623929/250000000000000000:ℚ) (6493924159650,6498144178036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7678052007326,7687582278291), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (59988330150680919/200000000000000000:ℚ) (1699636354540,1704174794310), powerIntervalFromScaled (154826600550223929/250000000000000000:ℚ) (4940237403324,4945482324167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11901515071/12848736000:ℚ) (8494936364623,8501444255658), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291)⟩,⟨powerIntervalFromScaled (35266972240240919/200000000000000000:ℚ) (777745168676,780739837749), powerIntervalFromScaled (134404491617798929/250000000000000000:ℚ) (4011795265293,4017312716354)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB2T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8513092068306,8519528474246), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10925689806200,10930253357284)⟩,⟨powerIntervalFromScaled (73073577824682217/250000000000000000:ℚ) (1636246898124,1640709909626), powerIntervalFromScaled (692727722561949031/1000000000000000000:ℚ) (5825808870221,5830547178357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758)⟩,⟨powerIntervalFromScaled (48544194987832217/250000000000000000:ℚ) (896275039558,899534078567), powerIntervalFromScaled (576842978017349031/1000000000000000000:ℚ) (4449886520371,4455311610586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10905064474778,10909522173291), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13626608744002,13646512929265)⟩,⟨powerIntervalFromScaled (5167088525157217/250000000000000000:ℚ) (33161858518,33447964474), powerIntervalFromScaled (453530481914749031/1000000000000000000:ℚ) (3123405758393,3128879710718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10925689806200,10930253357284), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13649809255636,13669857019456)⟩,⟨powerIntervalFromScaled (175098973194957401/1000000000000000000:ℚ) (769736181173,772712047595), powerIntervalFromScaled (161980555051173721/250000000000000000:ℚ) (5279813346311,5284890100745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758), powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767)⟩,⟨powerIntervalFromScaled (102118102563857401/1000000000000000000:ℚ) (348095466485,349858761081), powerIntervalFromScaled (137581521388123721/250000000000000000:ℚ) (4152131400788,4157626744610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13626608744002,13646512929265), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (94457581606123721/250000000000000000:ℚ) (2387308354944,2392459602197)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13649809255636,13669857019456), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16695925205051,16736341925958)⟩,⟨powerIntervalFromScaled (32548311202655069/500000000000000000:ℚ) (179438742633,180527615472), powerIntervalFromScaled (612372260468155777/1000000000000000000:ℚ) (4859047307124,4864327322464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379)⟩,⟨powerIntervalFromScaled (12387863881605069/500000000000000000:ℚ) (43300380521,43656429546), powerIntervalFromScaled (539849483566255777/1000000000000000000:ℚ) (4036325888046,4041840000297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20039293562971,20105106643796)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (310341339636755777/1000000000000000000:ℚ) (1787069089508,1791705748467)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16695925205051,16736341925958), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18340898994718,18393448863553)⟩,⟨powerIntervalFromScaled (68437244877857219/500000000000000000:ℚ) (535707186268,538071668058), powerIntervalFromScaled (220792479294286723/500000000000000000:ℚ) (3003088796159,3008529717113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307)⟩,⟨powerIntervalFromScaled (57874185640157219/500000000000000000:ℚ) (418578221740,420581840493), powerIntervalFromScaled (200776262036036723/500000000000000000:ℚ) (2611129305792,2616410657515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20039293562971,20105106643796), powerIntervalFromScaled (37151953307/25697472000:ℚ) (21847082641663,21927764787434)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (108278551316192781/500000000000000000:ℚ) (1052357261693,1055928731480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18340898994718,18393448863553), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (210645050264212769/500000000000000000:ℚ) (2802185878554,2807555317103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (200161901277562769/500000000000000000:ℚ) (2599379126020,2604654388504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (21847082641663,21927764787434), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23737548848999,23834541142206)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (272911158623743939/1000000000000000000:ℚ) (1479086595847,1483346316908)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T16Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T16Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3069872444446,3086940199402)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (163553644137794931/500000000000000000:ℚ) (1930947711295,1935732108873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (120138137/321218400:ℚ) (1230935846548,1243101568240)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1027036109663,1038068842461), powerIntervalFromScaled (49037531/100380750:ℚ) (2174255011061,2189886962804)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206972787016294931/500000000000000000:ℚ) (2730587476638,2735926276777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3069872444446,3086940199402), powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779)⟩,⟨powerIntervalFromScaled (14614333099351279/250000000000000000:ℚ) (153164907499,154131059468), powerIntervalFromScaled (140768277132067783/250000000000000000:ℚ) (4294441263319,4299906901489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1230935846548,1243101568240), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (66478584860476279/250000000000000000:ℚ) (1423618193764,1427800287164), powerIntervalFromScaled (186741692079517783/250000000000000000:ℚ) (6509351657995,6513558444581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2174255011061,2189886962804), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036)⟩,⟨powerIntervalFromScaled (33737435167926279/250000000000000000:ℚ) (524657461382,526989699706), powerIntervalFromScaled (163158712966692783/250000000000000000:ℚ) (5336427020570,5341472484865)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5402283105378,5417923205680)⟩,⟨powerIntervalFromScaled (81619019124626071/250000000000000000:ℚ) (1925466502398,1930245575518), powerIntervalFromScaled (106669390410559081/200000000000000000:ℚ) (3964978745144,3970501940780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005)⟩,⟨powerIntervalFromScaled (134941580241501071/250000000000000000:ℚ) (4035410838633,4040925079465), powerIntervalFromScaled (148149204237259081/200000000000000000:ℚ) (6429727909904,6434002394692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4763860341062,4780473890516)⟩,⟨powerIntervalFromScaled (97555252003726071/250000000000000000:ℚ) (2503413843549,2508636347865), powerIntervalFromScaled (121976853695559081/200000000000000000:ℚ) (4830021341354,4835313409805)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5402283105378,5417923205680), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5859071657348,5873795404132)⟩,⟨powerIntervalFromScaled (399337435264883611/1000000000000000000:ℚ) (2589958862516,2595229185444), powerIntervalFromScaled (3079937298278431/6250000000000000:ℚ) (3529319990636,3534855378711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061)⟩,⟨powerIntervalFromScaled (614068421271983611/1000000000000000000:ℚ) (4878867361881,4884138996950), powerIntervalFromScaled (4413979036082181/6250000000000000:ℚ) (5993774037329,5998392398242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4763860341062,4780473890516), powerIntervalFromScaled (190739977/256974720:ℚ) (5299981101187,5315802141071)⟩,⟨powerIntervalFromScaled (455136761570983611/1000000000000000000:ℚ) (3139699627064,3145177510245), powerIntervalFromScaled (3478951525975931/6250000000000000:ℚ) (4222342277181,4227823866978)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5859071657348,5873795404132), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6094853322918,6109037916380)⟩,⟨powerIntervalFromScaled (421006882661191117/1000000000000000000:ℚ) (2799413923432,2804782227510), powerIntervalFromScaled (466141911106497991/1000000000000000000:ℚ) (3252061801817,3257563361873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061), powerIntervalFromScaled (331943657/513949440:ℚ) (3941002144567,3958268328576)⟩,⟨powerIntervalFromScaled (636083841441591117/1000000000000000000:ℚ) (5138453835483,5143604711230), powerIntervalFromScaled (681131624302097991/1000000000000000000:ℚ) (5682853273217,5687687940011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5299981101187,5315802141071), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5579437784695,5594743178721)⟩,⟨powerIntervalFromScaled (472436356427091117/1000000000000000000:ℚ) (3316894558784,3322407108681), powerIntervalFromScaled (522050966722597991/1000000000000000000:ℚ) (3842011088024,3847545385129)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6094853322918,6109037916380), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069)⟩,⟨powerIntervalFromScaled (41616686217255097/100000000000000000:ℚ) (2752179098146,2757527432071), powerIntervalFromScaled (459347149217134071/1000000000000000000:ℚ) (3182537902363,3188025514708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3941002144567,3958268328576), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (63133826074305097/100000000000000000:ℚ) (5082134135313,5087312921606), powerIntervalFromScaled (674732267052234071/1000000000000000000:ℚ) (5604451571613,5609336797121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5579437784695,5594743178721), powerIntervalFromScaled (1557/2000:ℚ) (5866524030958,5881231407643)⟩,⟨powerIntervalFromScaled (46296031081515097/100000000000000000:ℚ) (3219447771473,3224943070092), powerIntervalFromScaled (510888703039434071/1000000000000000000:ℚ) (3721725733172,3727265160431)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6581250857974,6594190010960)⟩,⟨powerIntervalFromScaled (102147965018177167/250000000000000000:ℚ) (2678772304848,2684087173561), powerIntervalFromScaled (224922564039134799/500000000000000000:ℚ) (3086124931839,3091589407931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098)⟩,⟨powerIntervalFromScaled (155901192664727167/250000000000000000:ℚ) (4990781924916,4996003982102), powerIntervalFromScaled (332686398751934799/500000000000000000:ℚ) (5490414787152,5495370600698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5866524030958,5881231407643), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6161263241530,6175288193558)⟩,⟨powerIntervalFromScaled (112620510453227167/250000000000000000:ℚ) (3092557653964,3098023813321), powerIntervalFromScaled (248375153724984799/500000000000000000:ℚ) (3571141681176,3576679260902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6581250857974,6594190010960), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6831889936199,6844120772847)⟩,⟨powerIntervalFromScaled (398312402723882431/1000000000000000000:ℚ) (2580180950759,2585446092035), powerIntervalFromScaled (437672864022391743/1000000000000000000:ℚ) (2964016208370,2969444855513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848)⟩,⟨powerIntervalFromScaled (612912544423782431/1000000000000000000:ℚ) (4865357850676,4870635210978), powerIntervalFromScaled (653088709093391743/1000000000000000000:ℚ) (5341889496252,5346931893525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6161263241530,6175288193558), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6463678348616,6476934468789)⟩,⟨powerIntervalFromScaled (435031033129682431/1000000000000000000:ℚ) (2937723499252,2943143451333), powerIntervalFromScaled (479671625666791743/1000000000000000000:ℚ) (3391922569347,3397445458929)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6831889936199,6844120772847), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7348105406688,7358743447938)⟩,⟨powerIntervalFromScaled (71877049238606319/200000000000000000:ℚ) (2217781976861,2222813786280), powerIntervalFromScaled (431054543510274469/1000000000000000000:ℚ) (2898289531677,2903695777817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848), powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787)⟩,⟨powerIntervalFromScaled (114478357881626319/200000000000000000:ℚ) (4399444337215,4404883494666), powerIntervalFromScaled (646102710398474469/1000000000000000000:ℚ) (5258007098122,5263095661760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6463678348616,6476934468789), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7091625751817,7103077158526)⟩,⟨powerIntervalFromScaled (76990375026846319/200000000000000000:ℚ) (2453824165947,2459017250157), powerIntervalFromScaled (467875702268574469/1000000000000000000:ℚ) (3269878889422,3275383661874)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7348105406688,7358743447938), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (196439729665712769/500000000000000000:ℚ) (2528553877682,2533790730021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (303209503524212769/500000000000000000:ℚ) (4789687145489,4794995526877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7091625751817,7103077158526), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (209263712409262769/500000000000000000:ℚ) (2775184163974,2780542375246)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9613717167599,9615495379673)⟩,⟨powerIntervalFromScaled (1661404620327/10000000000000:ℚ) (712484035164,715321749091), powerIntervalFromScaled (297359739940701637/1000000000000000000:ℚ) (1678148390931,1682661667605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7643697299756,7653346058213)⟩,⟨powerIntervalFromScaled (3623553941787/10000000000000:ℚ) (2244809104683,2249861226064), powerIntervalFromScaled (504751224781001637/1000000000000000000:ℚ) (3656112431061,3661652202728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (1066432811/1070728000:ℚ) (9914749397340,9915147932030)⟩,⟨powerIntervalFromScaled (136175206797/1000000000000:ℚ) (531684162936,534036945605), powerIntervalFromScaled (297359739940701637/1000000000000000000:ℚ) (1678148390931,1682661667605)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9613717167599,9615495379673), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036)⟩,⟨powerIntervalFromScaled (54324218966225531/1000000000000000000:ℚ) (137496710332,138386498760), powerIntervalFromScaled (56499355517847833/250000000000000000:ℚ) (1120560521803,1124257218875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7643697299756,7653346058213), powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407)⟩,⟨powerIntervalFromScaled (236195135229125531/1000000000000000000:ℚ) (1195760043638,1199587570376), powerIntervalFromScaled (105749852213922833/250000000000000000:ℚ) (2818934147081,2824310352476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1070728000:ℚ) (9914749397340,9915147932030), powerIntervalFromScaled (429021187/401523000:ℚ) (11507707715340,11515333117448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48973549774322833/250000000000000000:ℚ) (907965796442,911249575260)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12193010294538,12204419416127)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (182275466835316389/1000000000000000000:ℚ) (816610791938,819694961886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308)⟩,⟨powerIntervalFromScaled (129315125460265929/1000000000000000000:ℚ) (492737922928,494975019166), powerIntervalFromScaled (364147965203016389/1000000000000000000:ℚ) (2261171457944,2266235637774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11507707715340,11515333117448), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13226049556148,13243504679112)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (137802949420134071/1000000000000000000:ℚ) (541063674441,543443662415)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12193010294538,12204419416127), powerIntervalFromScaled (567930197/503872000:ℚ) (12888027055068,12903460195738)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10385136329060909/100000000000000000:ℚ) (356825344335,358619493742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104)⟩,⟨powerIntervalFromScaled (25788721583980919/200000000000000000:ℚ) (490655973393,492886757700), powerIntervalFromScaled (26619620675610909/100000000000000000:ℚ) (1425839578389,1430024842373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13226049556148,13243504679112), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14132702007505,14155780220575)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29658188705439081/200000000000000000:ℚ) (602741316903,605294275596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12888027055068,12903460195738), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24577224356673929/250000000000000000:ℚ) (329155231340,330850435379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (98901101827881447/1000000000000000000:ℚ) (332077460213,333783274797), powerIntervalFromScaled (62365102313948929/250000000000000000:ℚ) (1295890891522,1299881624358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14132702007505,14155780220575), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (6539649454251071/250000000000000000:ℚ) (46903601080,47283590960), powerIntervalFromScaled (188492619989018553/1000000000000000000:ℚ) (857930413534,861106677802)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13968794136414,13990834810119)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (62348092059798897/1000000000000000000:ℚ) (168400559563,169438636812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12645900679350,12659911265336)⟩,⟨powerIntervalFromScaled (29832130123382217/250000000000000000:ℚ) (437770269279,439836083218), powerIntervalFromScaled (201202192463298897/1000000000000000000:ℚ) (944403464275,947762908666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15552369064825,15584800757033)⟩,⟨powerIntervalFromScaled (84425886111101103/1000000000000000000:ℚ) (263085072366,264529173360), powerIntervalFromScaled (43290107169042783/250000000000000000:ℚ) (757227396665,760173644335)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13968794136414,13990834810119), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14339278813202,14363677501414)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1994206681993967/31250000000000000:ℚ) (174262216190,175327399456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12645900679350,12659911265336), powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510)⟩,⟨powerIntervalFromScaled (27672177946146111/250000000000000000:ℚ) (391930154642,393845198476), powerIntervalFromScaled (6128248735318967/31250000000000000:ℚ) (909396994903,912683786748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15552369064825,15584800757033), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16041566129796,16077366463844)⟩,⟨powerIntervalFromScaled (369308121161301/3906250000000000:ℚ) (310766983314,312394506555), powerIntervalFromScaled (46726426287203889/250000000000000000:ℚ) (847321630036,850474541436)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14339278813202,14363677501414), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14714890703933,14741726429277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (420059325614887/6250000000000000:ℚ) (188075335932,189203233406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13531652448077,13550970944682)⟩,⟨powerIntervalFromScaled (103686448613002381/1000000000000000000:ℚ) (355991742226,357782959411), powerIntervalFromScaled (1204097932127387/6250000000000000:ℚ) (885961224131,889198246368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16041566129796,16077366463844), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16538774090161,16578070838269)⟩,⟨powerIntervalFromScaled (643870247256363/6250000000000000:ℚ) (352625555324,354404901781), powerIntervalFromScaled (199023540745697619/1000000000000000000:ℚ) (929392148888,932720682684)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14714890703933,14741726429277), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14904621704532,14932705817117)⟩,⟨powerIntervalFromScaled (5925087456854883/1000000000000000000:ℚ) (5273258825,5333490874), powerIntervalFromScaled (25395045259181403/500000000000000000:ℚ) (124536706690,125361300164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13531652448077,13550970944682), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13758044507885,13778764563959)⟩,⟨powerIntervalFromScaled (121319212772654883/1000000000000000000:ℚ) (448560365075,450660584709), powerIntervalFromScaled (84556958051981403/500000000000000000:ℚ) (731329345571,734213274259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16538774090161,16578070838269), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16790386492171,16831479798409)⟩,⟨powerIntervalFromScaled (65799124052218597/500000000000000000:ℚ) (505594155993,507869936977), powerIntervalFromScaled (183952310672345117/1000000000000000000:ℚ) (827690746912,830799915115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14904621704532,14932705817117), powerIntervalFromScaled (1040238779/856582400:ℚ) (15095637318594,15124989855425)⟩,⟨powerIntervalFromScaled (783052317456297/100000000000000000:ℚ) (7948695562,8034524126), powerIntervalFromScaled (53574758939349031/1000000000000000000:ℚ) (134714133559,135590086302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13758044507885,13778764563959), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694)⟩,⟨powerIntervalFromScaled (11947213034766297/100000000000000000:ℚ) (438545852149,440614152415), powerIntervalFromScaled (168232478604049031/1000000000000000000:ℚ) (725726492595,728596758669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16790386492171,16831479798409), powerIntervalFromScaled (826156537/642436800:ℚ) (17044006799471,17086929128789)⟩,⟨powerIntervalFromScaled (135001719824550969/1000000000000000000:ℚ) (524954895769,527288006583), powerIntervalFromScaled (18836340416183703/100000000000000000:ℚ) (857065003499,860239370204)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15095637318594,15124989855425), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15287938472428,15318579563384)⟩,⟨powerIntervalFromScaled (10226718802157401/1000000000000000000:ℚ) (11774234722,11894336427), powerIntervalFromScaled (1776525670582691/31250000000000000:ℚ) (147002909566,147939332951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14216786660910,14240400639765)⟩,⟨powerIntervalFromScaled (118044611164057401/1000000000000000000:ℚ) (430855948499,432899504727), powerIntervalFromScaled (163838239390963/976562500000000:ℚ) (722794543527,725657634039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17044006799471,17086929128789), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17299636716728,17344420706058)⟩,⟨powerIntervalFromScaled (2156064478578967/15625000000000000:ℚ) (542134043923,544517120828), powerIntervalFromScaled (192357395465242599/1000000000000000000:ℚ) (883943285630,887175979088)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15287938472428,15318579563384), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15481526087476,15513475954886)⟩,⟨powerIntervalFromScaled (3278905373173977/250000000000000000:ℚ) (16980615896,17144375882), powerIntervalFromScaled (30307009550265531/500000000000000000:ℚ) (161553027485,162559048256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14216786660910,14240400639765), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393)⟩,⟨powerIntervalFromScaled (29259625385498977/250000000000000000:ℚ) (425462397864,427488475690), powerIntervalFromScaled (83864600126165531/500000000000000000:ℚ) (722533606490,725396057524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17299636716728,17344420706058), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17557277938073,17603956395396)⟩,⟨powerIntervalFromScaled (70277902664734469/500000000000000000:ℚ) (557045498310,559471278612), powerIntervalFromScaled (48983105639576023/250000000000000000:ℚ) (908226541832,911510869837)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15481526087476,15513475954886), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15676401080363,15709680038580)⟩,⟨powerIntervalFromScaled (16499134833789217/1000000000000000000:ℚ) (23803508245,24020856145), powerIntervalFromScaled (64872054426132139/1000000000000000000:ℚ) (178528471826,179613195497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14683485136112,14710115336338)⟩,⟨powerIntervalFromScaled (116455605057989217/1000000000000000000:ℚ) (422347586716,424363523715), powerIntervalFromScaled (168110618809632139/1000000000000000000:ℚ) (724952978739,727821353476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17557277938073,17603956395396), powerIntervalFromScaled (33744874669/25697472000:ℚ) (17816932147234,17865538050659)⟩,⟨powerIntervalFromScaled (142703130633567861/1000000000000000000:ℚ) (569614949165,572076257263), powerIntervalFromScaled (199086666374110783/1000000000000000000:ℚ) (929826010758,933155443044)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15676401080363,15709680038580), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15872564362955,15907192817939)⟩,⟨powerIntervalFromScaled (4075824166322441/200000000000000000:ℚ) (32481150861,32762406445), powerIntervalFromScaled (1740614831361779/25000000000000000:ℚ) (198105259802,199277726925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14683485136112,14710115336338), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094)⟩,⟨powerIntervalFromScaled (23259536903222441/200000000000000000:ℚ) (421504973967,423518161740), powerIntervalFromScaled (4222904691989279/25000000000000000:ℚ) (730071284591,732952151139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (17816932147234,17865538050659), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18078601017676,18129167514531)⟩,⟨powerIntervalFromScaled (3610712835815721/25000000000000000:ℚ) (579779451554,582269183282), powerIntervalFromScaled (40363669765517559/200000000000000000:ℚ) (948662859356,952031008716)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15872564362955,15907192817939), powerIntervalFromScaled (1512547361/1209292800:ℚ) (16070016842409,16106015291310)⟩,⟨powerIntervalFromScaled (12378700880928051/500000000000000000:ℚ) (43253252852,43608985817), powerIntervalFromScaled (18718316567174089/250000000000000000:ℚ) (220469666342,221738803116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15158154493841,15187924671069)⟩,⟨powerIntervalFromScaled (58283231892978051/500000000000000000:ℚ) (422939415009,424957281471), powerIntervalFromScaled (42536861835524089/250000000000000000:ℚ) (737916545668,740816454537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18078601017676,18129167514531), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18342286212732,18394846618666)⟩,⟨powerIntervalFromScaled (36432599800850911/250000000000000000:ℚ) (587487107925,589998213533), powerIntervalFromScaled (102062865486871949/500000000000000000:ℚ) (964667895094,968068497413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512547361/1209292800:ℚ) (16070016842409,16106015291310), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16268759421224,16306148451976)⟩,⟨powerIntervalFromScaled (29635761896788021/1000000000000000000:ℚ) (56360473503,56801377156), powerIntervalFromScaled (40309835258725337/500000000000000000:ℚ) (245816658523,247191223197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15158154493841,15187924671069), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773)⟩,⟨powerIntervalFromScaled (117263629517088021/1000000000000000000:ℚ) (426667371491,428697363076), powerIntervalFromScaled (85902952687125337/500000000000000000:ℚ) (748526183616,751451644733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18342286212732,18394846618666), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18607989385731,18662577183829)⟩,⟨powerIntervalFromScaled (73303633257424663/500000000000000000:ℚ) (592696847644,595222313684), powerIntervalFromScaled (206007111288511979/1000000000000000000:ℚ) (977781343372,981208236737)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16268759421224,16306148451976), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306)⟩,⟨powerIntervalFromScaled (14740199611530871/1000000000000000000:ℚ) (20164611427,20353813443), powerIntervalFromScaled (28403814675573721/250000000000000000:ℚ) (407275154612,409241525954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979)⟩,⟨powerIntervalFromScaled (93790213544230871/1000000000000000000:ℚ) (307132778316,308746733805), powerIntervalFromScaled (50160731431573721/250000000000000000:ℚ) (940542661280,943894190285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18607989385731,18662577183829), powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672)⟩,⟨powerIntervalFromScaled (30076934437101279/250000000000000000:ℚ) (443067370934,445150124968), powerIntervalFromScaled (234644714725069129/1000000000000000000:ℚ) (1184226369652,1188034304869)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17076648619896,17119807658903)⟩,⟨powerIntervalFromScaled (13375024555405069/500000000000000000:ℚ) (48472626992,48862908906), powerIntervalFromScaled (128875264618493339/1000000000000000000:ℚ) (490273291721,492502914388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516)⟩,⟨powerIntervalFromScaled (48467142974755069/500000000000000000:ℚ) (322404225171,324074766058), powerIntervalFromScaled (207373579655293339/1000000000000000000:ℚ) (987341300494,990787193211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672), powerIntervalFromScaled (1179165737/856582400:ℚ) (19691014580774,19754050096574)⟩,⟨powerIntervalFromScaled (118658511949806661/1000000000000000000:ℚ) (434157626546,436211831852), powerIntervalFromScaled (118337097328144931/500000000000000000:ℚ) (1199331035307,1203164593791)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17076648619896,17119807658903), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17488356946473,17534526848088)⟩,⟨powerIntervalFromScaled (40786948614286437/1000000000000000000:ℚ) (90179265741,90820472780), powerIntervalFromScaled (36539157753218507/250000000000000000:ℚ) (590017641481,592535731068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516), powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868)⟩,⟨powerIntervalFromScaled (101816730936286437/1000000000000000000:ℚ) (346584641429,348342562847), powerIntervalFromScaled (53960515022143507/250000000000000000:ℚ) (1047247474033,1050809298661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19691014580774,19754050096574), powerIntervalFromScaled (527069327/377904000:ℚ) (20244677318429,20312141881392)⟩,⟨powerIntervalFromScaled (28819991268731493/250000000000000000:ℚ) (416087712730,418083164438), powerIntervalFromScaled (236974554716113563/1000000000000000000:ℚ) (1201571711093,1205409046106)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17488356946473,17534526848088), powerIntervalFromScaled (67647347827/51394944000:ℚ) (17905250431251,17954516044167)⟩,⟨powerIntervalFromScaled (56863718008540637/1000000000000000000:ℚ) (147059603387,147996302048), powerIntervalFromScaled (41367657573716903/250000000000000000:ℚ) (708260552393,711087806539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422)⟩,⟨powerIntervalFromScaled (108449625783040637/1000000000000000000:ℚ) (380318063408,382193664799), powerIntervalFromScaled (56514738553866903/250000000000000000:ℚ) (1121009557120,1124707057493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20244677318429,20312141881392), powerIntervalFromScaled (18153228181/12848736000:ℚ) (20806457173502,20878489307382)⟩,⟨powerIntervalFromScaled (27540351725183097/250000000000000000:ℚ) (389185439767,391091208172), powerIntervalFromScaled (235533608312959363/1000000000000000000:ℚ) (1190834522033,1194653702709)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (17905250431251,17954516044167), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18327335993421,18379782866011)⟩,⟨powerIntervalFromScaled (14998543889899753/200000000000000000:ℚ) (220987513807,222258846940), powerIntervalFromScaled (186828142906655777/1000000000000000000:ℚ) (846804199193,849955966482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464)⟩,⟨powerIntervalFromScaled (23368920220839753/200000000000000000:ℚ) (424425442230,426448147895), powerIntervalFromScaled (238034467742755777/1000000000000000000:ℚ) (1209489327713,1213339957042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (20806457173502,20878489307382), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21376366732128,21453106243107)⟩,⟨powerIntervalFromScaled (103292531318444223/1000000000000000000:ℚ) (354003120708,355787330936), powerIntervalFromScaled (46467923652020247/200000000000000000:ℚ) (1167145001968,1170923610584)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18327335993421,18379782866011), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19187110693226,19246179499430)⟩,⟨powerIntervalFromScaled (25800713084007219/500000000000000000:ℚ) (127475481196,128315029693), powerIntervalFromScaled (139221939875786723/500000000000000000:ℚ) (1523426430656,1527745944683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299)⟩,⟨powerIntervalFromScaled (36555964040557219/500000000000000000:ℚ) (212879397296,214116128070), powerIntervalFromScaled (159991323503836723/500000000000000000:ℚ) (1869370977747,1874094196481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21376366732128,21453106243107), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22540624601457,22627203351972)⟩,⟨powerIntervalFromScaled (13229597059563277/500000000000000000:ℚ) (47698967345,48084184206), powerIntervalFromScaled (143250479543092781/500000000000000000:ℚ) (1588742364830,1593146431932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19187110693226,19246179499430), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (168334465338812769/500000000000000000:ℚ) (2014585043766,2019447818215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (179006649033012769/500000000000000000:ℚ) (2205333289129,2210355576386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22540624601457,22627203351972), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23737548848999,23834541142206)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (272911158623743939/1000000000000000000:ℚ) (1479086595847,1483346316908)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T16Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T16Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T16Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T16Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T16Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T16Pack4Fast.wy smallRowParametersB2T16Pack4Fast.wz smallRowParametersB2T16Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T17Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9265160273129/8000000000000:ℚ),(5751192273129/8000000000000:ℚ),(-30743/62500:ℚ)⟩

private def firstL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (85987307/1606092000:ℚ) (19590890099,20172862535)⟩,⟨powerIntervalFromScaled (979544504837231/500000000000000000:ℚ) (1034477926,1048861387), powerIntervalFromScaled (265272005632517783/250000000000000000:ℚ) (10910415176404,10911847928553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (228501419646642783/250000000000000000:ℚ) (8760493281816,8762237919970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (3978399/1070728000:ℚ) (66705576,70544290)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265272005632517783/250000000000000000:ℚ) (10910415176404,10911847928553)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (19590890099,20172862535), powerIntervalFromScaled (477677323/3212184000:ℚ) (172612350634,175933492766)⟩,⟨powerIntervalFromScaled (212668761947476071/250000000000000000:ℚ) (7881944295281,7884767699247), powerIntervalFromScaled (1070849767762434071/1000000000000000000:ℚ) (11058229808614,11059906265677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842)⟩,⟨powerIntervalFromScaled (185331384770576071/250000000000000000:ℚ) (6437132294490,6441400546115), powerIntervalFromScaled (1044274685573534071/1000000000000000000:ℚ) (10657319023684,10658341533497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (66705576,70544290), powerIntervalFromScaled (1507084079/6424368000:ℚ) (455778739295,462435314401)⟩,⟨powerIntervalFromScaled (205506216406601071/250000000000000000:ℚ) (7494391018710,7497644416417), powerIntervalFromScaled (1068825810951334071/1000000000000000000:ℚ) (11027530383187,11029155978776)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (172612350634,175933492766), powerIntervalFromScaled (1605006583/6424368000:ℚ) (521178928492,528457887794)⟩,⟨powerIntervalFromScaled (253791268097327167/250000000000000000:ℚ) (10223639443772,10223980220052), powerIntervalFromScaled (1096982302066774469/1000000000000000000:ℚ) (11457046679644,11459395443630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146)⟩,⟨powerIntervalFromScaled (214527300013527167/250000000000000000:ℚ) (7983525343709,7986231246193), powerIntervalFromScaled (988530589687174469/1000000000000000000:ℚ) (9831662430224,9831913596121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (455778739295,462435314401), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1068886591176,1080166329392)⟩,⟨powerIntervalFromScaled (239998557057377167/250000000000000000:ℚ) (9416830739360,9417682204973), powerIntervalFromScaled (1068665663200674469/1000000000000000000:ℚ) (11025102422607,11026724001156)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (521178928492,528457887794), powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936)⟩,⟨powerIntervalFromScaled (1005335752268198363/1000000000000000000:ℚ) (10078506118242,10078624892643), powerIntervalFromScaled (537786053575512769/500000000000000000:ℚ) (11129964294230,11131760098787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (459664163182862769/500000000000000000:ℚ) (8835676617683,8837322590005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1068886591176,1080166329392), powerIntervalFromScaled (747574441/1606092000:ℚ) (1961521059256,1976578808717)⟩,⟨powerIntervalFromScaled (916303117490098363/1000000000000000000:ℚ) (8792919749567,8794621951717), powerIntervalFromScaled (510400670441312769/500000000000000000:ℚ) (10307159419634,10307629364033)⟩⟩])))

private theorem firstLChecked : firstL.check smallRowParametersB2T17Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1843329181272,1858021658129)⟩,⟨powerIntervalFromScaled (9418878341871/10000000000000:ℚ) (9156608653438,9157822742622), powerIntervalFromScaled (1033925236002101637/1000000000000000000:ℚ) (10502472349582,10503248329168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (51477517/75580800:ℚ) (4412949994332,4429930830768)⟩,⟨powerIntervalFromScaled (427935573077/625000000000:ℚ) (5726684601709,5731490292788), powerIntervalFromScaled (828052290977701637/1000000000000000000:ℚ) (7575403399827,7578569353389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1961521059256,1976578808717), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3144367245216,3161493275147)⟩,⟨powerIntervalFromScaled (8115406724853/10000000000000:ℚ) (7354143935852,7357545594912), powerIntervalFromScaled (945266895712601637/1000000000000000000:ℚ) (9204994392135,9206141886756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1843329181272,1858021658129), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2833606564780,2850432268469)⟩,⟨powerIntervalFromScaled (856093236022925531/1000000000000000000:ℚ) (7955937811004,7958675817911), powerIntervalFromScaled (250759055176022833/250000000000000000:ℚ) (10044648546893,10044715983486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4412949994332,4429930830768), powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679)⟩,⟨powerIntervalFromScaled (547046623201925531/1000000000000000000:ℚ) (4115768299193,4121270066188), powerIntervalFromScaled (186518534849522833/250000000000000000:ℚ) (6497906976922,6502123584612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3144367245216,3161493275147), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4625968216214,4642741067450)⟩,⟨powerIntervalFromScaled (676862356124825531/1000000000000000000:ℚ) (5630509578702,5635378182109), powerIntervalFromScaled (218233103577422833/250000000000000000:ℚ) (8187311049330,8189775394333)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2833606564780,2850432268469), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4051706018584,4068927971441)⟩,⟨powerIntervalFromScaled (779654721346965929/1000000000000000000:ℚ) (6932866513015,6936689027700), powerIntervalFromScaled (985302367843916389/1000000000000000000:ℚ) (9784446980318,9784767818899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7678052007326,7687582278291)⟩,⟨powerIntervalFromScaled (417789290661965929/1000000000000000000:ℚ) (2767984019969,2773339170799), powerIntervalFromScaled (676030626402216389/1000000000000000000:ℚ) (5620330173884,5625205292247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4625968216214,4642741067450), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6413482218910,6426870624562)⟩,⟨powerIntervalFromScaled (543860456034865929/1000000000000000000:ℚ) (4080538004876,4086045533981), powerIntervalFromScaled (806066202700516389/1000000000000000000:ℚ) (7281250184482,7284727319669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4051706018584,4068927971441), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5502675462155,5518129172799)⟩,⟨powerIntervalFromScaled (143094832250080919/200000000000000000:ℚ) (6109507422124,6114039004716), powerIntervalFromScaled (245485250268773929/250000000000000000:ℚ) (9735361662385,9735754569920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7678052007326,7687582278291), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (59988330150680919/200000000000000000:ℚ) (1699636354540,1704174794310), powerIntervalFromScaled (154826600550223929/250000000000000000:ℚ) (4940237403324,4945482324167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6413482218910,6426870624562), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8513092068306,8519528474246)⟩,⟨powerIntervalFromScaled (83066846221140919/200000000000000000:ℚ) (2744079275854,2749424063296), powerIntervalFromScaled (186440845260623929/250000000000000000:ℚ) (6493924159650,6498144178036)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB2T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5502675462155,5518129172799), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6316883425841,6330521216004)⟩,⟨powerIntervalFromScaled (188066881356682217/250000000000000000:ℚ) (6577447163165,6581594890789), powerIntervalFromScaled (14225413769526671/15625000000000000:ℚ) (8710052422262,8711862712806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10757077313202,10760780962858)⟩,⟨powerIntervalFromScaled (77310387685332217/250000000000000000:ℚ) (1777756586790,1782383096675), powerIntervalFromScaled (15421877377812717/31250000000000000:ℚ) (3536807201699,3542343036690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8513092068306,8519528474246), powerIntervalFromScaled (25310114221/25697472000:ℚ) (9681661371371,9683131985471)⟩,⟨powerIntervalFromScaled (104251612120007217/250000000000000000:ℚ) (2760354324666,2765706201701), powerIntervalFromScaled (19043275644831467/31250000000000000:ℚ) (4824201293000,4829495746715)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6316883425841,6330521216004), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7190919696014,7202061280642)⟩,⟨powerIntervalFromScaled (738577415017002381/1000000000000000000:ℚ) (6402044310037,6406341985757), powerIntervalFromScaled (912348586808449031/1000000000000000000:ℚ) (8737128638166,8738903741491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10757077313202,10760780962858), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758)⟩,⟨powerIntervalFromScaled (267640676005402381/1000000000000000000:ℚ) (1437240783541,1441442238574), powerIntervalFromScaled (468329198072349031/1000000000000000000:ℚ) (3274544327537,3280049916988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/25697472000:ℚ) (9681661371371,9683131985471), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10925689806200,10930253357284)⟩,⟨powerIntervalFromScaled (365758207352802381/1000000000000000000:ℚ) (2275901971019,2280976854146), powerIntervalFromScaled (575870792255449031/1000000000000000000:ℚ) (4438853698614,4444281939479)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7190919696014,7202061280642), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8125259613976,8133183024648)⟩,⟨powerIntervalFromScaled (728766372675757401/1000000000000000000:ℚ) (6277279942836,6281679890560), powerIntervalFromScaled (22954318292234279/25000000000000000:ℚ) (8819336144191,8821003642763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13107525759060,13124267175199)⟩,⟨powerIntervalFromScaled (229657957620657401/1000000000000000000:ℚ) (1147373582974,1151117775610), powerIntervalFromScaled (11177489650464279/25000000000000000:ℚ) (3058444615937,3063901618058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10925689806200,10930253357284), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12247743605705,12259462941251)⟩,⟨powerIntervalFromScaled (316138381015457401/1000000000000000000:ℚ) (1836412564499,1841101788750), powerIntervalFromScaled (13617393016769279/25000000000000000:ℚ) (4089764356682,4095270420837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8125259613976,8133183024648), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9120354681702,9124298113411)⟩,⟨powerIntervalFromScaled (361464559775878051/500000000000000000:ℚ) (6203423554215,6207882291439), powerIntervalFromScaled (231991309856773721/250000000000000000:ℚ) (8958111761377,8959595003642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13107525759060,13124267175199), powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767)⟩,⟨powerIntervalFromScaled (97696179158078051/500000000000000000:ℚ) (904544663117,907821225807), powerIntervalFromScaled (107434656229673721/250000000000000000:ℚ) (2885277523575,2890679070491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12247743605705,12259462941251), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13649809255636,13669857019456)⟩,⟨powerIntervalFromScaled (134186614473628051/500000000000000000:ℚ) (1443033940453,1447243570162), powerIntervalFromScaled (128929210063548721/250000000000000000:ℚ) (3773603552970,3779141474179)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9120354681702,9124298113411), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10175798474430,10176634993500)⟩,⟨powerIntervalFromScaled (360533657825555069/500000000000000000:ℚ) (6179925906077,6184403070886), powerIntervalFromScaled (235446506208068507/250000000000000000:ℚ) (9155152085278,9156368173227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15704507927962,15737979533872)⟩,⟨powerIntervalFromScaled (82466430806955069/500000000000000000:ℚ) (704875595294,707694438916), powerIntervalFromScaled (104079447634243507/250000000000000000:ℚ) (2753648145982,2758997119278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13649809255636,13669857019456), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15132379321805,15161977161677)⟩,⟨powerIntervalFromScaled (111266549416705069/500000000000000000:ℚ) (1095372635357,1099023834972), powerIntervalFromScaled (122210141859718507/250000000000000000:ℚ) (3487771406559,3493303878816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10175798474430,10176634993500), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11288058215972,11294511306415)⟩,⟨powerIntervalFromScaled (722864191783740637/1000000000000000000:ℚ) (6202603626204,6207063008698), powerIntervalFromScaled (959773338588755777/1000000000000000000:ℚ) (9413642090808,9414498065862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15704507927962,15737979533872), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379)⟩,⟨powerIntervalFromScaled (138360235187340637/1000000000000000000:ℚ) (544286971144,546676251433), powerIntervalFromScaled (406902393235555777/1000000000000000000:ℚ) (2662487203936,2667794240921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15132379321805,15161977161677), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16695925205051,16736341925958)⟩,⟨powerIntervalFromScaled (178681129829440637/1000000000000000000:ℚ) (793022700192,796052892332), powerIntervalFromScaled (464115253851255777/1000000000000000000:ℚ) (3231274707825,3236772334252)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11288058215972,11294511306415), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11867085300831,11876671480006)⟩,⟨powerIntervalFromScaled (394276114055207219/500000000000000000:ℚ) (7049618048538,7053327686563), powerIntervalFromScaled (182833492456580187/200000000000000000:ℚ) (8762775469110,8764517126494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17815566064051,17864161779582)⟩,⟨powerIntervalFromScaled (94901599076407219/500000000000000000:ℚ) (866723677237,869919147856), powerIntervalFromScaled (66669665771700187/200000000000000000:ℚ) (1985410444441,1990246484568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16695925205051,16736341925958), powerIntervalFromScaled (22311859659/17131648000:ℚ) (17508206064732,17554522297347)⟩,⟨powerIntervalFromScaled (110383573188157219/500000000000000000:ℚ) (1082603829818,1086231632581), powerIntervalFromScaled (74676152675000187/200000000000000000:ℚ) (2346047582924,2351171480494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11867085300831,11876671480006), powerIntervalFromScaled (950273073/856582400:ℚ) (12461435273857,12474376818278)⟩,⟨powerIntervalFromScaled (794635039850717743/1000000000000000000:ℚ) (7129794450993,7133424887175), powerIntervalFromScaled (462234474505286723/500000000000000000:ℚ) (8908484003421,8910033511574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17815566064051,17864161779582), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307)⟩,⟨powerIntervalFromScaled (181601716847817743/1000000000000000000:ℚ) (812172402768,815246495528), powerIntervalFromScaled (164810436344286723/500000000000000000:ℚ) (1952824209902,1957629625593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22311859659/17131648000:ℚ) (17508206064732,17554522297347), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18340898994718,18393448863553)⟩,⟨powerIntervalFromScaled (202727835323217743/1000000000000000000:ℚ) (954961215501,958342184067), powerIntervalFromScaled (180178436310236723/500000000000000000:ℚ) (2226611827548,2231650327210)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12461435273857,12474376818278), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13071150583684,13087673979670)⟩,⟨powerIntervalFromScaled (801775557629856061/1000000000000000000:ℚ) (7224282247592,7227817605790), powerIntervalFromScaled (29244774377160339/31250000000000000:ℚ) (9070109370387,9071441552092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19301273204361,19361235239101)⟩,⟨powerIntervalFromScaled (174419431686756061/1000000000000000000:ℚ) (765343850203,768309351492), powerIntervalFromScaled (10216253437804089/31250000000000000:ℚ) (1929321803835,1934104624451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18340898994718,18393448863553), powerIntervalFromScaled (69902006347/51394944000:ℚ) (19194057753738,19253180822947)⟩,⟨powerIntervalFromScaled (185224873302156061/1000000000000000000:ℚ) (836131241582,839259302699), powerIntervalFromScaled (5435725124734857/15625000000000000:ℚ) (2114143083547,2119092352184)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13071150583684,13087673979670), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (404990383880724017/500000000000000000:ℚ) (7333349763082,7336773064175), powerIntervalFromScaled (474132470815912769/500000000000000000:ℚ) (9247992629719,9249080623946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19301273204361,19361235239101), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (162626339782062769/500000000000000000:ℚ) (1914857208600,1919625908999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69902006347/51394944000:ℚ) (19194057753738,19253180822947), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (167987112313212769/500000000000000000:ℚ) (2008470122135,2013327346159)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T17Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T17Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (170129614062392783/250000000000000000:ℚ) (5675325935202,5680165527076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206689504095617783/250000000000000000:ℚ) (7557984007962,7561168874262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (170129614062392783/250000000000000000:ℚ) (5675325935202,5680165527076)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4361829938929,4378853597112)⟩,⟨powerIntervalFromScaled (107595759338826071/250000000000000000:ℚ) (2891647229418,2897051087735), powerIntervalFromScaled (121976853695559081/200000000000000000:ℚ) (4830021341354,4835313409805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005)⟩,⟨powerIntervalFromScaled (134941580241501071/250000000000000000:ℚ) (4035410838633,4040925079465), powerIntervalFromScaled (148149204237259081/200000000000000000:ℚ) (6429727909904,6434002394692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5402283105378,5417923205680)⟩,⟨powerIntervalFromScaled (81619019124626071/250000000000000000:ℚ) (1925466502398,1930245575518), powerIntervalFromScaled (106669390410559081/200000000000000000:ℚ) (3964978745144,3970501940780)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4361829938929,4378853597112), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4668190670217,4684916764646)⟩,⟨powerIntervalFromScaled (518225299213483611/1000000000000000000:ℚ) (3800647382705,3806184092341), powerIntervalFromScaled (14571173934801/24414062500000:ℚ) (4678702988123,4684053606265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061)⟩,⟨powerIntervalFromScaled (614068421271983611/1000000000000000000:ℚ) (4878867361881,4884138996950), powerIntervalFromScaled (4413979036082181/6250000000000000:ℚ) (5993774037329,5998392398242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5402283105378,5417923205680), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5859071657348,5873795404132)⟩,⟨powerIntervalFromScaled (399337435264883611/1000000000000000000:ℚ) (2589958862516,2595229185444), powerIntervalFromScaled (3079937298278431/6250000000000000:ℚ) (3529319990636,3534855378711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4668190670217,4684916764646), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405)⟩,⟨powerIntervalFromScaled (531718292958691117/1000000000000000000:ℚ) (3947172723102,3952697885816), powerIntervalFromScaled (602013414487234071/1000000000000000000:ℚ) (4738564693153,4743893016016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (612165483462791117/1000000000000000000:ℚ) (4856632836074,4861913863996), powerIntervalFromScaled (697915028969734071/1000000000000000000:ℚ) (5890124958157,5894818185968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5859071657348,5873795404132), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069)⟩,⟨powerIntervalFromScaled (396994084892291117/1000000000000000000:ℚ) (2567622795381,2572881199790), powerIntervalFromScaled (482925315774134071/1000000000000000000:ℚ) (3425837444613,3431364185014)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5148472082285,5164544035926)⟩,⟨powerIntervalFromScaled (137889114394027167/250000000000000000:ℚ) (4165800346540,4171293151755), powerIntervalFromScaled (292421081998334799/500000000000000000:ℚ) (4540997451048,4546394958951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098)⟩,⟨powerIntervalFromScaled (155901192664727167/250000000000000000:ℚ) (4990781924916,4996003982102), powerIntervalFromScaled (332686398751934799/500000000000000000:ℚ) (5490414787152,5495370600698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6581250857974,6594190010960)⟩,⟨powerIntervalFromScaled (102147965018177167/250000000000000000:ℚ) (2678772304848,2684087173561), powerIntervalFromScaled (224922564039134799/500000000000000000:ℚ) (3086124931839,3091589407931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5148472082285,5164544035926), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5314118801566,5329915383467)⟩,⟨powerIntervalFromScaled (549732941661882431/1000000000000000000:ℚ) (4145546953089,4151043495633), powerIntervalFromScaled (580950741591291743/1000000000000000000:ℚ) (4496600124550,4502011419980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848)⟩,⟨powerIntervalFromScaled (612912544423782431/1000000000000000000:ℚ) (4865357850676,4870635210978), powerIntervalFromScaled (653088709093391743/1000000000000000000:ℚ) (5341889496252,5346931893525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6581250857974,6594190010960), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6831889936199,6844120772847)⟩,⟨powerIntervalFromScaled (398312402723882431/1000000000000000000:ℚ) (2580180950759,2585446092035), powerIntervalFromScaled (437672864022391743/1000000000000000000:ℚ) (2964016208370,2969444855513)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5314118801566,5329915383467), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5653773993313,5668931041158)⟩,⟨powerIntervalFromScaled (105673297374206319/200000000000000000:ℚ) (3910608590943,3916137413492), powerIntervalFromScaled (582831656973574469/1000000000000000000:ℚ) (4518042073595,4523446792190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848), powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787)⟩,⟨powerIntervalFromScaled (114478357881626319/200000000000000000:ℚ) (4399444337215,4404883494666), powerIntervalFromScaled (646102710398474469/1000000000000000000:ℚ) (5258007098122,5263095661760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6831889936199,6844120772847), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7348105406688,7358743447938)⟩,⟨powerIntervalFromScaled (71877049238606319/200000000000000000:ℚ) (2217781976861,2222813786280), powerIntervalFromScaled (431054543510274469/1000000000000000000:ℚ) (2898289531677,2903695777817)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5653773993313,5668931041158), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6004613257014,6019009337901)⟩,⟨powerIntervalFromScaled (512060064571698363/1000000000000000000:ℚ) (3734290731765,3739829893538), powerIntervalFromScaled (17476270328207331/31250000000000000:ℚ) (4251493607552,4256968969002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5774402937850,5789309538418)⟩,⟨powerIntervalFromScaled (535030044519998363/1000000000000000000:ℚ) (3983406850630,3988927883779), powerIntervalFromScaled (9427297763783353/15625000000000000:ℚ) (4754021704749,4759344085342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7348105406688,7358743447938), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7884310923753,7893114810369)⟩,⟨powerIntervalFromScaled (324649517324898363/1000000000000000000:ℚ) (1909633507261,1914397067943), powerIntervalFromScaled (1522685582676307/3906250000000000:ℚ) (2499510772383,2504731015130)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6004613257014,6019009337901), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (486512899131972409/1000000000000000000:ℚ) (3463357785819,3468888197913), powerIntervalFromScaled (263614337149412769/500000000000000000:ℚ) (3898221257326,3903751203355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5774402937850,5789309538418), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (486512899131972409/1000000000000000000:ℚ) (3463357785819,3468888197913), powerIntervalFromScaled (275124853107612769/500000000000000000:ℚ) (4151283331389,4156778830488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7884310923753,7893114810369), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (279800346400672409/1000000000000000000:ℚ) (1534361207834,1538695166457), powerIntervalFromScaled (169629453812462769/500000000000000000:ℚ) (2037434895901,2042318164115)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7124642354459,7135991458688)⟩,⟨powerIntervalFromScaled (32350847979/78125000000:ℚ) (2731997978470,2737337409241), powerIntervalFromScaled (504751224781001637/1000000000000000000:ℚ) (3656112431061,3661652202728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7643697299756,7653346058213)⟩,⟨powerIntervalFromScaled (3623553941787/10000000000000:ℚ) (2244809104683,2249861226064), powerIntervalFromScaled (504751224781001637/1000000000000000000:ℚ) (3656112431061,3661652202728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9613717167599,9615495379673)⟩,⟨powerIntervalFromScaled (1661404620327/10000000000000:ℚ) (712484035164,715321749091), powerIntervalFromScaled (297359739940701637/1000000000000000000:ℚ) (1678148390931,1682661667605)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7124642354459,7135991458688), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002)⟩,⟨powerIntervalFromScaled (347473949869625531/1000000000000000000:ℚ) (2110455227013,2115401419740), powerIntervalFromScaled (118726225846347833/250000000000000000:ℚ) (3342432322285,3347948675430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7643697299756,7653346058213), powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407)⟩,⟨powerIntervalFromScaled (236195135229125531/1000000000000000000:ℚ) (1195760043638,1199587570376), powerIntervalFromScaled (105749852213922833/250000000000000000:ℚ) (2818934147081,2824310352476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9613717167599,9615495379673), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036)⟩,⟨powerIntervalFromScaled (54324218966225531/1000000000000000000:ℚ) (137496710332,138386498760), powerIntervalFromScaled (56499355517847833/250000000000000000:ℚ) (1120560521803,1124257218875)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8346753796060,8353838312130)⟩,⟨powerIntervalFromScaled (351163687278065929/1000000000000000000:ℚ) (2143518996189,2148492421691), powerIntervalFromScaled (430671496940108883/1000000000000000000:ℚ) (2894499971497,2899904858150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9792945221665,9793907223115)⟩,⟨powerIntervalFromScaled (207156796179565929/1000000000000000000:ℚ) (985822671529,989265555499), powerIntervalFromScaled (318954266581908883/1000000000000000000:ℚ) (1860535864856,1865250057254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11518314927778,11525997448941)⟩,⟨powerIntervalFromScaled (33947773596965929/1000000000000000000:ℚ) (68833167987,69350778839), powerIntervalFromScaled (137081768214208883/1000000000000000000:ℚ) (536901539824,539269486051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8346753796060,8353838312130), powerIntervalFromScaled (355453673/377904000:ℚ) (8776982494687,8782359627716)⟩,⟨powerIntervalFromScaled (2150785993537819/6250000000000000:ℚ) (2080595003538,2085515931989), powerIntervalFromScaled (433987644715916389/1000000000000000000:ℚ) (2927359924542,2932776352212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9792945221665,9793907223115), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308)⟩,⟨powerIntervalFromScaled (1032058304417819/6250000000000000:ℚ) (706111644617,708933562258), powerIntervalFromScaled (289368502155416389/1000000000000000000:ℚ) (1612199677685,1616633114553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11518314927778,11525997448941), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12193010294538,12204419416127)⟩,⟨powerIntervalFromScaled (749914111309/390625000000000:ℚ) (1004075442,1018081881), powerIntervalFromScaled (116831531544116389/1000000000000000000:ℚ) (424355577014,426378055342)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8776982494687,8782359627716), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9218699573048,9222221144278)⟩,⟨powerIntervalFromScaled (69012992820500919/200000000000000000:ℚ) (2088957364087,2093885432471), powerIntervalFromScaled (44545414327570909/100000000000000000:ℚ) (3041893758785,3047346112083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104)⟩,⟨powerIntervalFromScaled (25788721583980919/200000000000000000:ℚ) (490655973393,492886757700), powerIntervalFromScaled (26619620675610909/100000000000000000:ℚ) (1425839578389,1430024842373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12193010294538,12204419416127), powerIntervalFromScaled (567930197/503872000:ℚ) (12888027055068,12903460195738)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10385136329060909/100000000000000000:ℚ) (356825344335,358619493742)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9218699573048,9222221144278), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9443877057231,9446414320094)⟩,⟨powerIntervalFromScaled (376901775573881447/1000000000000000000:ℚ) (2378678882980,2383824499621), powerIntervalFromScaled (27004268806057853/62500000000000000:ℚ) (2908326511018,2913736321869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11791763739192,11800934632715)⟩,⟨powerIntervalFromScaled (141449744311781447/1000000000000000000:ℚ) (562267280108,564707871300), powerIntervalFromScaled (13517941532751603/62500000000000000:ℚ) (1050426597289,1053994427189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12888027055068,12903460195738), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13243175975067,13260734644888)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4070972043432853/62500000000000000:ℚ) (179596694722,180686286822)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9443877057231,9446414320094), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (24055316104172401/62500000000000000:ℚ) (2453197367424,2458390070180), powerIntervalFromScaled (110680974302598929/250000000000000000:ℚ) (3014494889935,3019939249128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11791763739192,11800934632715), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (8099273730516151/62500000000000000:ℚ) (494271016248,496512751935), powerIntervalFromScaled (51983807253573929/250000000000000000:ℚ) (991279294717,994732973097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13243175975067,13260734644888), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15698501356698929/250000000000000000:ℚ) (170176059312,171222379072)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902891147371,9903344847028)⟩,⟨powerIntervalFromScaled (98746290581082217/250000000000000000:ℚ) (2548523821932,2553771803213), powerIntervalFromScaled (455497048887998897/1000000000000000000:ℚ) (3143358058810,3148836807059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12645900679350,12659911265336)⟩,⟨powerIntervalFromScaled (29832130123382217/250000000000000000:ℚ) (437770269279,439836083218), powerIntervalFromScaled (201202192463298897/1000000000000000000:ℚ) (944403464275,947762908666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13968794136414,13990834810119)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (62348092059798897/1000000000000000000:ℚ) (168400559563,169438636812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902891147371,9903344847028), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136089820224,10136736122292)⟩,⟨powerIntervalFromScaled (101789332251596111/250000000000000000:ℚ) (2664942540081,2670250767449), powerIntervalFromScaled (7350076761376671/15625000000000000:ℚ) (3295925888682,3301435094654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12645900679350,12659911265336), powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510)⟩,⟨powerIntervalFromScaled (27672177946146111/250000000000000000:ℚ) (391930154642,393845198476), powerIntervalFromScaled (6128248735318967/31250000000000000:ℚ) (909396994903,912683786748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13968794136414,13990834810119), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14339278813202,14363677501414)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1994206681993967/31250000000000000:ℚ) (174262216190,175327399456)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136089820224,10136736122292), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10371692953129,10373478562981)⟩,⟨powerIntervalFromScaled (421435686783102381/1000000000000000000:ℚ) (2803611125718,2808981145966), powerIntervalFromScaled (3047052446226137/6250000000000000:ℚ) (3474001961101,3479533303148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13531652448077,13550970944682)⟩,⟨powerIntervalFromScaled (103686448613002381/1000000000000000000:ℚ) (355991742226,357782959411), powerIntervalFromScaled (1204097932127387/6250000000000000:ℚ) (885961224131,889198246368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14339278813202,14363677501414), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14714890703933,14741726429277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (420059325614887/6250000000000000:ℚ) (188075335932,189203233406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10371692953129,10373478562981), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10610157965658,10613122554993)⟩,⟨powerIntervalFromScaled (437883413669254883/1000000000000000000:ℚ) (2966114923393,2971544249415), powerIntervalFromScaled (506867634079649031/1000000000000000000:ℚ) (3678695840294,3684235691801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13531652448077,13550970944682), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694)⟩,⟨powerIntervalFromScaled (98338290799154883/1000000000000000000:ℚ) (329300077408,330995808299), powerIntervalFromScaled (190871684584849031/1000000000000000000:ℚ) (873913870105,877124945587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14714890703933,14741726429277), powerIntervalFromScaled (1040238779/856582400:ℚ) (15095637318594,15124989855425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72547858999249031/1000000000000000000:ℚ) (210466691440,211693036391)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10610157965658,10613122554993), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10851488542603,10855672145738)⟩,⟨powerIntervalFromScaled (456517460566757401/1000000000000000000:ℚ) (3153726936459,3159208101723), powerIntervalFromScaled (264196034888765531/500000000000000000:ℚ) (3910887256095,3916416052691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393)⟩,⟨powerIntervalFromScaled (94659959701257401/1000000000000000000:ℚ) (311333531472,312963164032), powerIntervalFromScaled (95382835080815531/500000000000000000:ℚ) (873199614078,876409143415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15095637318594,15124989855425), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15481526087476,15513475954886)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39922067241965531/500000000000000000:ℚ) (242344473314,243704838900)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10851488542603,10855672145738), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11095688334334,11101131345244)⟩,⟨powerIntervalFromScaled (477354004167389217/1000000000000000000:ℚ) (3367830864127,3373350708526), powerIntervalFromScaled (13802896175761779/25000000000000000:ℚ) (4172019701405,4177511329209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094)⟩,⟨powerIntervalFromScaled (92666420582389217/1000000000000000000:ℚ) (301732177867,303325850824), powerIntervalFromScaled (4808766423166779/25000000000000000:ℚ) (883897713810,887130309429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15481526087476,15513475954886), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15872564362955,15907192817939)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2227802313579279/25000000000000000:ℚ) (284854928030,286384263255)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11095688334334,11101131345244), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11342760957476,11349504126889)⟩,⟨powerIntervalFromScaled (250204259101978051/500000000000000000:ℚ) (3609912865890,3615451818860), powerIntervalFromScaled (289026260662475337/500000000000000000:ℚ) (4463625235657,4469046344984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773)⟩,⟨powerIntervalFromScaled (46185976657778051/500000000000000000:ℚ) (300322145094,301910498592), powerIntervalFromScaled (97819549768125337/500000000000000000:ℚ) (906226222388,909506334391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15872564362955,15907192817939), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16268759421224,16306148451976)⟩,⟨powerIntervalFromScaled (2372042847628051/500000000000000000:ℚ) (3801876945,3847196079), powerIntervalFromScaled (50182459231425337/500000000000000000:ℚ) (339336064844,341068067941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11342760957476,11349504126889), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11592709995571,11600794428116)⟩,⟨powerIntervalFromScaled (525695835130530871/1000000000000000000:ℚ) (3881553209545,3887084573799), powerIntervalFromScaled (151553776269273721/250000000000000000:ℚ) (4787317190729,4792626514782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979)⟩,⟨powerIntervalFromScaled (93790213544230871/1000000000000000000:ℚ) (307132778316,308746733805), powerIntervalFromScaled (50160731431573721/250000000000000000:ℚ) (940542661280,943894190285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16268759421224,16306148451976), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306)⟩,⟨powerIntervalFromScaled (14740199611530871/1000000000000000000:ℚ) (20164611427,20353813443), powerIntervalFromScaled (28403814675573721/250000000000000000:ℚ) (407275154612,409241525954)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11592709995571,11600794428116), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11845538999717,11855006151121)⟩,⟨powerIntervalFromScaled (276615099944505069/500000000000000000:ℚ) (4184418060581,4189907299600), powerIntervalFromScaled (636616111456393339/1000000000000000000:ℚ) (5144783118559,5149930799462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516)⟩,⟨powerIntervalFromScaled (48467142974755069/500000000000000000:ℚ) (322404225171,324074766058), powerIntervalFromScaled (207373579655293339/1000000000000000000:ℚ) (987341300494,990787193211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17076648619896,17119807658903)⟩,⟨powerIntervalFromScaled (13375024555405069/500000000000000000:ℚ) (48472626992,48862908906), powerIntervalFromScaled (128875264618493339/1000000000000000000:ℚ) (490273291721,492502914388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11845538999717,11855006151121), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12101251489188,12112143163528)⟩,⟨powerIntervalFromScaled (583025317070286437/1000000000000000000:ℚ) (4520251604327,4525655636486), powerIntervalFromScaled (167316898257693507/250000000000000000:ℚ) (5537778097393,5542705021637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516), powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868)⟩,⟨powerIntervalFromScaled (101816730936286437/1000000000000000000:ℚ) (346584641429,348342562847), powerIntervalFromScaled (53960515022143507/250000000000000000:ℚ) (1047247474033,1050809298661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17076648619896,17119807658903), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17488356946473,17534526848088)⟩,⟨powerIntervalFromScaled (40786948614286437/1000000000000000000:ℚ) (90179265741,90820472780), powerIntervalFromScaled (36539157753218507/250000000000000000:ℚ) (590017641481,592535731068)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12101251489188,12112143163528), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12359850952038,12372209299037)⟩,⟨powerIntervalFromScaled (615094392521540637/1000000000000000000:ℚ) (4890868632295,4896135134115), powerIntervalFromScaled (176045294005841903/250000000000000000:ℚ) (5968118472951,5972755617982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422)⟩,⟨powerIntervalFromScaled (108449625783040637/1000000000000000000:ℚ) (380318063408,382193664799), powerIntervalFromScaled (56514738553866903/250000000000000000:ℚ) (1121009557120,1124707057493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17488356946473,17534526848088), powerIntervalFromScaled (67647347827/51394944000:ℚ) (17905250431251,17954516044167)⟩,⟨powerIntervalFromScaled (56863718008540637/1000000000000000000:ℚ) (147059603387,147996302048), powerIntervalFromScaled (41367657573716903/250000000000000000:ℚ) (708260552393,711087806539)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12359850952038,12372209299037), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12621340845689,12635208358063)⟩,⟨powerIntervalFromScaled (129890034048859753/200000000000000000:ℚ) (5298147672931,5303214393546), powerIntervalFromScaled (741368090827955777/1000000000000000000:ℚ) (6437676077290,6441943870642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464)⟩,⟨powerIntervalFromScaled (23368920220839753/200000000000000000:ℚ) (424425442230,426448147895), powerIntervalFromScaled (238034467742755777/1000000000000000000:ℚ) (1209489327713,1213339957042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (17905250431251,17954516044167), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18327335993421,18379782866011)⟩,⟨powerIntervalFromScaled (14998543889899753/200000000000000000:ℚ) (220987513807,222258846940), powerIntervalFromScaled (186828142906655777/1000000000000000000:ℚ) (846804199193,849955966482)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12621340845689,12635208358063), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12885724597495,12901144108343)⟩,⟨powerIntervalFromScaled (343052482638357219/500000000000000000:ℚ) (5744024706032,5748818794551), powerIntervalFromScaled (156167839862240187/200000000000000000:ℚ) (6948372941707,6952180633746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18438770520395,18492065027986)⟩,⟨powerIntervalFromScaled (63506436656207219/500000000000000000:ℚ) (479881945697,482079851636), powerIntervalFromScaled (50355690358820187/200000000000000000:ℚ) (1313651430248,1317669867014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18327335993421,18379782866011), powerIntervalFromScaled (23047498903/17131648000:ℚ) (18754620485204,18810334859584)⟩,⟨powerIntervalFromScaled (47592945076307219/500000000000000000:ℚ) (313882560580,315521664223), powerIntervalFromScaled (42047936907600187/200000000000000000:ℚ) (1007489425045,1010974904510)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12885724597495,12901144108343), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13153005605300,13170020285540)⟩,⟨powerIntervalFromScaled (725070693124517743/1000000000000000000:ℚ) (6230487468694,6234924815754), powerIntervalFromScaled (411302509672086723/500000000000000000:ℚ) (7502176500285,7505421551351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18438770520395,18492065027986), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299)⟩,⟨powerIntervalFromScaled (138965273648617743/1000000000000000000:ℚ) (547793405376,550192761518), powerIntervalFromScaled (133650213527086723/500000000000000000:ℚ) (1434552576723,1438750226506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (18754620485204,18810334859584), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19187110693226,19246179499430)⟩,⟨powerIntervalFromScaled (117454771735517743/1000000000000000000:ℚ) (427691296935,429724610197), powerIntervalFromScaled (117857715286636723/500000000000000000:ℚ) (1192187664015,1196009140580)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13153005605300,13170020285540), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13423187237973,13441840593823)⟩,⟨powerIntervalFromScaled (766358896214556061/1000000000000000000:ℚ) (6759570338328,6763554932738), powerIntervalFromScaled (6770904272850241/7812500000000000:ℚ) (8101095266592,8103662749038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19516650898274,19578306813469)⟩,⟨powerIntervalFromScaled (152712274249956061/1000000000000000000:ℚ) (629374038671,631998681913), powerIntervalFromScaled (4447025086259857/15625000000000000:ℚ) (1573330991137,1577715478841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19187110693226,19246179499430), powerIntervalFromScaled (4155155623/3023232000:ℚ) (19624813339842,19687324190107)⟩,⟨powerIntervalFromScaled (141810536586156061/1000000000000000000:ℚ) (564379201124,566825761676), powerIntervalFromScaled (4113519345816107/15625000000000000:ℚ) (1402795080589,1406947198069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13423187237973,13441840593823), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (404990383880724017/500000000000000000:ℚ) (7333349763082,7336773064175), powerIntervalFromScaled (456530638101462769/500000000000000000:ℚ) (8747174956830,8748936972247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19516650898274,19578306813469), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (151857455086412769/500000000000000000:ℚ) (1731196459113,1735771116234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4155155623/3023232000:ℚ) (19624813339842,19687324190107), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (84132005823124017/500000000000000000:ℚ) (725926693915,728797449303), powerIntervalFromScaled (146449333008012769/500000000000000000:ℚ) (1641228290783,1645697361851)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T17Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T17Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T17Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T17Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T17Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T17Pack4Fast.wy smallRowParametersB2T17Pack4Fast.wz smallRowParametersB2T17Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T18Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9012184273129/8000000000000:ℚ),(7458672273129/8000000000000:ℚ),(-651913/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (85987307/1606092000:ℚ) (19590890099,20172862535)⟩,⟨powerIntervalFromScaled (979544504837231/500000000000000000:ℚ) (1034477926,1048861387), powerIntervalFromScaled (265272005632517783/250000000000000000:ℚ) (10910415176404,10911847928553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (228501419646642783/250000000000000000:ℚ) (8760493281816,8762237919970)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (19590890099,20172862535), powerIntervalFromScaled (477677323/3212184000:ℚ) (172612350634,175933492766)⟩,⟨powerIntervalFromScaled (212668761947476071/250000000000000000:ℚ) (7881944295281,7884767699247), powerIntervalFromScaled (1070849767762434071/1000000000000000000:ℚ) (11058229808614,11059906265677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293), powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619)⟩,⟨powerIntervalFromScaled (174262671551151071/250000000000000000:ℚ) (5879392485456,5884093309575), powerIntervalFromScaled (997241392594934071/1000000000000000000:ℚ) (9959428053621,9959488980635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (245577959354,249889025005), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842)⟩,⟨powerIntervalFromScaled (185331384770576071/250000000000000000:ℚ) (6437132294490,6441400546115), powerIntervalFromScaled (1044274685573534071/1000000000000000000:ℚ) (10657319023684,10658341533497)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (172612350634,175933492766), powerIntervalFromScaled (853453743/4282912000:ℚ) (321965235808,327200962800)⟩,⟨powerIntervalFromScaled (258822691222177167/250000000000000000:ℚ) (10522861664255,10523669909599), powerIntervalFromScaled (1078536714756391743/1000000000000000000:ℚ) (11175073685065,11176944897612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2013615920596,2028823896710)⟩,⟨powerIntervalFromScaled (216282117874427167/250000000000000000:ℚ) (8079819241352,8082411964105), powerIntervalFromScaled (925999645076291743/1000000000000000000:ℚ) (8930200446209,8931721008283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1257129474430,1269428579842), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374)⟩,⟨powerIntervalFromScaled (225582416232827167/250000000000000000:ℚ) (8596290851363,8598247595307), powerIntervalFromScaled (970085002376791743/1000000000000000000:ℚ) (9562864308054,9563507520622)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406)⟩ ![
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (321965235808,327200962800), powerIntervalFromScaled (1154074879/5139494400:ℚ) (415238819682,421487609327)⟩,⟨powerIntervalFromScaled (210622166010826319/200000000000000000:ℚ) (10790095532571,10791332141289), powerIntervalFromScaled (536932488613279961/500000000000000000:ℚ) (11104015112652,11105767663726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2013615920596,2028823896710), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2182168200572,2197819558805)⟩,⟨powerIntervalFromScaled (175095527021266319/200000000000000000:ℚ) (8222467357362,8224889253425), powerIntervalFromScaled (452349954373879961/500000000000000000:ℚ) (8629543517484,8631457685581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1642822143572,1656811962374), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1856279444131,1871013644889)⟩,⟨powerIntervalFromScaled (181631645299586319/200000000000000000:ℚ) (8678134760234,8679986367288), powerIntervalFromScaled (470889643225079961/500000000000000000:ℚ) (9155055683075,9156271903300)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (415238819682,421487609327), powerIntervalFromScaled (1605006583/6424368000:ℚ) (521178928492,528457887794)⟩,⟨powerIntervalFromScaled (526405236523360393/500000000000000000:ℚ) (10785573594244,10786802870707), powerIntervalFromScaled (1072719655161974469/1000000000000000000:ℚ) (11086616526332,11088340127764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2182168200572,2197819558805), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2357925134485,2373973574467)⟩,⟨powerIntervalFromScaled (434129452189710393/500000000000000000:ℚ) (8122883245395,8125424793153), powerIntervalFromScaled (896026717072974469/1000000000000000000:ℚ) (8508065913681,8510134679700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1856279444131,1871013644889), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146)⟩,⟨powerIntervalFromScaled (447877300355760393/500000000000000000:ℚ) (8504263563024,8506337126209), powerIntervalFromScaled (928615592717074469/1000000000000000000:ℚ) (8967352881453,8968823738735)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (521178928492,528457887794), powerIntervalFromScaled (3859665103/12848736000:ℚ) (771752478802,781090113608)⟩,⟨powerIntervalFromScaled (1035851987000998363/1000000000000000000:ℚ) (10531245181944,10532066711376), powerIntervalFromScaled (8378907476443239/7812500000000000:ℚ) (11083283125200,11085001184862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2357925134485,2373973574467), powerIntervalFromScaled (232871063/428291200:ℚ) (2731188515978,2747880953972)⟩,⟨powerIntervalFromScaled (839172902964598363/1000000000000000000:ℚ) (7725601905944,7728602301386), powerIntervalFromScaled (27775798012044831/31250000000000000:ℚ) (8407625802788,8409820426435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2083616736345,2099016611146), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2580319911692,2596782942470)⟩,⟨powerIntervalFromScaled (854282704114798363/1000000000000000000:ℚ) (7931187624674,7933954311756), powerIntervalFromScaled (28633011756232331/31250000000000000:ℚ) (8792259651967,8793962719771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (771752478802,781090113608), powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936)⟩,⟨powerIntervalFromScaled (1015906439465572409/1000000000000000000:ℚ) (10234612846604,10234970535255), powerIntervalFromScaled (525257376060012769/500000000000000000:ℚ) (10751031041269,10752204402012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2731188515978,2747880953972), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (809453157478672409/1000000000000000000:ℚ) (7326320772794,7329751369445), powerIntervalFromScaled (427285574201212769/500000000000000000:ℚ) (7935129036967,7937891164556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2580319911692,2596782942470), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (809453157478672409/1000000000000000000:ℚ) (7326320772794,7329751369445), powerIntervalFromScaled (434829004415512769/500000000000000000:ℚ) (8142153826448,8144672362823)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1843329181272,1858021658129)⟩,⟨powerIntervalFromScaled (9418878341871/10000000000000:ℚ) (9156608653438,9157822742622), powerIntervalFromScaled (1033925236002101637/1000000000000000000:ℚ) (10502472349582,10503248329168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (698613189/1070728000:ℚ) (4027242039631,4044475002551)⟩,⟨powerIntervalFromScaled (7232424997449/10000000000000:ℚ) (6207381504991,6211837125085), powerIntervalFromScaled (828052290977701637/1000000000000000000:ℚ) (7575403399827,7578569353389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (51477517/75580800:ℚ) (4412949994332,4429930830768)⟩,⟨powerIntervalFromScaled (427935573077/625000000000:ℚ) (5726684601709,5731490292788), powerIntervalFromScaled (828052290977701637/1000000000000000000:ℚ) (7575403399827,7578569353389)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1843329181272,1858021658129), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2833606564780,2850432268469)⟩,⟨powerIntervalFromScaled (856093236022925531/1000000000000000000:ℚ) (7955937811004,7958675817911), powerIntervalFromScaled (250759055176022833/250000000000000000:ℚ) (10044648546893,10044715983486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4027242039631,4044475002551), powerIntervalFromScaled (232871063/321218400:ℚ) (5040471768777,5056709857641)⟩,⟨powerIntervalFromScaled (635465477105725531/1000000000000000000:ℚ) (5131103931601,5136258502658), powerIntervalFromScaled (196161233717047833/250000000000000000:ℚ) (6998270278233,7002029920792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4412949994332,4429930830768), powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679)⟩,⟨powerIntervalFromScaled (547046623201925531/1000000000000000000:ℚ) (4115768299193,4121270066188), powerIntervalFromScaled (186518534849522833/250000000000000000:ℚ) (6497906976922,6502123584612)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2833606564780,2850432268469), powerIntervalFromScaled (310303069/513949440:ℚ) (3413845677988,3431114635423)⟩,⟨powerIntervalFromScaled (843436054948765929/1000000000000000000:ℚ) (7783431480813,7786366957898), powerIntervalFromScaled (940108669222808883/1000000000000000000:ℚ) (9131165154796,9132414108525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5040471768777,5056709857641), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5592479407991,5607759109918)⟩,⟨powerIntervalFromScaled (625771607499265929/1000000000000000000:ℚ) (5016324204325,5021534414203), powerIntervalFromScaled (719422148823108883/1000000000000000000:ℚ) (6159186215089,6163679533014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5926323979197,5940898396679), powerIntervalFromScaled (10700133701/12848736000:ℚ) (6772146441639,6784550083707)⟩,⟨powerIntervalFromScaled (508092510120365929/1000000000000000000:ℚ) (3691786379666,3697326181860), powerIntervalFromScaled (630836927781108883/1000000000000000000:ℚ) (5076196033332,5081377707867)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3413845677988,3431114635423), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4051706018584,4068927971441)⟩,⟨powerIntervalFromScaled (2548340389354847/3125000000000000:ℚ) (7406592670788,7409939350534), powerIntervalFromScaled (927278456523116389/1000000000000000000:ℚ) (8948356314823,8949852615829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5592479407991,5607759109918), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6175009158075,6189000646603)⟩,⟨powerIntervalFromScaled (942908839183361/1562500000000000:ℚ) (4755350681875,4760672548027), powerIntervalFromScaled (709415083522816389/1000000000000000000:ℚ) (6033515416220,6038104354125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/12848736000:ℚ) (6772146441639,6784550083707), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7678052007326,7687582278291)⟩,⟨powerIntervalFromScaled (708755459232111/1562500000000000:ℚ) (3124145791851,3129619925476), powerIntervalFromScaled (591448380158016389/1000000000000000000:ℚ) (4616687235737,4622059736199)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4051706018584,4068927971441), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4747793740860,4764426825359)⟩,⟨powerIntervalFromScaled (158168879198880919/200000000000000000:ℚ) (7079796556513,7083476542896), powerIntervalFromScaled (91798179088600909/100000000000000000:ℚ) (8816637114378,8818308164163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6175009158075,6189000646603), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6788246222235,6800603538352)⟩,⟨powerIntervalFromScaled (117445344939020919/200000000000000000:ℚ) (4568271952721,4573660666374), powerIntervalFromScaled (70565147693690909/100000000000000000:ℚ) (5986466599148,5991090327164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7678052007326,7687582278291), powerIntervalFromScaled (159992501/171316480:ℚ) (8644503068083,8650416690437)⟩,⟨powerIntervalFromScaled (80449081897320919/200000000000000000:ℚ) (2617762807158,2623047561349), powerIntervalFromScaled (55534719201180909/100000000000000000:ℚ) (4208004298462,4213488840692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4747793740860,4764426825359), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5502675462155,5518129172799)⟩,⟨powerIntervalFromScaled (769730290303381447/1000000000000000000:ℚ) (6803379522475,6807323767366), powerIntervalFromScaled (228083057211873929/250000000000000000:ℚ) (8736898094078,8738673497542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6788246222235,6800603538352), powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016)⟩,⟨powerIntervalFromScaled (577270185681681447/1000000000000000000:ℚ) (4454737449564,4460161141466), powerIntervalFromScaled (177071745177498929/250000000000000000:ℚ) (6019400624697,6024000057865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8644503068083,8650416690437), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (354197779806381447/1000000000000000000:ℚ) (2170830652517,2175825993307), powerIntervalFromScaled (130665324031298929/250000000000000000:ℚ) (3848623325498,3854157174638)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5502675462155,5518129172799), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6316883425841,6330521216004)⟩,⟨powerIntervalFromScaled (188066881356682217/250000000000000000:ℚ) (6577447163165,6581594890789), powerIntervalFromScaled (14225413769526671/15625000000000000:ℚ) (8710052422262,8711862712806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016), powerIntervalFromScaled (232871063/256974720:ℚ) (8107547734820,8115537018705)⟩,⟨powerIntervalFromScaled (143441486289157217/250000000000000000:ℚ) (4414997003447,4420431915905), powerIntervalFromScaled (11210268218789171/15625000000000000:ℚ) (6134444088119,6138956539071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10757077313202,10760780962858)⟩,⟨powerIntervalFromScaled (77310387685332217/250000000000000000:ℚ) (1777756586790,1782383096675), powerIntervalFromScaled (15421877377812717/31250000000000000:ℚ) (3536807201699,3542343036690)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6316883425841,6330521216004), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7190919696014,7202061280642)⟩,⟨powerIntervalFromScaled (738577415017002381/1000000000000000000:ℚ) (6402044310037,6406341985757), powerIntervalFromScaled (912348586808449031/1000000000000000000:ℚ) (8737128638166,8738903741491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8107547734820,8115537018705), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8813948874672,8819174633920)⟩,⟨powerIntervalFromScaled (576866079689202381/1000000000000000000:ℚ) (4450148795779,4455573810594), powerIntervalFromScaled (733282155910549031/1000000000000000000:ℚ) (6334608172558,6338961585674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10757077313202,10760780962858), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758)⟩,⟨powerIntervalFromScaled (267640676005402381/1000000000000000000:ℚ) (1437240783541,1441442238574), powerIntervalFromScaled (468329198072349031/1000000000000000000:ℚ) (3274544327537,3280049916988)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7190919696014,7202061280642), powerIntervalFromScaled (7553774919/8565824000:ℚ) (7650522951867,7660148226431)⟩,⟨powerIntervalFromScaled (776069852497457401/1000000000000000000:ℚ) (6886003422471,6889870416366), powerIntervalFromScaled (435157948370965531/500000000000000000:ℚ) (8151220310666,8153727996850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8813948874672,8819174633920), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9178907797272,9182600653106)⟩,⟨powerIntervalFromScaled (623824609829957401/1000000000000000000:ℚ) (4993371443789,4998592308814), powerIntervalFromScaled (354006489438065531/500000000000000000:ℚ) (6015973920916,6020575894557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11901651152722,11911428670758), powerIntervalFromScaled (1679202277/1511616000:ℚ) (12496904551280,12510050652442)⟩,⟨powerIntervalFromScaled (291079609896357401/1000000000000000000:ℚ) (1626249417908,1630700199061), powerIntervalFromScaled (199621375535565531/500000000000000000:ℚ) (2589055161496,2594325007856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/8565824000:ℚ) (7650522951867,7660148226431), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8125259613976,8133183024648)⟩,⟨powerIntervalFromScaled (774148836226989217/1000000000000000000:ℚ) (6860932952718,6864823545121), powerIntervalFromScaled (21805310152601779/25000000000000000:ℚ) (8177374574327,8179850875889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9178907797272,9182600653106), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9551731667913,9553788544375)⟩,⟨powerIntervalFromScaled (632088284254289217/1000000000000000000:ℚ) (5091022037479,5096196481279), powerIntervalFromScaled (17984348039089279/25000000000000000:ℚ) (6158578578410,6163072368011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679202277/1511616000:ℚ) (12496904551280,12510050652442), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13107525759060,13124267175199)⟩,⟨powerIntervalFromScaled (275040421171889217/1000000000000000000:ℚ) (1496101032566,1500383931459), powerIntervalFromScaled (9689356154069279/25000000000000000:ℚ) (2478464479938,2483672369253)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8125259613976,8133183024648), powerIntervalFromScaled (1409448743/1511616000:ℚ) (8615185397321,8621216466809)⟩,⟨powerIntervalFromScaled (386618642105978051/500000000000000000:ℚ) (6849046883666,6852948616177), powerIntervalFromScaled (437547696680375337/500000000000000000:ℚ) (8217184495874,8219612785094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9551731667913,9553788544375), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932439622450,9932755738477)⟩,⟨powerIntervalFromScaled (321041678522578051/500000000000000000:ℚ) (5209939086055,5215053199841), powerIntervalFromScaled (366224093983525337/500000000000000000:ℚ) (6324008310849,6328370387104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13107525759060,13124267175199), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13733556333164,13754123928542)⟩,⟨powerIntervalFromScaled (129973269019328051/500000000000000000:ℚ) (1376847824008,1380961936450), powerIntervalFromScaled (188434389426175337/500000000000000000:ℚ) (2378372412823,2383517828630)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409448743/1511616000:ℚ) (8615185397321,8621216466809), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9120354681702,9124298113411)⟩,⟨powerIntervalFromScaled (773345466601030871/1000000000000000000:ℚ) (6850457168980,6854357581335), powerIntervalFromScaled (219743165273148721/250000000000000000:ℚ) (8270821609568,8273184752186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932439622450,9932755738477), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10319519384348,10321050490853)⟩,⟨powerIntervalFromScaled (653670228856830871/1000000000000000000:ℚ) (5348891093351,5353929547147), powerIntervalFromScaled (186811809644923721/250000000000000000:ℚ) (6512948989501,6517152682833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13733556333164,13754123928542), powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767)⟩,⟨powerIntervalFromScaled (245808705365430871/1000000000000000000:ℚ) (1268069732595,1272016328981), powerIntervalFromScaled (91783891877073721/250000000000000000:ℚ) (2288526378785,2293610320615)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9120354681702,9124298113411), powerIntervalFromScaled (5051986501/5139494400:ℚ) (9640820578679,9642476355977)⟩,⟨powerIntervalFromScaled (387241589701705069/500000000000000000:ℚ) (6865294234414,6869180731480), powerIntervalFromScaled (883851642843293339/1000000000000000000:ℚ) (8338474887256,8340755114383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10319519384348,10321050490853), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10714096358686,10717582807519)⟩,⟨powerIntervalFromScaled (333486267124605069/500000000000000000:ℚ) (5509852871316,5514796902620), powerIntervalFromScaled (763935172578693339/1000000000000000000:ℚ) (6728131645948,6732144933383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14375037024655,14399665725767), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15032007811239,15060936539294)⟩,⟨powerIntervalFromScaled (116318580535855069/500000000000000000:ℚ) (1169345398048,1173127805501), powerIntervalFromScaled (358383408547993339/1000000000000000000:ℚ) (2208689359430,2213714224182)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (5051986501/5139494400:ℚ) (9640820578679,9642476355977), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10175798474430,10176634993500)⟩,⟨powerIntervalFromScaled (776576134073086437/1000000000000000000:ℚ) (6892615593601,6896476340657), powerIntervalFromScaled (222434858783643507/250000000000000000:ℚ) (8420351422837,8422530199819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10714096358686,10717582807519), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11116503275003,11122054821084)⟩,⟨powerIntervalFromScaled (682034151314686437/1000000000000000000:ℚ) (5693938638514,5698766024944), powerIntervalFromScaled (195602964283468507/250000000000000000:ℚ) (6968978323204,6972766238017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15032007811239,15060936539294), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15704507927962,15737979533872)⟩,⟨powerIntervalFromScaled (220441680035886437/1000000000000000000:ℚ) (1080255771610,1083879247286), powerIntervalFromScaled (87655177969643507/250000000000000000:ℚ) (2138643058188,2143612516222)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10175798474430,10176634993500), powerIntervalFromScaled (8853078793/8565824000:ℚ) (10724310690280,10727848682498)⟩,⟨powerIntervalFromScaled (779530454175440637/1000000000000000000:ℚ) (6931240330283,6935064396423), powerIntervalFromScaled (224181619374791903/250000000000000000:ℚ) (8517846344180,8519902759170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11116503275003,11122054821084), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11526756492248,11534484503717)⟩,⟨powerIntervalFromScaled (698866872053540637/1000000000000000000:ℚ) (5901951170937,5906635994254), powerIntervalFromScaled (200663999360466903/250000000000000000:ℚ) (7235960362367,7239483840020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15704507927962,15737979533872), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16392575896073,16430837097807)⟩,⟨powerIntervalFromScaled (209231612644540637/1000000000000000000:ℚ) (1000388021104,1003859617789), powerIntervalFromScaled (85963883036491903/250000000000000000:ℚ) (2078190988932,2083109855434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (8853078793/8565824000:ℚ) (10724310690280,10727848682498), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11288058215972,11294511306415)⟩,⟨powerIntervalFromScaled (156703975081819753/200000000000000000:ℚ) (6983507611477,6987281525876), powerIntervalFromScaled (904922117003755777/1000000000000000000:ℚ) (8632663034483,8634573198541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11526756492248,11534484503717), powerIntervalFromScaled (232871063/214145600:ℚ) (11944872123002,11954889559972)⟩,⟨powerIntervalFromScaled (143496410010679753/200000000000000000:ℚ) (6134757216621,6139269426368), powerIntervalFromScaled (824677536806955777/1000000000000000000:ℚ) (7530010186421,7533225298381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16392575896073,16430837097807), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379)⟩,⟨powerIntervalFromScaled (39803183762539753/200000000000000000:ℚ) (929339767803,932668193102), powerIntervalFromScaled (338095596424455777/1000000000000000000:ℚ) (2027161464019,2032035566127)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11288058215972,11294511306415), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11867085300831,11876671480006)⟩,⟨powerIntervalFromScaled (394276114055207219/500000000000000000:ℚ) (7049618048538,7053327686563), powerIntervalFromScaled (182833492456580187/200000000000000000:ℚ) (8762775469110,8764517126494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11944872123002,11954889559972), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12370866041266,12383287435212)⟩,⟨powerIntervalFromScaled (368945316294907219/500000000000000000:ℚ) (6393285092971,6397590068962), powerIntervalFromScaled (169697214315980187/200000000000000000:ℚ) (7852113442264,7854970979723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17096249550216,17139550872379), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17815566064051,17864161779582)⟩,⟨powerIntervalFromScaled (94901599076407219/500000000000000000:ℚ) (866723677237,869919147856), powerIntervalFromScaled (66669665771700187/200000000000000000:ℚ) (1985410444441,1990246484568)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11867085300831,11876671480006), powerIntervalFromScaled (56366732443/51394944000:ℚ) (12162342253100,12173578065471)⟩,⟨powerIntervalFromScaled (824714915131417743/1000000000000000000:ℚ) (7530512476504,7533727046757), powerIntervalFromScaled (890043173378607311/1000000000000000000:ℚ) (8424582203897,8426755706066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12370866041266,12383287435212), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12586822255437,12600489062736)⟩,⟨powerIntervalFromScaled (782023815404917743/1000000000000000000:ℚ) (6963892279974,6967685084940), powerIntervalFromScaled (839665099335107311/1000000000000000000:ℚ) (7732271479702,7735264421111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17815566064051,17864161779582), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18181101835367,18232441255836)⟩,⟨powerIntervalFromScaled (218828596094917743/1000000000000000000:ℚ) (1068642423380,1072244384098), powerIntervalFromScaled (295195097056607311/1000000000000000000:ℚ) (1660200808602,1664692750601)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (56366732443/51394944000:ℚ) (12162342253100,12173578065471), powerIntervalFromScaled (950273073/856582400:ℚ) (12461435273857,12474376818278)⟩,⟨powerIntervalFromScaled (828542315239386717/1000000000000000000:ℚ) (7582001895280,7585160668933), powerIntervalFromScaled (447471626891836723/500000000000000000:ℚ) (8492929641736,8495017488991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12586822255437,12600489062736), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12804753889886,12819695323628)⟩,⟨powerIntervalFromScaled (794010464704386717/1000000000000000000:ℚ) (7121548662261,7125187306790), powerIntervalFromScaled (426247626774986723/500000000000000000:ℚ) (7906777222392,7909572082207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18181101835367,18232441255836), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307)⟩,⟨powerIntervalFromScaled (215508992236486717/1000000000000000000:ℚ) (1044870050462,1048427374700), powerIntervalFromScaled (146533647778486723/500000000000000000:ℚ) (1642619085243,1647089844059)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12461435273857,12474376818278), powerIntervalFromScaled (57666036317/51394944000:ℚ) (12764369641982,12779073541175)⟩,⟨powerIntervalFromScaled (832635601479356061/1000000000000000000:ℚ) (7637192523783,7640290906490), powerIntervalFromScaled (900108390384926413/1000000000000000000:ℚ) (8565165482404,8567161903318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12804753889886,12819695323628), powerIntervalFromScaled (232871063/205579776:ℚ) (13024662865012,13040908329172)⟩,⟨powerIntervalFromScaled (806452122679656061/1000000000000000000:ℚ) (7286381163867,7289853022064), powerIntervalFromScaled (865776528782026413/1000000000000000000:ℚ) (8088728260254,8091310424239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18550561974451,18604710048307), powerIntervalFromScaled (23145421407/17131648000:ℚ) (18923950952665,18980973081369)⟩,⟨powerIntervalFromScaled (212445647459956061/1000000000000000000:ℚ) (1023085459194,1026601163753), powerIntervalFromScaled (291195720325526413/1000000000000000000:ℚ) (1627204204225,1631656157400)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (57666036317/51394944000:ℚ) (12764369641982,12779073541175), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13071150583684,13087673979670)⟩,⟨powerIntervalFromScaled (836995633544256293/1000000000000000000:ℚ) (7696120660732,7699153901153), powerIntervalFromScaled (14149052238384857/15625000000000000:ℚ) (8641329989828,8643229020571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13024662865012,13040908329172), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13246551087631,13264130175888)⟩,⟨powerIntervalFromScaled (819350013922456293/1000000000000000000:ℚ) (7458528877315,7461820564854), powerIntervalFromScaled (6871172038700241/7812500000000000:ℚ) (8278264126830,8280618188531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (18923950952665,18980973081369), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19301273204361,19361235239101)⟩,⟨powerIntervalFromScaled (209639507601156293/1000000000000000000:ℚ) (1003259514467,1006736733856), powerIntervalFromScaled (9049412880885339/31250000000000000:ℚ) (1613944091664,1618379691994)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13071150583684,13087673979670), powerIntervalFromScaled (1156183141/1007744000:ℚ) (13381783273613,13400183823227)⟩,⟨powerIntervalFromScaled (420811628040974017/500000000000000000:ℚ) (7758824008185,7761787188355), powerIntervalFromScaled (455618429645064033/500000000000000000:ℚ) (8721464728911,8723260203855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13246551087631,13264130175888), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13470420451183,13489362945757)⟩,⟨powerIntervalFromScaled (416352671914474017/500000000000000000:ℚ) (7638133985467,7641231332789), powerIntervalFromScaled (446848404447714033/500000000000000000:ℚ) (8475527162463,8477636897696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19301273204361,19361235239101), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19682533127527,19745501365983)⟩,⟨powerIntervalFromScaled (103545750903174017/500000000000000000:ℚ) (985365412996,988807390343), powerIntervalFromScaled (144112298611214033/500000000000000000:ℚ) (1602829003033,1607250769434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156183141/1007744000:ℚ) (13381783273613,13400183823227), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (211629824801742719/250000000000000000:ℚ) (7825341671824,7828229697454), powerIntervalFromScaled (458600836319462769/500000000000000000:ℚ) (8805612561072,8807298103366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13470420451183,13489362945757), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (211629824801742719/250000000000000000:ℚ) (7825341671824,7828229697454), powerIntervalFromScaled (454168977440962769/500000000000000000:ℚ) (8680662431205,8682510772684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19682533127527,19745501365983), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (51200635772942719/250000000000000000:ℚ) (969378820387,972788898347), powerIntervalFromScaled (143563343623762769/500000000000000000:ℚ) (1593851594121,1598262102427)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T18Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T18Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (170129614062392783/250000000000000000:ℚ) (5675325935202,5680165527076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206689504095617783/250000000000000000:ℚ) (7557984007962,7561168874262)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4361829938929,4378853597112)⟩,⟨powerIntervalFromScaled (107595759338826071/250000000000000000:ℚ) (2891647229418,2897051087735), powerIntervalFromScaled (121976853695559081/200000000000000000:ℚ) (4830021341354,4835313409805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293), powerIntervalFromScaled (232871063/642436800:ℚ) (1151535406574,1163280490950)⟩,⟨powerIntervalFromScaled (187985086992876071/250000000000000000:ℚ) (6573237545983,6577388955442), powerIntervalFromScaled (183300366511139081/200000000000000000:ℚ) (8795726253690,8797424774554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005)⟩,⟨powerIntervalFromScaled (134941580241501071/250000000000000000:ℚ) (4035410838633,4040925079465), powerIntervalFromScaled (148149204237259081/200000000000000000:ℚ) (6429727909904,6434002394692)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4361829938929,4378853597112), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4668190670217,4684916764646)⟩,⟨powerIntervalFromScaled (518225299213483611/1000000000000000000:ℚ) (3800647382705,3806184092341), powerIntervalFromScaled (14571173934801/24414062500000:ℚ) (4678702988123,4684053606265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1151535406574,1163280490950), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1410729393525,1423760491180)⟩,⟨powerIntervalFromScaled (844340926560083611/1000000000000000000:ℚ) (7795723818853,7798645413408), powerIntervalFromScaled (5736654610030931/6250000000000000:ℚ) (8814982647173,8816655873187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3267816324892,3285020761005), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061)⟩,⟨powerIntervalFromScaled (614068421271983611/1000000000000000000:ℚ) (4878867361881,4884138996950), powerIntervalFromScaled (4413979036082181/6250000000000000:ℚ) (5993774037329,5998392398242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4668190670217,4684916764646), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405)⟩,⟨powerIntervalFromScaled (531718292958691117/1000000000000000000:ℚ) (3947172723102,3952697885816), powerIntervalFromScaled (602013414487234071/1000000000000000000:ℚ) (4738564693153,4743893016016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1410729393525,1423760491180), powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619)⟩,⟨powerIntervalFromScaled (860692963437291117/1000000000000000000:ℚ) (8018927666682,8021592160598), powerIntervalFromScaled (927759542156434071/1000000000000000000:ℚ) (8955189565496,8956676721118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3709174525392,3726485544061), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (612165483462791117/1000000000000000000:ℚ) (4856632836074,4861913863996), powerIntervalFromScaled (697915028969734071/1000000000000000000:ℚ) (5890124958157,5894818185968)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5148472082285,5164544035926)⟩,⟨powerIntervalFromScaled (137889114394027167/250000000000000000:ℚ) (4165800346540,4171293151755), powerIntervalFromScaled (292421081998334799/500000000000000000:ℚ) (4540997451048,4546394958951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1697983047435,1712177108619), powerIntervalFromScaled (232871063/513949440:ℚ) (1852233026078,1866954235701)⟩,⟨powerIntervalFromScaled (220328859399652167/250000000000000000:ℚ) (8303285134410,8305608593284), powerIntervalFromScaled (456802202901134799/500000000000000000:ℚ) (8754833585470,8756585611909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098)⟩,⟨powerIntervalFromScaled (155901192664727167/250000000000000000:ℚ) (4990781924916,4996003982102), powerIntervalFromScaled (332686398751934799/500000000000000000:ℚ) (5490414787152,5495370600698)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5148472082285,5164544035926), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5314118801566,5329915383467)⟩,⟨powerIntervalFromScaled (549732941661882431/1000000000000000000:ℚ) (4145546953089,4151043495633), powerIntervalFromScaled (580950741591291743/1000000000000000000:ℚ) (4496600124550,4502011419980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/513949440:ℚ) (1852233026078,1866954235701), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2013615920596,2028823896710)⟩,⟨powerIntervalFromScaled (879842090337582431/1000000000000000000:ℚ) (8282864411690,8285212855367), powerIntervalFromScaled (910574647211991743/1000000000000000000:ℚ) (8712138640488,8713946224355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4427092407264,4444060905098), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848)⟩,⟨powerIntervalFromScaled (612912544423782431/1000000000000000000:ℚ) (4865357850676,4870635210978), powerIntervalFromScaled (653088709093391743/1000000000000000000:ℚ) (5341889496252,5346931893525)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5314118801566,5329915383467), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5482551001920,5498042768764)⟩,⟨powerIntervalFromScaled (109091062822086319/200000000000000000:ℚ) (4098160639151,4103665342934), powerIntervalFromScaled (287324810325379961/500000000000000000:ℚ) (4425007713227,4430439849715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2013615920596,2028823896710), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2182168200572,2197819558805)⟩,⟨powerIntervalFromScaled (175095527021266319/200000000000000000:ℚ) (8222467357362,8224889253425), powerIntervalFromScaled (452349954373879961/500000000000000000:ℚ) (8629543517484,8631457685581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4681408267317,4698119355848), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4943272401760,4959650741956)⟩,⟨powerIntervalFromScaled (119858903358246319/200000000000000000:ℚ) (4707102497290,4712442680870), powerIntervalFromScaled (318960337037829961/500000000000000000:ℚ) (5160306376704,5165446172349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5482551001920,5498042768764), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5653773993313,5668931041158)⟩,⟨powerIntervalFromScaled (269381578855160393/500000000000000000:ℚ) (4024378137477,4029893904014), powerIntervalFromScaled (565988436938174469/1000000000000000000:ℚ) (4327203807284,4332661593246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2182168200572,2197819558805), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2357925134485,2373973574467)⟩,⟨powerIntervalFromScaled (434129452189710393/500000000000000000:ℚ) (8122883245395,8125424793153), powerIntervalFromScaled (896026717072974469/1000000000000000000:ℚ) (8508065913681,8510134679700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4943272401760,4959650741956), powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787)⟩,⟨powerIntervalFromScaled (291394230123710393/500000000000000000:ℚ) (4517549275395,4522954146867), powerIntervalFromScaled (619916296954174469/1000000000000000000:ℚ) (4947399113179,4952640841558)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (3/32:ℚ) (64609862787,66157503124)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5653773993313,5668931041158), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5827793018940,5842584988320)⟩,⟨powerIntervalFromScaled (529702499529798363/1000000000000000000:ℚ) (3925169791942,3930697218377), powerIntervalFromScaled (555026611052072797/1000000000000000000:ℚ) (4204429851030,4209915117863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2357925134485,2373973574467), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2540920871669,2557317257949)⟩,⟨powerIntervalFromScaled (858229272566898363/1000000000000000000:ℚ) (7985169445924,7987873430588), powerIntervalFromScaled (884611496934872797/1000000000000000000:ℚ) (8349027116728,8351294336559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5212709929518,5228678015787), powerIntervalFromScaled (9695817803/12848736000:ℚ) (5489745423981,5505223625558)⟩,⟨powerIntervalFromScaled (563438635805998363/1000000000000000000:ℚ) (4298544691962,4304009367201), powerIntervalFromScaled (599133017431572797/1000000000000000000:ℚ) (4705235794038,4710576671414)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (64609862787,66157503124), powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439)⟩ ![
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5827793018940,5842584988320), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6004613257014,6019009337901)⟩,⟨powerIntervalFromScaled (129582137685027411/250000000000000000:ℚ) (3801761868632,3807298522112), powerIntervalFromScaled (4233115218280739/7812500000000000:ℚ) (4058233840734,4063744781485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2540920871669,2557317257949), powerIntervalFromScaled (232871063/428291200:ℚ) (2731188515978,2747880953972)⟩,⟨powerIntervalFromScaled (211360347283252411/250000000000000000:ℚ) (7810681561648,7813586224171), powerIntervalFromScaled (27203936333344831/31250000000000000:ℚ) (8154115952086,8156620169757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/12848736000:ℚ) (5489745423981,5505223625558), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5774402937850,5789309538418)⟩,⟨powerIntervalFromScaled (135324632672102411/250000000000000000:ℚ) (4052280619259,4057792439474), powerIntervalFromScaled (17988859607369831/31250000000000000:ℚ) (4436275629764,4441704600908)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6004613257014,6019009337901), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (486512899131972409/1000000000000000000:ℚ) (3463357785819,3468888197913), powerIntervalFromScaled (263614337149412769/500000000000000000:ℚ) (3898221257326,3903751203355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2731188515978,2747880953972), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (809453157478672409/1000000000000000000:ℚ) (7326320772794,7329751369445), powerIntervalFromScaled (427285574201212769/500000000000000000:ℚ) (7935129036967,7937891164556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5774402937850,5789309538418), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (486512899131972409/1000000000000000000:ℚ) (3463357785819,3468888197913), powerIntervalFromScaled (275124853107612769/500000000000000000:ℚ) (4151283331389,4156778830488)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7124642354459,7135991458688)⟩,⟨powerIntervalFromScaled (32350847979/78125000000:ℚ) (2731997978470,2737337409241), powerIntervalFromScaled (504751224781001637/1000000000000000000:ℚ) (3656112431061,3661652202728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (698613189/1070728000:ℚ) (4027242039631,4044475002551)⟩,⟨powerIntervalFromScaled (7232424997449/10000000000000:ℚ) (6207381504991,6211837125085), powerIntervalFromScaled (828052290977701637/1000000000000000000:ℚ) (7575403399827,7578569353389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7643697299756,7653346058213)⟩,⟨powerIntervalFromScaled (3623553941787/10000000000000:ℚ) (2244809104683,2249861226064), powerIntervalFromScaled (504751224781001637/1000000000000000000:ℚ) (3656112431061,3661652202728)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7124642354459,7135991458688), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7520620040897,7530687332677)⟩,⟨powerIntervalFromScaled (388067729602125531/1000000000000000000:ℚ) (2483110161877,2488320801106), powerIntervalFromScaled (89531234713453681/200000000000000000:ℚ) (3064049621355,3069508167222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4027242039631,4044475002551), powerIntervalFromScaled (4424550197/6424368000:ℚ) (4518793193348,4535676574415)⟩,⟨powerIntervalFromScaled (687568805428325531/1000000000000000000:ℚ) (5762069690956,5766851621692), powerIntervalFromScaled (151479241010013681/200000000000000000:ℚ) (6643547896454,6647637281272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7643697299756,7653346058213), powerIntervalFromScaled (1179165737/1284873600:ℚ) (8328787257408,8335940854971)⟩,⟨powerIntervalFromScaled (307542377372725531/1000000000000000000:ℚ) (1763399472325,1768010191236), powerIntervalFromScaled (79150135807513681/200000000000000000:ℚ) (2555796254908,2561048230384)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7520620040897,7530687332677), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002)⟩,⟨powerIntervalFromScaled (365919537180008257/1000000000000000000:ℚ) (2277379506936,2282455455714), powerIntervalFromScaled (108826783685397833/250000000000000000:ℚ) (2940467873590,2945888749745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/6424368000:ℚ) (4518793193348,4535676574415), powerIntervalFromScaled (232871063/321218400:ℚ) (5040471768777,5056709857641)⟩,⟨powerIntervalFromScaled (653911064416108257/1000000000000000000:ℚ) (5351791655182,5356828471269), powerIntervalFromScaled (183872454874122833/250000000000000000:ℚ) (6362695367626,6367025696585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/1284873600:ℚ) (8328787257408,8335940854971), powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407)⟩,⟨powerIntervalFromScaled (254640722539508257/1000000000000000000:ℚ) (1335688384933,1339740693683), powerIntervalFromScaled (88622603272622833/250000000000000000:ℚ) (2173470672225,2178468103876)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8346753796060,8353838312130)⟩,⟨powerIntervalFromScaled (351163687278065929/1000000000000000000:ℚ) (2143518996189,2148492421691), powerIntervalFromScaled (430671496940108883/1000000000000000000:ℚ) (2894499971497,2899904858150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5040471768777,5056709857641), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5592479407991,5607759109918)⟩,⟨powerIntervalFromScaled (625771607499265929/1000000000000000000:ℚ) (5016324204325,5021534414203), powerIntervalFromScaled (719422148823108883/1000000000000000000:ℚ) (6159186215089,6163679533014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9045150591189,9049413276407), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9792945221665,9793907223115)⟩,⟨powerIntervalFromScaled (207156796179565929/1000000000000000000:ℚ) (985822671529,989265555499), powerIntervalFromScaled (318954266581908883/1000000000000000000:ℚ) (1860535864856,1865250057254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8346753796060,8353838312130), powerIntervalFromScaled (355453673/377904000:ℚ) (8776982494687,8782359627716)⟩,⟨powerIntervalFromScaled (2150785993537819/6250000000000000:ℚ) (2080595003538,2085515931989), powerIntervalFromScaled (433987644715916389/1000000000000000000:ℚ) (2927359924542,2932776352212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5592479407991,5607759109918), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6175009158075,6189000646603)⟩,⟨powerIntervalFromScaled (942908839183361/1562500000000000:ℚ) (4755350681875,4760672548027), powerIntervalFromScaled (709415083522816389/1000000000000000000:ℚ) (6033515416220,6038104354125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9792945221665,9793907223115), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308)⟩,⟨powerIntervalFromScaled (1032058304417819/6250000000000000:ℚ) (706111644617,708933562258), powerIntervalFromScaled (289368502155416389/1000000000000000000:ℚ) (1612199677685,1616633114553)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8776982494687,8782359627716), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9218699573048,9222221144278)⟩,⟨powerIntervalFromScaled (69012992820500919/200000000000000000:ℚ) (2088957364087,2093885432471), powerIntervalFromScaled (44545414327570909/100000000000000000:ℚ) (3041893758785,3047346112083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6175009158075,6189000646603), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6788246222235,6800603538352)⟩,⟨powerIntervalFromScaled (117445344939020919/200000000000000000:ℚ) (4568271952721,4573660666374), powerIntervalFromScaled (70565147693690909/100000000000000000:ℚ) (5986466599148,5991090327164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10569561859883,10572323930308), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104)⟩,⟨powerIntervalFromScaled (25788721583980919/200000000000000000:ℚ) (490655973393,492886757700), powerIntervalFromScaled (26619620675610909/100000000000000000:ℚ) (1425839578389,1430024842373)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9218699573048,9222221144278), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9443877057231,9446414320094)⟩,⟨powerIntervalFromScaled (376901775573881447/1000000000000000000:ℚ) (2378678882980,2383824499621), powerIntervalFromScaled (27004268806057853/62500000000000000:ℚ) (2908326511018,2913736321869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6788246222235,6800603538352), powerIntervalFromScaled (10944939961/12848736000:ℚ) (7106435891143,7117841497173)⟩,⟨powerIntervalFromScaled (609759057865981447/1000000000000000000:ℚ) (4828562055209,4833854722719), powerIntervalFromScaled (42194602248639103/62500000000000000:ℚ) (5609114122259,5613996386940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11376511936777,11383434706104), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11791763739192,11800934632715)⟩,⟨powerIntervalFromScaled (141449744311781447/1000000000000000000:ℚ) (562267280108,564707871300), powerIntervalFromScaled (13517941532751603/62500000000000000:ℚ) (1050426597289,1053994427189)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9443877057231,9446414320094), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (24055316104172401/62500000000000000:ℚ) (2453197367424,2458390070180), powerIntervalFromScaled (110680974302598929/250000000000000000:ℚ) (3014494889935,3019939249128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/12848736000:ℚ) (7106435891143,7117841497173), powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016)⟩,⟨powerIntervalFromScaled (37997341471378651/62500000000000000:ℚ) (4807580754999,4812881962214), powerIntervalFromScaled (169117003454798929/250000000000000000:ℚ) (5625682551351,5630554247574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11791763739192,11800934632715), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (8099273730516151/62500000000000000:ℚ) (494271016248,496512751935), powerIntervalFromScaled (51983807253573929/250000000000000000:ℚ) (991279294717,994732973097)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902891147371,9903344847028)⟩,⟨powerIntervalFromScaled (98746290581082217/250000000000000000:ℚ) (2548523821932,2553771803213), powerIntervalFromScaled (455497048887998897/1000000000000000000:ℚ) (3143358058810,3148836807059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016), powerIntervalFromScaled (11410682087/12848736000:ℚ) (7766065615384,7775289058537)⟩,⟨powerIntervalFromScaled (151947685293357217/250000000000000000:ℚ) (4805640593389,4810942583331), powerIntervalFromScaled (679454138800498897/1000000000000000000:ℚ) (5662267818475,5667115918553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12645900679350,12659911265336)⟩,⟨powerIntervalFromScaled (29832130123382217/250000000000000000:ℚ) (437770269279,439836083218), powerIntervalFromScaled (201202192463298897/1000000000000000000:ℚ) (944403464275,947762908666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902891147371,9903344847028), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136089820224,10136736122292)⟩,⟨powerIntervalFromScaled (101789332251596111/250000000000000000:ℚ) (2664942540081,2670250767449), powerIntervalFromScaled (7350076761376671/15625000000000000:ℚ) (3295925888682,3301435094654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/12848736000:ℚ) (7766065615384,7775289058537), powerIntervalFromScaled (232871063/256974720:ℚ) (8107547734820,8115537018705)⟩,⟨powerIntervalFromScaled (152319309841271111/250000000000000000:ℚ) (4822947946643,4828242912642), powerIntervalFromScaled (21377733310212717/31250000000000000:ℚ) (5719184429732,5723995114857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12645900679350,12659911265336), powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510)⟩,⟨powerIntervalFromScaled (27672177946146111/250000000000000000:ℚ) (391930154642,393845198476), powerIntervalFromScaled (6128248735318967/31250000000000000:ℚ) (909396994903,912683786748)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136089820224,10136736122292), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10371692953129,10373478562981)⟩,⟨powerIntervalFromScaled (421435686783102381/1000000000000000000:ℚ) (2803611125718,2808981145966), powerIntervalFromScaled (3047052446226137/6250000000000000:ℚ) (3474001961101,3479533303148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8107547734820,8115537018705), powerIntervalFromScaled (232871063/251936000:ℚ) (8456835447484,8463492764177)⟩,⟨powerIntervalFromScaled (612434266663502381/1000000000000000000:ℚ) (4859771409222,4865051120536), powerIntervalFromScaled (4314891249603637/6250000000000000:ℚ) (5796806676145,5801564963871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13084817042782,13101422294510), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13531652448077,13550970944682)⟩,⟨powerIntervalFromScaled (103686448613002381/1000000000000000000:ℚ) (355991742226,357782959411), powerIntervalFromScaled (1204097932127387/6250000000000000:ℚ) (885961224131,889198246368)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10371692953129,10373478562981), powerIntervalFromScaled (52569184253/51394944000:ℚ) (10490567493326,10492937611224)⟩,⟨powerIntervalFromScaled (449901908046154883/1000000000000000000:ℚ) (3086698225692,3092162852618), powerIntervalFromScaled (242554932799381403/500000000000000000:ℚ) (3448668721059,3454197768931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8456835447484,8463492764177), powerIntervalFromScaled (23985719489/25697472000:ℚ) (8634412702624,8640366799722)⟩,⟨powerIntervalFromScaled (635158989196354883/1000000000000000000:ℚ) (5127462253780,5132618649898), powerIntervalFromScaled (338297808081631403/500000000000000000:ℚ) (5627244348628,5632115044844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13531652448077,13550970944682), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13758044507885,13778764563959)⟩,⟨powerIntervalFromScaled (121319212772654883/1000000000000000000:ℚ) (448560365075,450660584709), powerIntervalFromScaled (84556958051981403/500000000000000000:ℚ) (731329345571,734213274259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (52569184253/51394944000:ℚ) (10490567493326,10492937611224), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10610157965658,10613122554993)⟩,⟨powerIntervalFromScaled (45901725321776297/100000000000000000:ℚ) (3179174686339,3184661566398), powerIntervalFromScaled (494980180059949031/1000000000000000000:ℚ) (3552429396533,3557966087278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23985719489/25697472000:ℚ) (8634412702624,8640366799722), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8813948874672,8819174633920)⟩,⟨powerIntervalFromScaled (63841204532506297/100000000000000000:ℚ) (5166157188985,5171293994392), powerIntervalFromScaled (680595659130149031/1000000000000000000:ℚ) (5676273512741,5681112485448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13758044507885,13778764563959), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694)⟩,⟨powerIntervalFromScaled (11947213034766297/100000000000000000:ℚ) (438545852149,440614152415), powerIntervalFromScaled (168232478604049031/1000000000000000000:ℚ) (725726492595,728596758669)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10610157965658,10613122554993), powerIntervalFromScaled (3125461699/3023232000:ℚ) (10730464829632,10734033899030)⟩,⟨powerIntervalFromScaled (468681285237557401/1000000000000000000:ℚ) (3278167971781,3283674188893), powerIntervalFromScaled (15793648648507691/31250000000000000:ℚ) (3662995935512,3668535753695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8813948874672,8819174633920), powerIntervalFromScaled (1630097441/1713164800:ℚ) (8995446425700,8999918510204)⟩,⟨powerIntervalFromScaled (642092824120157401/1000000000000000000:ℚ) (5210052137807,5215166192280), powerIntervalFromScaled (21406802057838941/31250000000000000:ℚ) (5730633144191,5735436200167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13986421961817,14008573783694), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14216786660910,14240400639765)⟩,⟨powerIntervalFromScaled (118044611164057401/1000000000000000000:ℚ) (430855948499,432899504727), powerIntervalFromScaled (163838239390963/976562500000000:ℚ) (722794543527,725657634039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125461699/3023232000:ℚ) (10730464829632,10734033899030), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10851488542603,10855672145738)⟩,⟨powerIntervalFromScaled (119724000601873977/250000000000000000:ℚ) (3383853828736,3389375727204), powerIntervalFromScaled (258180691690065531/500000000000000000:ℚ) (3780546496622,3786084134526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1713164800:ℚ) (8995446425700,8999918510204), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9178907797272,9182600653106)⟩,⟨powerIntervalFromScaled (161550787917673977/250000000000000000:ℚ) (5259210100444,5264298016134), powerIntervalFromScaled (344931611886665531/500000000000000000:ℚ) (5790389814834,5795152493691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14216786660910,14240400639765), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393)⟩,⟨powerIntervalFromScaled (29259625385498977/250000000000000000:ℚ) (425462397864,427488475690), powerIntervalFromScaled (83864600126165531/500000000000000000:ℚ) (722533606490,725396057524)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10851488542603,10855672145738), powerIntervalFromScaled (53696513513/51394944000:ℚ) (10973229559798,10978037795209)⟩,⟨powerIntervalFromScaled (489663359170889217/1000000000000000000:ℚ) (3496414351406,3501947491276), powerIntervalFromScaled (527875808913432139/1000000000000000000:ℚ) (3905265049022,3910794363461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9178907797272,9182600653106), powerIntervalFromScaled (24917203741/25697472000:ℚ) (9364335410803,9367223268588)⟩,⟨powerIntervalFromScaled (650744811832989217/1000000000000000000:ℚ) (5313698395585,5318756530961), powerIntervalFromScaled (695133883446532139/1000000000000000000:ℚ) (5855614100129,5860331649270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14449140443641,14474247154393), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14683485136112,14710115336338)⟩,⟨powerIntervalFromScaled (116455605057989217/1000000000000000000:ℚ) (422347586716,424363523715), powerIntervalFromScaled (168110618809632139/1000000000000000000:ℚ) (724952978739,727821353476)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (53696513513/51394944000:ℚ) (10973229559798,10978037795209), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11095688334334,11101131345244)⟩,⟨powerIntervalFromScaled (100197053620222441/200000000000000000:ℚ) (3616037727755,3621576840176), powerIntervalFromScaled (13498543632774279/25000000000000000:ℚ) (4037341134389,4042855103613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24917203741/25697472000:ℚ) (9364335410803,9367223268588), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9551731667913,9553788544375)⟩,⟨powerIntervalFromScaled (131143909637602441/200000000000000000:ℚ) (5373588664521,5378613098078), powerIntervalFromScaled (17520779005261779/25000000000000000:ℚ) (5926380567705,5931047917118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14683485136112,14710115336338), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094)⟩,⟨powerIntervalFromScaled (23259536903222441/200000000000000000:ℚ) (421504973967,423518161740), powerIntervalFromScaled (4222904691989279/25000000000000000:ℚ) (730071284591,732952151139)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11095688334334,11101131345244), powerIntervalFromScaled (54260178143/51394944000:ℚ) (11218865317239,11224953291375)⟩,⟨powerIntervalFromScaled (256431800877678051/500000000000000000:ℚ) (3742917985875,3748456928513), powerIntervalFromScaled (138140217282699089/250000000000000000:ℚ) (4176969630645,4182460311387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9551731667913,9553788544375), powerIntervalFromScaled (25382945867/25697472000:ℚ) (9741098950776,9742298650273)⟩,⟨powerIntervalFromScaled (330564532932778051/500000000000000000:ℚ) (5438956864700,5443943368459), powerIntervalFromScaled (176739133943224089/250000000000000000:ℚ) (6002767757440,6007379494338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14919822552221,14948007181094), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15158154493841,15187924671069)⟩,⟨powerIntervalFromScaled (58283231892978051/500000000000000000:ℚ) (422939415009,424957281471), powerIntervalFromScaled (42536861835524089/250000000000000000:ℚ) (737916545668,740816454537)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598)⟩ ![
    ⟨⟨powerIntervalFromScaled (54260178143/51394944000:ℚ) (11218865317239,11224953291375), powerIntervalFromScaled (108802188601/102789888000:ℚ) (11280723277211,11287137567216)⟩,⟨powerIntervalFromScaled (531536850372788021/1000000000000000000:ℚ) (3945190614104,3950715988321), powerIntervalFromScaled (276455280689978431/500000000000000000:ℚ) (4180860536667,4186350466773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25382945867/25697472000:ℚ) (9741098950776,9742298650273), powerIntervalFromScaled (16999587599/17131648000:ℚ) (9836522466058,9837283687754)⟩,⟨powerIntervalFromScaled (676522238318988021/1000000000000000000:ℚ) (5626346218703,5631217490064), powerIntervalFromScaled (350343599013128431/500000000000000000:ℚ) (5924589045266,5929257681275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15158154493841,15187924671069), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15278068971555,15308643648984)⟩,⟨powerIntervalFromScaled (129386242195988021/1000000000000000000:ℚ) (493136776541,495375080483), powerIntervalFromScaled (79490821859878431/500000000000000000:ℚ) (667765321690,670490323843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (108802188601/102789888000:ℚ) (11280723277211,11287137567216), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11342760957476,11349504126889)⟩,⟨powerIntervalFromScaled (134495822869472367/250000000000000000:ℚ) (4015807928503,4021324848811), powerIntervalFromScaled (279774513518625337/500000000000000000:ℚ) (4254944244964,4260418849222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16999587599/17131648000:ℚ) (9836522466058,9837283687754), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932439622450,9932755738477)⟩,⟨powerIntervalFromScaled (169914532579772367/250000000000000000:ℚ) (5664769844668,5669616318019), powerIntervalFromScaled (351984554076275337/500000000000000000:ℚ) (5965473533198,5970112605345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15278068971555,15308643648984), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773)⟩,⟨powerIntervalFromScaled (32486681647372367/250000000000000000:ℚ) (496283834130,498531650116), powerIntervalFromScaled (79907228801425337/500000000000000000:ℚ) (672919735773,675657954230)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11342760957476,11349504126889), powerIntervalFromScaled (109365853231/102789888000:ℚ) (11404978413833,11412053031708)⟩,⟨powerIntervalFromScaled (544569974771330871/1000000000000000000:ℚ) (4088374937663,4093881224433), powerIntervalFromScaled (566326597653306803/1000000000000000000:ℚ) (4331009229638,4336466079310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932439622450,9932755738477), powerIntervalFromScaled (3027323819/3023232000:ℚ) (10028715068761,10028850712404)⟩,⟨powerIntervalFromScaled (682890206701730871/1000000000000000000:ℚ) (5704459608310,5709280055026), powerIntervalFromScaled (707358731155906803/1000000000000000000:ℚ) (6007794340969,6012402366881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15398482750984,15429869775773), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15519396054053,15551603295637)⟩,⟨powerIntervalFromScaled (130614948378430871/1000000000000000000:ℚ) (500044199709,502303341996), powerIntervalFromScaled (160754418302506803/1000000000000000000:ℚ) (678752535003,681505637383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (109365853231/102789888000:ℚ) (11404978413833,11412053031708), powerIntervalFromScaled (54823842773/51394944000:ℚ) (11467375701958,11474784342849)⟩,⟨powerIntervalFromScaled (551297119460040513/1000000000000000000:ℚ) (4162918005302,4168411351449), powerIntervalFromScaled (286621735780651751/500000000000000000:ℚ) (4409081585575,4414518122334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3023232000:ℚ) (10028715068761,10028850712404), powerIntervalFromScaled (8616229331/8565824000:ℚ) (10125161943874,10125756027210)⟩,⟨powerIntervalFromScaled (686199951023940513/1000000000000000000:ℚ) (5745195059626,5749988362204), powerIntervalFromScaled (355434903034251751/500000000000000000:ℚ) (6051732498630,6056307817577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15519396054053,15551603295637), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15640809101969,15673844451995)⟩,⟨powerIntervalFromScaled (131391108545440513/1000000000000000000:ℚ) (504423383747,506695662457), powerIntervalFromScaled (80900853769651751/500000000000000000:ℚ) (685270318746,688039963537)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869)⟩ ![
    ⟨⟨powerIntervalFromScaled (54823842773/51394944000:ℚ) (11467375701958,11474784342849), powerIntervalFromScaled (109929517861/102789888000:ℚ) (11529952877396,11537698121351)⟩,⟨powerIntervalFromScaled (558164942643461787/1000000000000000000:ℚ) (4239463798339,4244941766586), powerIntervalFromScaled (580299845186601261/1000000000000000000:ℚ) (4489187691811,4494601225099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8616229331/8565824000:ℚ) (10125161943874,10125756027210), powerIntervalFromScaled (51930247049/51394944000:ℚ) (10222096628016,10223155857021)⟩,⟨powerIntervalFromScaled (689619169076461787/1000000000000000000:ℚ) (5787375320503,5792140058521), powerIntervalFromScaled (714521220995001261/1000000000000000000:ℚ) (6097535602309,6102076315456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15640809101969,15673844451995), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15762722115219,15796593487487)⟩,⟨powerIntervalFromScaled (132275406029861787/1000000000000000000:ℚ) (509427580357,511714800148), powerIntervalFromScaled (162956505185501261/1000000000000000000:ℚ) (692480280399,695268115469)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (109929517861/102789888000:ℚ) (11529952877396,11537698121351), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11592709995571,11600794428116)⟩,⟨powerIntervalFromScaled (70646707419550677/125000000000000000:ℚ) (4318039279720,4323499299862), powerIntervalFromScaled (146873978271273721/250000000000000000:ℚ) (4571354204722,4576741909116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51930247049/51394944000:ℚ) (10222096628016,10223155857021), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10319519384348,10321050490853)⟩,⟨powerIntervalFromScaled (86643506635338177/125000000000000000:ℚ) (5831012009638,5835746710336), powerIntervalFromScaled (179570384505773721/250000000000000000:ℚ) (6144820300756,6149324746042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15762722115219,15796593487487), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979)⟩,⟨powerIntervalFromScaled (16658504721263177/125000000000000000:ℚ) (515063661010,517367619706), powerIntervalFromScaled (41054747325698721/250000000000000000:ℚ) (700390200747,703197861821)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11592709995571,11600794428116), powerIntervalFromScaled (110493182491/102789888000:ℚ) (11655647111779,11664073323910)⟩,⟨powerIntervalFromScaled (286161741305055069/500000000000000000:ℚ) (4398671701341,4404111067523), powerIntervalFromScaled (594831867979652797/1000000000000000000:ℚ) (4655608051307,4660966963898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10319519384348,10321050490853), powerIntervalFromScaled (698613189/685265920:ℚ) (10417430474994,10419440216597)⟩,⟨powerIntervalFromScaled (348393396670705069/500000000000000000:ℚ) (5876116999888,5880820136489), powerIntervalFromScaled (722150929101952797/1000000000000000000:ℚ) (6193598610897,6198065069456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15885135313582,15919850643979), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16008048916132,16043616162571)⟩,⟨powerIntervalFromScaled (67184599372005069/500000000000000000:ℚ) (521339166871,523661654063), powerIntervalFromScaled (165589336178552797/1000000000000000000:ℚ) (709008440412,711837549522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (110493182491/102789888000:ℚ) (11655647111779,11664073323910), powerIntervalFromScaled (55387507403/51394944000:ℚ) (11718764281194,11727534869367)⟩,⟨powerIntervalFromScaled (289807311715768697/500000000000000000:ℚ) (4481388597085,4486804465089), powerIntervalFromScaled (602307900796564821/1000000000000000000:ℚ) (4741976422610,4747303440388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/685265920:ℚ) (10417430474994,10419440216597), powerIntervalFromScaled (26314430119/25697472000:ℚ) (10515830161049,10518325321027)⟩,⟨powerIntervalFromScaled (350267789132768697/500000000000000000:ℚ) (5922702416626,5927372406652), powerIntervalFromScaled (726129564475064821/1000000000000000000:ℚ) (6243882789677,6248309484204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16008048916132,16043616162571), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16131463141240,16167890283598)⟩,⟨powerIntervalFromScaled (67789541004218697/500000000000000000:ℚ) (528262299876,530605095482), powerIntervalFromScaled (167067720361264821/1000000000000000000:ℚ) (718343931476,721196095386)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901)⟩ ![
    ⟨⟨powerIntervalFromScaled (55387507403/51394944000:ℚ) (11718764281194,11727534869367), powerIntervalFromScaled (6532755713/6046464000:ℚ) (11782061558865,11791179124982)⟩,⟨powerIntervalFromScaled (587047290902976633/1000000000000000000:ℚ) (4566217775989,4571607160528), powerIntervalFromScaled (609924200700238869/1000000000000000000:ℚ) (4830486767246,4835778644494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26314430119/25697472000:ℚ) (10515830161049,10518325321027), powerIntervalFromScaled (52861731301/51394944000:ℚ) (10614718702591,10617706089811)⟩,⟨powerIntervalFromScaled (704394594420076633/1000000000000000000:ℚ) (5970780635997,5975415839584), powerIntervalFromScaled (730217612714738869/1000000000000000000:ℚ) (6295685332193,6300070425302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16131463141240,16167890283598), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16255378206581,16292673246638)⟩,⟨powerIntervalFromScaled (136897878737376633/1000000000000000000:ℚ) (535841912606,538206785395), powerIntervalFromScaled (168654314695638869/1000000000000000000:ℚ) (728406168346,731282976946)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (6532755713/6046464000:ℚ) (11782061558865,11791179124982), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11845538999717,11855006151121)⟩,⟨powerIntervalFromScaled (594621692198597389/1000000000000000000:ℚ) (4653187315519,4658547087544), powerIntervalFromScaled (617680955126993339/1000000000000000000:ℚ) (4921166785045,4926420130752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52861731301/51394944000:ℚ) (10614718702591,10617706089811), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10714096358686,10717582807519)⟩,⟨powerIntervalFromScaled (708364026558797389/1000000000000000000:ℚ) (6020364283091,6024963001298), powerIntervalFromScaled (734415240754393339/1000000000000000000:ℚ) (6349018969733,6353360562315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16255378206581,16292673246638), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516)⟩,⟨powerIntervalFromScaled (138325778259097389/1000000000000000000:ℚ) (544087497084,546476203154), powerIntervalFromScaled (170349290355393339/1000000000000000000:ℚ) (739205197901,742108222571)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11845538999717,11855006151121), powerIntervalFromScaled (111620511751/102789888000:ℚ) (11909196658554,11919016008012)⟩,⟨powerIntervalFromScaled (602338032621886437/1000000000000000000:ℚ) (4742325554990,4747652439006), powerIntervalFromScaled (781972937272639/1250000000000000:ℚ) (5014044420835,5019255696113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10714096358686,10717582807519), powerIntervalFromScaled (53327473427/51394944000:ℚ) (10813963387397,10817955757633)⟩,⟨powerIntervalFromScaled (712444057659786437/1000000000000000000:ℚ) (6071466230017,6076026703140), powerIntervalFromScaled (461701633700757/625000000000000:ℚ) (6403896667757,6408192797342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16379794329139,16417965290516), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16504711725210,16543766653310)⟩,⟨powerIntervalFromScaled (139862968092086437/1000000000000000000:ℚ) (553009172571,555423453792), powerIntervalFromScaled (215191021094889/1250000000000000:ℚ) (750751609021,753682400965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (111620511751/102789888000:ℚ) (11909196658554,11919016008012), powerIntervalFromScaled (55951172033/51394944000:ℚ) (11973034590058,11983208755755)⟩,⟨powerIntervalFromScaled (610196515640057259/1000000000000000000:ℚ) (4833661089091,4838951660482), powerIntervalFromScaled (12672331377026817/20000000000000000:ℚ) (5109147858330,5114313373846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53327473427/51394944000:ℚ) (10813963387397,10817955757633), powerIntervalFromScaled (5356034449/5139494400:ℚ) (10914320045794,10918825222555)⟩,⟨powerIntervalFromScaled (716634868960057259/1000000000000000000:ℚ) (6124099593904,6128619999782), powerIntervalFromScaled (14862797919340817/20000000000000000:ℚ) (6460331623808,6464580262916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16504711725210,16543766653310), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16630130610410,16670077572357)⟩,⟨powerIntervalFromScaled (141509633979857259/1000000000000000000:ℚ) (562617672483,565059254888), powerIntervalFromScaled (3481301243714817/20000000000000000:ℚ) (763056521543,766016610094)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439)⟩ ![
    ⟨⟨powerIntervalFromScaled (55951172033/51394944000:ℚ) (11973034590058,11983208755755), powerIntervalFromScaled (112184176381/102789888000:ℚ) (12037052848790,12047584454315)⟩,⟨powerIntervalFromScaled (30909867145951591/50000000000000000:ℚ) (4927222761564,4932473443934), powerIntervalFromScaled (641795794672007591/1000000000000000000:ℚ) (5206505514160,5211621427581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/5139494400:ℚ) (10914320045794,10918825222555), powerIntervalFromScaled (17931071851/17131648000:ℚ) (11015166589961,11020191483616)⟩,⟨powerIntervalFromScaled (36046831999446591/50000000000000000:ℚ) (6178277734817,6182756187138), powerIntervalFromScaled (747667249098407591/1000000000000000000:ℚ) (6518337265348,6522536319850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16630130610410,16670077572357), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16756051199674,16796898284255)⟩,⟨powerIntervalFromScaled (7163297996251591/50000000000000000:ℚ) (572924330524,575394922665), powerIntervalFromScaled (176086192636807591/1000000000000000000:ℚ) (776131574724,779122465621)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (112184176381/102789888000:ℚ) (12037052848790,12047584454315), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12101251489188,12112143163528)⟩,⟨powerIntervalFromScaled (626340714356784037/1000000000000000000:ℚ) (5023039659004,5028246721527), powerIntervalFromScaled (162529052030868507/250000000000000000:ℚ) (5306146032034,5311208345477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17931071851/17131648000:ℚ) (11015166589961,11020191483616), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11116503275003,11122054821084)⟩,⟨powerIntervalFromScaled (725349548601184037/1000000000000000000:ℚ) (6234014253614,6238448800219), powerIntervalFromScaled (188076208501593507/250000000000000000:ℚ) (6577927247552,6582074555025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16756051199674,16796898284255), powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868)⟩,⟨powerIntervalFromScaled (145132128222784037/1000000000000000000:ℚ) (583941066145,586442357400), powerIntervalFromScaled (44554093258768507/250000000000000000:ℚ) (789988915284,793012088914)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12101251489188,12112143163528), powerIntervalFromScaled (112747841011/102789888000:ℚ) (12165630565571,12176884943096)⟩,⟨powerIntervalFromScaled (634626828115640637/1000000000000000000:ℚ) (5121141104797,5126300659579), powerIntervalFromScaled (658577988476208933/1000000000000000000:ℚ) (5408098277015,5413102834522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11116503275003,11122054821084), powerIntervalFromScaled (54258957679/51394944000:ℚ) (11218330355055,11224415514176)⟩,⟨powerIntervalFromScaled (729873771007640637/1000000000000000000:ℚ) (6291322989703,6295711610894), powerIntervalFromScaled (757052809894708933/1000000000000000000:ℚ) (6639115451032,6643208779119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16882473707267,16924229024868), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17009398346784,17052070029335)⟩,⟨powerIntervalFromScaled (147108319491740637/1000000000000000000:ℚ) (595680369426,598214028265), powerIntervalFromScaled (180455766668308933/1000000000000000000:ℚ) (804641185078,807698094696)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (112747841011/102789888000:ℚ) (12165630565571,12176884943096), powerIntervalFromScaled (56514836663/51394944000:ℚ) (12230190132141,12241809852596)⟩,⟨powerIntervalFromScaled (321527940326760161/500000000000000000:ℚ) (5221556653184,5226664652638), powerIntervalFromScaled (33359065672807167/50000000000000000:ℚ) (5512391329935,5517333814952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54258957679/51394944000:ℚ) (11218330355055,11224415514176), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11320648083292,11327273841061)⟩,⟨powerIntervalFromScaled (367254740903510161/500000000000000000:ℚ) (6350218018780,6354558625619), powerIntervalFromScaled (38095566725387167/50000000000000000:ℚ) (6701915979522,6705953024283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17009398346784,17052070029335), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17136825331156,17180421532071)⟩,⟨powerIntervalFromScaled (74597356353010161/500000000000000000:ℚ) (608155285497,610722957703), powerIntervalFromScaled (9140226766742167/50000000000000000:ℚ) (820101508488,823193578403)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (56514836663/51394944000:ℚ) (12230190132141,12241809852596), powerIntervalFromScaled (113311505641/102789888000:ℚ) (12294930242975,12306917951471)⟩,⟨powerIntervalFromScaled (651628066755506937/1000000000000000000:ℚ) (5324316083486,5329368317720), powerIntervalFromScaled (675926359272437257/1000000000000000000:ℚ) (5619054481945,5623930414814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11320648083292,11327273841061), powerIntervalFromScaled (10944939961/10278988800:ℚ) (11423456711932,11430630078873)⟩,⟨powerIntervalFromScaled (739256854015306937/1000000000000000000:ℚ) (6410713650468,6415004083082), powerIntervalFromScaled (766880564157337257/1000000000000000000:ℚ) (6766343157503,6770321541776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17136825331156,17180421532071), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17264754872652,17309283766772)⟩,⟨powerIntervalFromScaled (151391485225406937/1000000000000000000:ℚ) (621379398589,623982705440), powerIntervalFromScaled (185262839370937257/1000000000000000000:ℚ) (836383479574,839512103309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (113311505641/102789888000:ℚ) (12294930242975,12306917951471), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12359850952038,12372209299037)⟩,⟨powerIntervalFromScaled (660343579562807717/1000000000000000000:ℚ) (5429449394432,5434441488649), powerIntervalFromScaled (171203325161166903/250000000000000000:ℚ) (5728117229183,5732921964655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/10278988800:ℚ) (11423456711932,11430630078873), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11526756492248,11534484503717)⟩,⟨powerIntervalFromScaled (744116059094807717/1000000000000000000:ℚ) (6472824425921,6477062451805), powerIntervalFromScaled (192990163437241903/250000000000000000:ℚ) (6832411527794,6836328799554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17264754872652,17309283766772), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422)⟩,⟨powerIntervalFromScaled (153698812824307717/1000000000000000000:ℚ) (635366815800,638007352208), powerIntervalFromScaled (46957709419241903/250000000000000000:ℚ) (853501149060,856667687489)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12359850952038,12372209299037), powerIntervalFromScaled (113875170271/102789888000:ℚ) (12424952313173,12437683954483)⟩,⟨powerIntervalFromScaled (133840522120459753/200000000000000000:ℚ) (5536986798646,5541914210562), powerIntervalFromScaled (173460577707120011/250000000000000000:ℚ) (5839609267577,5844337992331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11526756492248,11534484503717), powerIntervalFromScaled (18396813977/17131648000:ℚ) (11630547674573,11638837390677)⟩,⟨powerIntervalFromScaled (149817453396579753/200000000000000000:ℚ) (6536565115381,6540748427701), powerIntervalFromScaled (194287939201870011/250000000000000000:ℚ) (6900135849105,6903989479821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17393187182890,17438656966422), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17522122472833,17568541363295)⟩,⟨powerIntervalFromScaled (31223373944219753/200000000000000000:ℚ) (650132150695,652811483304), powerIntervalFromScaled (47627171935820011/250000000000000000:ℚ) (871469011203,874674790659)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (113875170271/102789888000:ℚ) (12424952313173,12437683954483), powerIntervalFromScaled (57078501293/51394944000:ℚ) (12490234380106,12503341976868)⟩,⟨powerIntervalFromScaled (135641069962935799/200000000000000000:ℚ) (5646958717265,5651816734532), powerIntervalFromScaled (87876695205245241/125000000000000000:ℚ) (5953560487783,5958208217964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18396813977/17131648000:ℚ) (11630547674573,11638837390677), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11734830508308,11743689013827)⟩,⟨powerIntervalFromScaled (150834129223755799/200000000000000000:ℚ) (6601950715667,6606076931562), powerIntervalFromScaled (97806753187745241/125000000000000000:ℚ) (6969531093551,6973318476547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17522122472833,17568541363295), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17651560952799,17698937188962)⟩,⟨powerIntervalFromScaled (31729165721055799/200000000000000000:ℚ) (665690506785,668410172040), powerIntervalFromScaled (24162068209495241/125000000000000000:ℚ) (890301990615,893548300977)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (57078501293/51394944000:ℚ) (12490234380106,12503341976868), powerIntervalFromScaled (114438834901/102789888000:ℚ) (12555697206447,12569183425126)⟩,⟨powerIntervalFromScaled (27494079423272963/40000000000000000:ℚ) (5759395774680,5764179512333), powerIntervalFromScaled (712327223489500479/1000000000000000000:ℚ) (6070000970236,6074562549003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11734830508308,11743689013827), powerIntervalFromScaled (55656184057/51394944000:ℚ) (11839605241931,11849039646235)⟩,⟨powerIntervalFromScaled (30374654538836963/40000000000000000:ℚ) (6668996447647,6673063106534), powerIntervalFromScaled (787867610669300479/1000000000000000000:ℚ) (7040612444124,7044330892943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17651560952799,17698937188962), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17781502832463,17829844674293)⟩,⟨powerIntervalFromScaled (6451434426604963/40000000000000000:ℚ) (682057461007,684818963172), powerIntervalFromScaled (196194566220200479/1000000000000000000:ℚ) (910015429061,913303521812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (114438834901/102789888000:ℚ) (12555697206447,12569183425126), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12621340845689,12635208358063)⟩,⟨powerIntervalFromScaled (17416067618845317/25000000000000000:ℚ) (5874328793431,5879033191341), powerIntervalFromScaled (721783465387055777/1000000000000000000:ℚ) (6188960980342,6193431075434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55656184057/51394944000:ℚ) (11839605241931,11849039646235), powerIntervalFromScaled (232871063/214145600:ℚ) (11944872123002,11954889559972)⟩,⟨powerIntervalFromScaled (19116864614072817/25000000000000000:ℚ) (6737717753660,6741722315537), powerIntervalFromScaled (793392661838655777/1000000000000000000:ℚ) (7113395292163,7117042038929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17781502832463,17829844674293), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464)⟩,⟨powerIntervalFromScaled (4100928390342817/25000000000000000:ℚ) (699249047236,702053856394), powerIntervalFromScaled (199202902785455777/1000000000000000000:ℚ) (930625072310,933956158585)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12621340845689,12635208358063), powerIntervalFromScaled (115002499531/102789888000:ℚ) (12687165351210,12701416834360)⟩,⟨powerIntervalFromScaled (353038846337507219/500000000000000000:ℚ) (5991788789213,5996408609560), powerIntervalFromScaled (731382454984589029/1000000000000000000:ℚ) (6310470963782,6314844065097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11944872123002,11954889559972), powerIntervalFromScaled (56121926183/51394944000:ℚ) (12050631398170,12061239026121)⟩,⟨powerIntervalFromScaled (385047736749457219/500000000000000000:ℚ) (6808130294901,6812070138656), powerIntervalFromScaled (799029327253289029/1000000000000000000:ℚ) (7187895234767,7191467428550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17911948320860,17961264049464), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18042897626393,18093195543961)⟩,⟨powerIntervalFromScaled (83449910857457219/500000000000000000:ℚ) (717281739930,720131289938), powerIntervalFromScaled (202321707467489029/1000000000000000000:ℚ) (952147057059,955522305662)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (115002499531/102789888000:ℚ) (12687165351210,12701416834360), powerIntervalFromScaled (57642165923/51394944000:ℚ) (12753170776272,12767808912572)⟩,⟨powerIntervalFromScaled (89457141651153081/125000000000000000:ℚ) (6111806966027,6116336790784), powerIntervalFromScaled (2895017025742609/3906250000000000:ℚ) (6434561541953,6438831959142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56121926183/51394944000:ℚ) (12050631398170,12061239026121), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12156883313184,12168088314786)⟩,⟨powerIntervalFromScaled (96953649123478081/125000000000000000:ℚ) (6880249948775,6884122370490), powerIntervalFromScaled (3143663101148859/3906250000000000:ℚ) (7264128072219,7267622777405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18042897626393,18093195543961), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18174350956833,18225639386581)⟩,⟨powerIntervalFromScaled (21234260726040581/125000000000000000:ℚ) (736172437942,739068124369), powerIntervalFromScaled (6423472845993997/31250000000000000:ℚ) (974597897983,978018433394)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549)⟩ ![
    ⟨⟨powerIntervalFromScaled (57642165923/51394944000:ℚ) (12753170776272,12767808912572), powerIntervalFromScaled (115566164161/102789888000:ℚ) (12819357174022,12834384651131)⟩,⟨powerIntervalFromScaled (145076241752947461/200000000000000000:ℚ) (6234414711456,6238848939887), powerIntervalFromScaled (751009341191418181/1000000000000000000:ℚ) (6561263507521,6565425367595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12156883313184,12168088314786), powerIntervalFromScaled (18862556103/17131648000:ℚ) (12263628112895,12275437695095)⟩,⟨powerIntervalFromScaled (156255180873667461/200000000000000000:ℚ) (6954092806241,6957895017503), powerIntervalFromScaled (810638087500218181/1000000000000000000:ℚ) (7342109805359,7345524000018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18174350956833,18225639386581), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18306308519326,18358595805443)⟩,⟨powerIntervalFromScaled (34592018666707461/200000000000000000:ℚ) (755938448568,758881626595), powerIntervalFromScaled (208891323135318181/1000000000000000000:ℚ) (997994474942,1001461375302)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (115566164161/102789888000:ℚ) (12819357174022,12834384651131), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12885724597495,12901144108343)⟩,⟨powerIntervalFromScaled (11488282817477377/15625000000000000:ℚ) (6359643592070,6363976438248), powerIntervalFromScaled (152207513295580187/200000000000000000:ℚ) (6690607820092,6694655065046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18862556103/17131648000:ℚ) (12263628112895,12275437695095), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12370866041266,12383287435212)⟩,⟨powerIntervalFromScaled (24594867738489129/31250000000000000:ℚ) (7029675169110,7033404295321), powerIntervalFromScaled (163322094518120187/200000000000000000:ℚ) (7421856632965,7425187207226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18306308519326,18358595805443), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18438770520395,18492065027986)⟩,⟨powerIntervalFromScaled (5504937761070379/31250000000000000:ℚ) (776597471875,779589454174), powerIntervalFromScaled (42468486389500187/200000000000000000:ℚ) (1022354020368,1025868315454)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12885724597495,12901144108343), powerIntervalFromScaled (116129828791/102789888000:ℚ) (12952273099609,12968087342391)⟩,⟨powerIntervalFromScaled (745263987439417743/1000000000000000000:ℚ) (6487525348948,6491750839283), powerIntervalFromScaled (192802299215550623/250000000000000000:ℚ) (6822625602014,6826551986467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12370866041266,12383287435212), powerIntervalFromScaled (11410682087/10278988800:ℚ) (12478597341378,12491637802340)⟩,⟨powerIntervalFromScaled (792908941444517743/1000000000000000000:ℚ) (7107013547338,7110666626025), powerIntervalFromScaled (205673763121275623/250000000000000000:ℚ) (7503384949119,7506628703545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18438770520395,18492065027986), powerIntervalFromScaled (68823638339/51394944000:ℚ) (18571737165945,18626047280978)⟩,⟨powerIntervalFromScaled (179467993580717743/1000000000000000000:ℚ) (798167585332,801209639927), powerIntervalFromScaled (53976151143050623/250000000000000000:ℚ) (1047694106887,1051256776069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (116129828791/102789888000:ℚ) (12952273099609,12968087342391), powerIntervalFromScaled (58205830553/51394944000:ℚ) (13019002733170,13035214411335)⟩,⟨powerIntervalFromScaled (188855762077850101/250000000000000000:ℚ) (6618091893339,6622203864122), powerIntervalFromScaled (781524393500807311/1000000000000000000:ℚ) (6957348134286,6961147223132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/10278988800:ℚ) (12478597341378,12491637802340), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12586822255437,12600489062736)⟩,⟨powerIntervalFromScaled (199723895792825101/250000000000000000:ℚ) (7186124656291,7189698635427), powerIntervalFromScaled (828891969323907311/1000000000000000000:ℚ) (7586711340552,7589864984518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68823638339/51394944000:ℚ) (18571737165945,18626047280978), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18705208661267,18760542790515)⟩,⟨powerIntervalFromScaled (45722552598350101/250000000000000000:ℚ) (820667228818,823760576922), powerIntervalFromScaled (219577986867207311/1000000000000000000:ℚ) (1074032635156,1077644605349)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (58205830553/51394944000:ℚ) (13019002733170,13035214411335), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13153005605300,13170020285540)⟩,⟨powerIntervalFromScaled (758977968513186717/1000000000000000000:ℚ) (6663977079511,6668048232343), powerIntervalFromScaled (404638602888336723/500000000000000000:ℚ) (7323977169244,7327410196124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12586822255437,12600489062736), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12804753889886,12819695323628)⟩,⟨powerIntervalFromScaled (794010464704386717/1000000000000000000:ℚ) (7121548662261,7125187306790), powerIntervalFromScaled (426247626774986723/500000000000000000:ℚ) (7906777222392,7909572082207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18705208661267,18760542790515), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299)⟩,⟨powerIntervalFromScaled (172872549037286717/1000000000000000000:ℚ) (755375413739,758317249852), powerIntervalFromScaled (120328306483486723/500000000000000000:ℚ) (1229148370015,1233031671740)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13153005605300,13170020285540), powerIntervalFromScaled (58769495183/51394944000:ℚ) (13287733634091,13305562193000)⟩,⟨powerIntervalFromScaled (779986736296856061/1000000000000000000:ℚ) (6937211920528,6941030286678), powerIntervalFromScaled (830951357240626413/1000000000000000000:ℚ) (7614467975834,7617591297151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12804753889886,12819695323628), powerIntervalFromScaled (232871063/205579776:ℚ) (13024662865012,13040908329172)⟩,⟨powerIntervalFromScaled (806452122679656061/1000000000000000000:ℚ) (7286381163867,7289853022064), powerIntervalFromScaled (865776528782026413/1000000000000000000:ℚ) (8088728260254,8091310424239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18973667019342,19031074480299), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19244147224809,19303661892907)⟩,⟨powerIntervalFromScaled (180176766306156061/1000000000000000000:ℚ) (802810993475,805863711330), powerIntervalFromScaled (248885215836426413/1000000000000000000:ℚ) (1291495848657,1295479669418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (58769495183/51394944000:ℚ) (13287733634091,13305562193000), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13423187237973,13441840593823)⟩,⟨powerIntervalFromScaled (801578972128956293/1000000000000000000:ℚ) (7221675571952,7225213578139), powerIntervalFromScaled (26662592001429089/31250000000000000:ℚ) (7916438946630,7919222669101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13024662865012,13040908329172), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13246551087631,13264130175888)⟩,⟨powerIntervalFromScaled (819350013922456293/1000000000000000000:ℚ) (7458528877315,7461820564854), powerIntervalFromScaled (6871172038700241/7812500000000000:ℚ) (8278264126830,8280618188531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19244147224809,19303661892907), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19516650898274,19578306813469)⟩,⟨powerIntervalFromScaled (187932350164356293/1000000000000000000:ℚ) (854180088074,857348119571), powerIntervalFromScaled (8048799530435339/31250000000000000:ℚ) (1358297214865,1362383705212)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13423187237973,13441840593823), powerIntervalFromScaled (59333159813/51394944000:ℚ) (13559366833613,13578855946202)⟩,⟨powerIntervalFromScaled (411878021892224017/500000000000000000:ℚ) (7517630555633,7520859002783), powerIntervalFromScaled (438016596930614033/500000000000000000:ℚ) (8230147527081,8232560119741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13246551087631,13264130175888), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13470420451183,13489362945757)⟩,⟨powerIntervalFromScaled (416352671914474017/500000000000000000:ℚ) (7638133985467,7641231332789), powerIntervalFromScaled (446848404447714033/500000000000000000:ℚ) (8475527162463,8477636897696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19516650898274,19578306813469), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19791179650879,19855011016812)⟩,⟨powerIntervalFromScaled (98070268361724017/500000000000000000:ℚ) (909646635588,912933952641), powerIntervalFromScaled (133343413915564033/500000000000000000:ℚ) (1429708789415,1433899563478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (59333159813/51394944000:ℚ) (13559366833613,13578855946202), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (211629824801742719/250000000000000000:ℚ) (7825341671824,7828229697454), powerIntervalFromScaled (449721658319462769/500000000000000000:ℚ) (8555853250411,8557861509057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13470420451183,13489362945757), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (211629824801742719/250000000000000000:ℚ) (7825341671824,7828229697454), powerIntervalFromScaled (454168977440962769/500000000000000000:ℚ) (8680662431205,8682510772684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19791179650879,19855011016812), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (51200635772942719/250000000000000000:ℚ) (969378820387,972788898347), powerIntervalFromScaled (138131017456162769/500000000000000000:ℚ) (1505890777781,1510186880349)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T18Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T18Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T18Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T18Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T18Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T18Pack4Fast.wy smallRowParametersB2T18Pack4Fast.wz smallRowParametersB2T18Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T19Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9088388273129/8000000000000:ℚ),(2629180273129/8000000000000:ℚ),(-54107/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4495516583092,4512422403211), powerIntervalFromScaled (28611583/66920500:ℚ) (1636790785676,1650757748230)⟩,⟨powerIntervalFromScaled (81839539283687231/500000000000000000:ℚ) (697003940760,699803130849), powerIntervalFromScaled (483945712659994931/500000000000000000:ℚ) (9531057648179,9531746506266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (85843723/377904000:ℚ) (425575510336,431929988797)⟩,⟨powerIntervalFromScaled (21278775516687231/500000000000000000:ℚ) (95999172866,96672663494), powerIntervalFromScaled (353838427278044931/500000000000000000:ℚ) (6011771159254,6016376244711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (31885837/160609200:ℚ) (319427548145,324634067977)⟩,⟨powerIntervalFromScaled (15971377407137231/500000000000000000:ℚ) (62934333300,63416135150), powerIntervalFromScaled (353838427278044931/500000000000000000:ℚ) (6011771159254,6016376244711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1636790785676,1650757748230), powerIntervalFromScaled (44982853/267682000:ℚ) (223955263649,227985378938)⟩,⟨powerIntervalFromScaled (134321081385051279/250000000000000000:ℚ) (4008131737694,4013649668055), powerIntervalFromScaled (258784031948967783/250000000000000000:ℚ) (10520552075249,10521356662709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (425575510336,431929988797), powerIntervalFromScaled (3978399/1070728000:ℚ) (66705576,70544290)⟩,⟨powerIntervalFromScaled (128720436186576279/250000000000000000:ℚ) (3764614086849,3770152346312), powerIntervalFromScaled (228313337963142783/250000000000000000:ℚ) (8749883155239,8751641639564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (319427548145,324634067977), powerIntervalFromScaled (12240313/200761500:ℚ) (25839776619,26572819288)⟩,⟨powerIntervalFromScaled (128057879311626279/250000000000000000:ℚ) (3736131014326,3741670131869), powerIntervalFromScaled (225630939942642783/250000000000000000:ℚ) (8599012302984,8600965569705)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB2T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (223955263649,227985378938), powerIntervalFromScaled (12240313/133841000:ℚ) (61286262459,62769851794)⟩,⟨powerIntervalFromScaled (215497852971776071/250000000000000000:ℚ) (8036737749708,8039381323059), powerIntervalFromScaled (1091631019402734071/1000000000000000000:ℚ) (11375011968070,11377220705343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (66705576,70544290), powerIntervalFromScaled (1507084079/6424368000:ℚ) (455778739295,462435314401)⟩,⟨powerIntervalFromScaled (205506216406601071/250000000000000000:ℚ) (7494391018710,7497644416417), powerIntervalFromScaled (1068825810951334071/1000000000000000000:ℚ) (11027530383187,11029155978776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (25839776619,26572819288), powerIntervalFromScaled (257351689/803046000:ℚ) (885779157967,895916616093)⟩,⟨powerIntervalFromScaled (194669183864301071/250000000000000000:ℚ) (6920071718492,6923906424509), powerIntervalFromScaled (1066248503847034071/1000000000000000000:ℚ) (10988477218669,10990038299160)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (61286262459,62769851794), powerIntervalFromScaled (167385983/1070728000:ℚ) (192001687237,195598106324)⟩,⟨powerIntervalFromScaled (262112762634077167/250000000000000000:ℚ) (10720009797649,10721133085552), powerIntervalFromScaled (1089669323573891743/1000000000000000000:ℚ) (11344986547591,11347144256789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (455778739295,462435314401), powerIntervalFromScaled (7511550001/25697472000:ℚ) (728177763827,737189297063)⟩,⟨powerIntervalFromScaled (248572982865602167/250000000000000000:ℚ) (9916107668789,9916233375991), powerIntervalFromScaled (1050220075890291743/1000000000000000000:ℚ) (10746599761196,10747765960923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (885779157967,895916616093), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1311772548546,1324341679722)⟩,⟨powerIntervalFromScaled (233894173299127167/250000000000000000:ℚ) (9066456853026,9067793994110), powerIntervalFromScaled (1007220034023091743/1000000000000000000:ℚ) (10106276802811,10106437813728)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (192001687237,195598106324), powerIntervalFromScaled (80847089/428291200:ℚ) (286893529106,291716840011)⟩,⟨powerIntervalFromScaled (213217581397146319/200000000000000000:ℚ) (10986045207815,10987602277592), powerIntervalFromScaled (543430666041829961/500000000000000000:ℚ) (11302052001783,11304136952390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (728177763827,737189297063), powerIntervalFromScaled (16506313687/51394944000:ℚ) (889885754746,900050666185)⟩,⟨powerIntervalFromScaled (201050904873666319/200000000000000000:ℚ) (10077309524415,10077426481506), powerIntervalFromScaled (516621862212329961/500000000000000000:ℚ) (10492301126684,10493061032805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1311772548546,1324341679722), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1558198367341,1571857778289)⟩,⟨powerIntervalFromScaled (187614762631586319/200000000000000000:ℚ) (9102092899557,9103381559792), powerIntervalFromScaled (487442122976379961/500000000000000000:ℚ) (9632571201506,9633113822991)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (286893529106,291716840011), powerIntervalFromScaled (118424731/535364000:ℚ) (402169940681,408283354808)⟩,⟨powerIntervalFromScaled (532413963172660393/500000000000000000:ℚ) (10966970563837,10968496205149), powerIntervalFromScaled (1085554184219574469/1000000000000000000:ℚ) (11282083293995,11284134488664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (889885754746,900050666185), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1068886591176,1080166329392)⟩,⟨powerIntervalFromScaled (498819814443460393/500000000000000000:ℚ) (9965281808993,9965333960711), powerIntervalFromScaled (1025254961655574469/1000000000000000000:ℚ) (10373307910603,10373880882496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1558198367341,1571857778289), powerIntervalFromScaled (144618763/321218400:ℚ) (1827231634556,1841871649665)⟩,⟨powerIntervalFromScaled (460734548429810393/500000000000000000:ℚ) (8865973390275,8867579330812), powerIntervalFromScaled (958423700396074469/1000000000000000000:ℚ) (9394166932386,9395050414295)⟩⟩]))) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (402169940681,408283354808), powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936)⟩,⟨powerIntervalFromScaled (1005335752268198363/1000000000000000000:ℚ) (10078506118242,10078624892643), powerIntervalFromScaled (543736502966062769/500000000000000000:ℚ) (11311400141091,11313500912491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1068886591176,1080166329392), powerIntervalFromScaled (747574441/1606092000:ℚ) (1961521059256,1976578808717)⟩,⟨powerIntervalFromScaled (916303117490098363/1000000000000000000:ℚ) (8792919749567,8794621951717), powerIntervalFromScaled (510400670441312769/500000000000000000:ℚ) (10307159419634,10307629364033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1827231634556,1841871649665), powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805)⟩,⟨powerIntervalFromScaled (798882470281298363/1000000000000000000:ℚ) (7185951068093,7189525222229), powerIntervalFromScaled (472483418272312769/500000000000000000:ℚ) (9200694454109,9201847882349)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T19Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936), powerIntervalFromScaled (10212974/16730125:ℚ) (3494950074271,3512242111747)⟩,⟨powerIntervalFromScaled (7764657888253/10000000000000:ℚ) (6891174282169,6895036391715), powerIntervalFromScaled (269968843298797833/250000000000000000:ℚ) (11195461771424,11197367156371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1961521059256,1976578808717), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4625968216214,4642741067450)⟩,⟨powerIntervalFromScaled (132683178651/200000000000:ℚ) (5466666793989,5471636861701), powerIntervalFromScaled (247804258226422833/250000000000000000:ℚ) (9871009408157,9871202252019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3133667106605,3150785280805), powerIntervalFromScaled (674132563/803046000:ℚ) (6888590993860,6900655562834)⟩,⟨powerIntervalFromScaled (2188122218583/5000000000000:ℚ) (2963533632189,2968962122915), powerIntervalFromScaled (218500607042697833/250000000000000000:ℚ) (8202084920734,8204531454838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3494950074271,3512242111747), powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016)⟩,⟨powerIntervalFromScaled (442274496589465929/1000000000000000000:ℚ) (3009992636017,3015435645830), powerIntervalFromScaled (259404148876598929/250000000000000000:ℚ) (10557618738880,10558482124135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4625968216214,4642741067450), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8513092068306,8519528474246)⟩,⟨powerIntervalFromScaled (334594671066465929/1000000000000000000:ℚ) (1996344734720,2001190869694), powerIntervalFromScaled (231128695328023929/250000000000000000:ℚ) (8909133993837,8910682636765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6888590993860,6900655562834), powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (174563125886873929/250000000000000000:ℚ) (5894317054694,5899007307404)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB2T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016), powerIntervalFromScaled (151167271/133841000:ℚ) (12944385317013,12960152688556)⟩,⟨powerIntervalFromScaled (22326094542882217/250000000000000000:ℚ) (285759980031,287292802955), powerIntervalFromScaled (249313584840498721/250000000000000000:ℚ) (9959618343417,9959678985251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8513092068306,8519528474246), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13649809255636,13669857019456)⟩,⟨powerIntervalFromScaled (4583486270382217/250000000000000000:ℚ) (27799502465,28046787336), powerIntervalFromScaled (222295498498523721/250000000000000000:ℚ) (8412588577336,8414777024496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12214888077999,12226421057554), powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (133775086410017783/250000000000000000:ℚ) (3984177170200,3989698110157)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12944385317013,12960152688556), powerIntervalFromScaled (674132563/535364000:ℚ) (16300608613800,16338221565991)⟩,⟨powerIntervalFromScaled (52454329201005069/500000000000000000:ℚ) (362184521871,363997452431), powerIntervalFromScaled (682914654330455777/1000000000000000000:ℚ) (5704760162486,5709580410525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13649809255636,13669857019456), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16695925205051,16736341925958)⟩,⟨powerIntervalFromScaled (32548311202655069/500000000000000000:ℚ) (179438742633,180527615472), powerIntervalFromScaled (612372260468155777/1000000000000000000:ℚ) (4859047307124,4864327322464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19145456229633,19204199926672), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23230254798585,23322797579787)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296774471488794931/500000000000000000:ℚ) (4640838029739,4646202156626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16300608613800,16338221565991), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (312659569310112769/500000000000000000:ℚ) (5010987131703,5016199833282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16695925205051,16736341925958), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (292893739747562769/500000000000000000:ℚ) (4551803665347,4557197718344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23230254798585,23322797579787), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (33822739929137231/500000000000000000:ℚ) (189873616489,191009563191), powerIntervalFromScaled (405293387965992781/500000000000000000:ℚ) (7341425859998,7344840766213)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB2T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T19Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T19Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4495516583092,4512422403211), powerIntervalFromScaled (829583349/1070728000:ℚ) (5807045730033,5821882518253)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (291094125912762769/500000000000000000:ℚ) (4510703742667,4516110729397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3069872444446,3086940199402)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (163553644137794931/500000000000000000:ℚ) (1930947711295,1935732108873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (322836769/535364000:ℚ) (3404952468054,3422218348051)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171110917402662769/500000000000000000:ℚ) (2063676142396,2068582470200)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5807045730033,5821882518253), powerIntervalFromScaled (461763727/535364000:ℚ) (7297792078448,7308593026666)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72338944992392783/250000000000000000:ℚ) (1612095363459,1616528670864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3069872444446,3086940199402), powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779)⟩,⟨powerIntervalFromScaled (14614333099351279/250000000000000000:ℚ) (153164907499,154131059468), powerIntervalFromScaled (140768277132067783/250000000000000000:ℚ) (4294441263319,4299906901489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3404952468054,3422218348051), powerIntervalFromScaled (120138137/160609200:ℚ) (5388021374138,5403687247463)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132391276541867783/250000000000000000:ℚ) (3923671541754,3929199115596)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7297792078448,7308593026666), powerIntervalFromScaled (3788053921/4282912000:ℚ) (7698781827953,7708240254797)⟩,⟨powerIntervalFromScaled (24361092896701071/250000000000000000:ℚ) (324904128988,326583827318), powerIntervalFromScaled (204057584571918553/1000000000000000000:ℚ) (964193972366,967593619511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4965112718506,4981460319029)⟩,⟨powerIntervalFromScaled (92530591290901071/250000000000000000:ℚ) (2315979093951,2321082373413), powerIntervalFromScaled (479090822999818553/1000000000000000000:ℚ) (3385879950956,3391402101020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5388021374138,5403687247463), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5959419007422,5973918624551)⟩,⟨powerIntervalFromScaled (67719133652851071/250000000000000000:ℚ) (1462886786611,1467124165530), powerIntervalFromScaled (395034655002918553/1000000000000000000:ℚ) (2548993803084,2554242043434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3788053921/4282912000:ℚ) (7698781827953,7708240254797), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8111168413583,8119144246308)⟩,⟨powerIntervalFromScaled (12031318262479091/100000000000000000:ℚ) (443096882184,445179730325), powerIntervalFromScaled (43642947734879081/200000000000000000:ℚ) (1064233556235,1067827299345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4965112718506,4981460319029), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5402283105378,5417923205680)⟩,⟨powerIntervalFromScaled (39043528668759091/100000000000000000:ℚ) (2505437216407,2510660889526), powerIntervalFromScaled (98316329923819081/200000000000000000:ℚ) (3516591472071,3522126045488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5959419007422,5973918624551), powerIntervalFromScaled (878544601/1070728000:ℚ) (6561457404145,6574450612171)⟩,⟨powerIntervalFromScaled (27478254603849091/100000000000000000:ℚ) (1494037095098,1498317198007), powerIntervalFromScaled (78430204145499081/200000000000000000:ℚ) (2521657285279,2526890239184)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8111168413583,8119144246308), powerIntervalFromScaled (7857940157/8565824000:ℚ) (8321646911298,8328827913242)⟩,⟨powerIntervalFromScaled (153834184353883611/1000000000000000000:ℚ) (636190556028,638833270354), powerIntervalFromScaled (200592199803307863/1000000000000000000:ℚ) (940192734290,943543544698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5402283105378,5417923205680), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5628218944344,5643427509749)⟩,⟨powerIntervalFromScaled (422374224703183611/1000000000000000000:ℚ) (2812804712535,2818178458865), powerIntervalFromScaled (471480730623807863/1000000000000000000:ℚ) (3307025229372,3312536230312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6561457404145,6574450612171), powerIntervalFromScaled (431016251/513949440:ℚ) (6874023586740,6886131081799)⟩,⟨powerIntervalFromScaled (298103867498183611/1000000000000000000:ℚ) (1684332404675,1688852965277), powerIntervalFromScaled (355563300747107863/1000000000000000000:ℚ) (2183158624728,2188163687776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (7857940157/8565824000:ℚ) (8321646911298,8328827913242), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8534988191679,8541338144405)⟩,⟨powerIntervalFromScaled (156330098759733143/1000000000000000000:ℚ) (651439394925,654122137795), powerIntervalFromScaled (1255334919578431/6250000000000000:ℚ) (941996331416,945350843523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5628218944344,5643427509749), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5859071657348,5873795404132)⟩,⟨powerIntervalFromScaled (423084372787033143/1000000000000000000:ℚ) (2819767481030,2825144019200), powerIntervalFromScaled (2938727398924681/6250000000000000:ℚ) (3293775855498,3299284707272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6874023586740,6886131081799), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7194317124910,7205447994662)⟩,⟨powerIntervalFromScaled (289919113734033143/1000000000000000000:ℚ) (1616716431686,1621155464491), powerIntervalFromScaled (2160099497427181/6250000000000000:ℚ) (2093867883384,2098800120950)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8534988191679,8541338144405), powerIntervalFromScaled (15997712629/17131648000:ℚ) (8642733760409,8648654483841)⟩,⟨powerIntervalFromScaled (167045225915091117/1000000000000000000:ℚ) (718201593716,721053407491), powerIntervalFromScaled (94658894863027073/500000000000000000:ℚ) (863463501357,866651866828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5859071657348,5873795404132), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5976345623847,5990806650905)⟩,⟨powerIntervalFromScaled (432830009208691117/1000000000000000000:ℚ) (2915875323983,2921287781488), powerIntervalFromScaled (228454721579577073/500000000000000000:ℚ) (3157712962529,3163195043284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7194317124910,7205447994662), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7357368389672,7367976262729)⟩,⟨powerIntervalFromScaled (295113048026291117/1000000000000000000:ℚ) (1659521737585,1664012866639), powerIntervalFromScaled (161692448201477073/500000000000000000:ℚ) (1898696086722,1903448816048)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (15997712629/17131648000:ℚ) (8642733760409,8648654483841), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8751196681158,8756678973804)⟩,⟨powerIntervalFromScaled (83055843662472933/500000000000000000:ℚ) (712302436923,715139701887), powerIntervalFromScaled (187775700800397991/1000000000000000000:ℚ) (853132453389,856298180670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5976345623847,5990806650905), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6094853322918,6109037916380)⟩,⟨powerIntervalFromScaled (215437896533672933/500000000000000000:ℚ) (2896520918238,2901926530825), powerIntervalFromScaled (454414514456597991/1000000000000000000:ℚ) (3132369894684,3137846025374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7357368389672,7367976262729), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7522359528512,7532420970332)⟩,⟨powerIntervalFromScaled (144268743836072933/500000000000000000:ℚ) (1605390408606,1609815373221), powerIntervalFromScaled (316312237874097991/1000000000000000000:ℚ) (1837899047380,1842589823910)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8751196681158,8756678973804), powerIntervalFromScaled (952094167/1007744000:ℚ) (8860377500164,8865412112034)⟩,⟨powerIntervalFromScaled (16454224037605097/100000000000000000:ℚ) (702420111289,705232838489), powerIntervalFromScaled (4639999475540297/25000000000000000:ℚ) (838624428681,841758045820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6094853322918,6109037916380), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6214596233976,6228490550931)⟩,⟨powerIntervalFromScaled (42823439648635097/100000000000000000:ℚ) (2870426484950,2875822560518), powerIntervalFromScaled (11280857871140297/25000000000000000:ℚ) (3100161013237,3105629136216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7522359528512,7532420970332), powerIntervalFromScaled (267237269/302323200:ℚ) (7689293168980,7698784513480)⟩,⟨powerIntervalFromScaled (28120500023145097/100000000000000000:ℚ) (1545710815646,1550059642676), powerIntervalFromScaled (7712092357155297/25000000000000000:ℚ) (1771348491804,1775967975277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (952094167/1007744000:ℚ) (8860377500164,8865412112034), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8970276760899,8974854393718)⟩,⟨powerIntervalFromScaled (162340491287029061/1000000000000000000:ℚ) (688631197014,691409335255), powerIntervalFromScaled (182794731492534071/1000000000000000000:ℚ) (820036780784,823128704415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6214596233976,6228490550931), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069)⟩,⟨powerIntervalFromScaled (424909341251929061/1000000000000000000:ℚ) (2837685981936,2843069585980), powerIntervalFromScaled (447372858111334071/1000000000000000000:ℚ) (3061196137764,3066653899647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7689293168980,7698784513480), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7858171915058,7867069266439)⟩,⟨powerIntervalFromScaled (273119004014929061/1000000000000000000:ℚ) (1480744690926,1485006683633), powerIntervalFromScaled (299903164610934071/1000000000000000000:ℚ) (1699315410579,1703853477537)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8970276760899,8974854393718), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9080895004098,9085006311521)⟩,⟨powerIntervalFromScaled (39877557504152167/250000000000000000:ℚ) (671035351672,673768745359), powerIntervalFromScaled (179364284548163523/1000000000000000000:ℚ) (797488876978,800529369560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069), powerIntervalFromScaled (3348482369/4111595520:ℚ) (6457793551102,6471065274632)⟩,⟨powerIntervalFromScaled (105226083426377167/250000000000000000:ℚ) (2798410456774,2803778349148), powerIntervalFromScaled (442834378170563523/1000000000000000000:ℚ) (3015602057410,3021046746883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7858171915058,7867069266439), powerIntervalFromScaled (7726969997/8565824000:ℚ) (8028998347603,8037277582154)⟩,⟨powerIntervalFromScaled (66070775738327167/250000000000000000:ℚ) (1410784314240,1414947987322), powerIntervalFromScaled (290574769132263523/1000000000000000000:ℚ) (1622100156665,1626545834691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9080895004098,9085006311521), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9192232767787,9195868355612)⟩,⟨powerIntervalFromScaled (15605545114550471/100000000000000000:ℚ) (649755767711,652434117700), powerIntervalFromScaled (87656605067984799/500000000000000000:ℚ) (771122607098,774101737383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3348482369/4111595520:ℚ) (6457793551102,6471065274632), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6581250857974,6594190010960)⟩,⟨powerIntervalFromScaled (41622328561070471/100000000000000000:ℚ) (2752728261264,2758076834338), powerIntervalFromScaled (218811677717784799/500000000000000000:ℚ) (2963522786233,2968951273443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (8028998347603,8037277582154), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8201775024785,8209411792647)⟩,⟨powerIntervalFromScaled (25470110744200471/100000000000000000:ℚ) (1336154559614,1340207578949), powerIntervalFromScaled (140251437892734799/500000000000000000:ℚ) (1540034296592,1544375702926)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9192232767787,9195868355612), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9417068995369,9419724771022)⟩,⟨powerIntervalFromScaled (140752002906382431/1000000000000000000:ℚ) (558190212775,560619246206), powerIntervalFromScaled (176574673041091743/1000000000000000000:ℚ) (779302308959,782300619238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6581250857974,6594190010960), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6831889936199,6844120772847)⟩,⟨powerIntervalFromScaled (398312402723882431/1000000000000000000:ℚ) (2580180950759,2585446092035), powerIntervalFromScaled (437672864022391743/1000000000000000000:ℚ) (2964016208370,2969444855513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8201775024785,8209411792647), powerIntervalFromScaled (397992053/428291200:ℚ) (8553189234845,8559467123811)⟩,⟨powerIntervalFromScaled (226777767627482431/1000000000000000000:ℚ) (1126259419249,1129966291277), powerIntervalFromScaled (275620447341291743/1000000000000000000:ℚ) (1500746683705,1505035860300)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9417068995369,9419724771022), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875399075656,9875980413945)⟩,⟨powerIntervalFromScaled (21532309918466319/200000000000000000:ℚ) (376257746593,378119430931), powerIntervalFromScaled (172536637593274469/1000000000000000000:ℚ) (753216271771,756152956003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6831889936199,6844120772847), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7348105406688,7358743447938)⟩,⟨powerIntervalFromScaled (71877049238606319/200000000000000000:ℚ) (2217781976861,2222813786280), powerIntervalFromScaled (431054543510274469/1000000000000000000:ℚ) (2898289531677,2903695777817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8553189234845,8559467123811), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9279530728810,9282788900216)⟩,⟨powerIntervalFromScaled (33396140193046319/200000000000000000:ℚ) (717793350351,720644159655), powerIntervalFromScaled (258924613645674469/1000000000000000000:ℚ) (1368889231594,1372991540021)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875399075656,9875980413945), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (31280378334798363/1000000000000000000:ℚ) (61023152151,61493176197), powerIntervalFromScaled (70075046217312769/500000000000000000:ℚ) (554680757660,557099806432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7348105406688,7358743447938), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (196439729665712769/500000000000000000:ℚ) (2528553877682,2533790730021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9279530728810,9282788900216), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (31280378334798363/1000000000000000000:ℚ) (61023152151,61493176197), powerIntervalFromScaled (99868463559612769/500000000000000000:ℚ) (934299022292,937637700027)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1592607983459/10000000000000:ℚ) (669491637312,672221072530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036)⟩,⟨powerIntervalFromScaled (102194390241/2500000000000:ℚ) (90474899306,91117759655), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3026903284833/10000000000000:ℚ) (1722608307917,1727173196064)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13391050360231,13409507440508)⟩,⟨powerIntervalFromScaled (61958119495891117/1000000000000000000:ℚ) (166852700890,167883569340), powerIntervalFromScaled (154403225559734071/1000000000000000000:ℚ) (639656928995,642308790586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11518314927778,11525997448941)⟩,⟨powerIntervalFromScaled (33947773596965929/1000000000000000000:ℚ) (68833167987,69350778839), powerIntervalFromScaled (137081768214208883/1000000000000000000:ℚ) (536901539824,539269486051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15223322394774,15253529223603)⟩,⟨powerIntervalFromScaled (204509308340591117/1000000000000000000:ℚ) (967336867890,970742842878), powerIntervalFromScaled (338805403869234071/1000000000000000000:ℚ) (2033427934788,2038307637235)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13391050360231,13409507440508), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13663791999433,13683926387195)⟩,⟨powerIntervalFromScaled (94188949223333143/1000000000000000000:ℚ) (309056345633,310677490511), powerIntervalFromScaled (228173307784139/1562500000000000:ℚ) (589270916234,591786946653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11518314927778,11525997448941), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11853126486970,11862635532581)⟩,⟨powerIntervalFromScaled (112806776498597/3125000000000000:ℚ) (75344862184,75901115219), powerIntervalFromScaled (93084594021966857/1000000000000000000:ℚ) (303738201428,305339425126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15223322394774,15253529223603), powerIntervalFromScaled (15898569661/12848736000:ℚ) (15707064035520,15740553173155)⟩,⟨powerIntervalFromScaled (277416152677633143/1000000000000000000:ℚ) (1515158403941,1519466917619), powerIntervalFromScaled (549521243090389/1562500000000000:ℚ) (2148281021362,2153258305520)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13663791999433,13683926387195), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13939440525690,13961296351375)⟩,⟨powerIntervalFromScaled (97716175621383611/1000000000000000000:ℚ) (326238751893,327923327196), powerIntervalFromScaled (152458676299107863/1000000000000000000:ℚ) (627836488927,630457040661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11853126486970,11862635532581), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12193010294538,12204419416127)⟩,⟨powerIntervalFromScaled (23229017225692137/1000000000000000000:ℚ) (39381355857,39710848145), powerIntervalFromScaled (83350375624916389/1000000000000000000:ℚ) (258167574207,259592052928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/12848736000:ℚ) (15707064035520,15740553173155), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16198807021714,16235705280060)⟩,⟨powerIntervalFromScaled (302043379230083611/1000000000000000000:ℚ) (1717192566979,1721751261608), powerIntervalFromScaled (379899569167607863/1000000000000000000:ℚ) (2406574815546,2411738464661)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13939440525690,13961296351375), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14078355900104,14101089096342)⟩,⟨powerIntervalFromScaled (112537370134369759/1000000000000000000:ℚ) (401601415268,403548912007), powerIntervalFromScaled (28564366220779081/200000000000000000:ℚ) (570312384954,572775652025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12193010294538,12204419416127), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12364856833796,12377243827135)⟩,⟨powerIntervalFromScaled (5912539163360919/200000000000000000:ℚ) (56156092578,56595706761), powerIntervalFromScaled (62105652980830241/1000000000000000000:ℚ) (167437744279,168471339976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16198807021714,16235705280060), powerIntervalFromScaled (32495752511/25697472000:ℚ) (16447683393298,16486334206319)⟩,⟨powerIntervalFromScaled (338474019736769759/1000000000000000000:ℚ) (2030501568492,2035378659274), powerIntervalFromScaled (76269268420319081/200000000000000000:ℚ) (2420074987982,2425247188692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14078355900104,14101089096342), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14217999227254,14241620949571)⟩,⟨powerIntervalFromScaled (22620256372511407/200000000000000000:ℚ) (404566525427,406523901069), powerIntervalFromScaled (144193590416971391/1000000000000000000:ℚ) (578392096910,580877965045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12364856833796,12377243827135), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12537974474088,12551358028360)⟩,⟨powerIntervalFromScaled (24832701704128609/1000000000000000000:ℚ) (43447001349,43804033186), powerIntervalFromScaled (11649724953648593/200000000000000000:ℚ) (152360805283,153323099452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/25697472000:ℚ) (16447683393298,16486334206319), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16698565327745,16739000924285)⟩,⟨powerIntervalFromScaled (70006806236391407/200000000000000000:ℚ) (2133378647065,2138343802740), powerIntervalFromScaled (393931587888371391/1000000000000000000:ℚ) (2538525699634,2543768138682)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (27/64:ℚ) (1590894839442,1604684416799)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14217999227254,14241620949571), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14358370913951,14382892358538)⟩,⟨powerIntervalFromScaled (113151265727393569/1000000000000000000:ℚ) (404829683227,406787934047), powerIntervalFromScaled (145052883537763913/1000000000000000000:ℚ) (583471887329,585971877612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12537974474088,12551358028360), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12712364216173,12726763119930)⟩,⟨powerIntervalFromScaled (20560040323036087/1000000000000000000:ℚ) (32906413289,33190701580), powerIntervalFromScaled (54851209589206431/1000000000000000000:ℚ) (139464194526,140363714294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16698565327745,16739000924285), powerIntervalFromScaled (10987164879/8565824000:ℚ) (16951454544326,16993707326500)⟩,⟨powerIntervalFromScaled (361207875776493569/1000000000000000000:ℚ) (2234354721798,2239399044733), powerIntervalFromScaled (406134380333963913/1000000000000000000:ℚ) (2655094707948,2660398140348)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1590894839442,1604684416799), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14358370913951,14382892358538), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14499471365350,14524903768917)⟩,⟨powerIntervalFromScaled (11268469865069091/100000000000000000:ℚ) (402375410104,404325488751), powerIntervalFromScaled (72698378371332551/500000000000000000:ℚ) (585508710340,588014344348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12712364216173,12726763119930), powerIntervalFromScaled (567930197/503872000:ℚ) (12888027055068,12903460195738)⟩,⟨powerIntervalFromScaled (8373800287617449/500000000000000000:ℚ) (24332928748,24554297961), powerIntervalFromScaled (5191597112710909/100000000000000000:ℚ) (128620703158,129466051657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/8565824000:ℚ) (16951454544326,16993707326500), powerIntervalFromScaled (331943657/256974720:ℚ) (17206352751579,17250455293826)⟩,⟨powerIntervalFromScaled (37199306168819091/100000000000000000:ℚ) (2333226679542,2338341857157), powerIntervalFromScaled (208975954616782551/500000000000000000:ℚ) (2769569771044,2774925598320)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (29/64:ℚ) (1852441026824,1867162905254)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14499471365350,14524903768917), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14641300984959,14667655624593)⟩,⟨powerIntervalFromScaled (55849521436205837/500000000000000000:ℚ) (397206342200,399139134927), powerIntervalFromScaled (145222354876018553/1000000000000000000:ℚ) (584475412317,586978184552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12888027055068,12903460195738), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13064963980117,13081450343511)⟩,⟨powerIntervalFromScaled (13398173232181447/1000000000000000000:ℚ) (17521711560,17689854829), powerIntervalFromScaled (24722694077894163/500000000000000000:ℚ) (119714674722,120514501098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17206352751579,17250455293826), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17463261647455,17509246695598)⟩,⟨powerIntervalFromScaled (191193590747655837/500000000000000000:ℚ) (2429802259378,2434980551440), powerIntervalFromScaled (429381461976518553/1000000000000000000:ℚ) (2881749079996,2887149337423)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1852441026824,1867162905254), powerIntervalFromScaled (59/128:ℚ) (1921133519091,1936070327854)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14641300984959,14667655624593), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14712489358492,14739309357645)⟩,⟨powerIntervalFromScaled (59055691847066137/500000000000000000:ℚ) (431214672490,433259387574), powerIntervalFromScaled (17167876701323043/125000000000000000:ℚ) (538408068578,540780379046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13064963980117,13081450343511), powerIntervalFromScaled (77986081233/68526592000:ℚ) (13153910532587,13170930657633)⟩,⟨powerIntervalFromScaled (2436857048826957/125000000000000000:ℚ) (30428360285,30694855918), powerIntervalFromScaled (19761158395033863/500000000000000000:ℚ) (86094538038,86712749261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17463261647455,17509246695598), powerIntervalFromScaled (67087344589/51394944000:ℚ) (17592470631374,17639409265455)⟩,⟨powerIntervalFromScaled (200153724971866137/500000000000000000:ℚ) (2599222861681,2604498042647), powerIntervalFromScaled (53419125548948043/125000000000000000:ℚ) (2861736043856,2867128864128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1921133519091,1936070327854), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14712489358492,14739309357645), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14783860174654,14811148367675)⟩,⟨powerIntervalFromScaled (7331917352967147/62500000000000000:ℚ) (426919329573,428950138869), powerIntervalFromScaled (136780530953127021/1000000000000000000:ℚ) (535166069691,537528980552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77986081233/68526592000:ℚ) (13153910532587,13170930657633), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13243175975067,13260734644888)⟩,⟨powerIntervalFromScaled (18260841325572979/1000000000000000000:ℚ) (27636523849,27882605675), powerIntervalFromScaled (2409200308939103/62500000000000000:ℚ) (82986683432,83587202580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67087344589/51394944000:ℚ) (17592470631374,17639409265455), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17722182919452,17770083389778)⟩,⟨powerIntervalFromScaled (25331800308479647/62500000000000000:ℚ) (2647155495906,2652455022631), powerIntervalFromScaled (432674033163427021/1000000000000000000:ℚ) (2914329032694,2919740950459)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (61/128:ℚ) (2062506439768,2077849626515)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14783860174654,14811148367675), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14855413483428,14883172709672)⟩,⟨powerIntervalFromScaled (23275798586585993/200000000000000000:ℚ) (421938741928,423953345289), powerIntervalFromScaled (8505424095221349/62500000000000000:ℚ) (531176161829,533527463950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13243175975067,13260734644888), powerIntervalFromScaled (235453392581/205579776000:ℚ) (13332760429659,13350862439543)⟩,⟨powerIntervalFromScaled (1071515093084901/62500000000000000:ℚ) (25185767958,25413578501), powerIntervalFromScaled (7537885405154007/200000000000000000:ℚ) (80283255746,80868242052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17722182919452,17770083389778), powerIntervalFromScaled (13510617343/10278988800:ℚ) (17852398721016,17901269299061)⟩,⟨powerIntervalFromScaled (82042253482545993/200000000000000000:ℚ) (2694411932729,2699734182441), powerIntervalFromScaled (27368527778902599/62500000000000000:ℚ) (2966244827270,2971674195239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2062506439768,2077849626515), powerIntervalFromScaled (31/64:ℚ) (2135192637592,2150726796246)⟩ ![
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14855413483428,14883172709672), powerIntervalFromScaled (20694917879/17131648000:ℚ) (14927149334696,14955382438516)⟩,⟨powerIntervalFromScaled (57658019128467413/500000000000000000:ℚ) (416279343961,418275424877), powerIntervalFromScaled (16907681893175301/125000000000000000:ℚ) (526441958840,528779427975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235453392581/205579776000:ℚ) (13332760429659,13350862439543), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13422664018125,13441314175490)⟩,⟨powerIntervalFromScaled (2018171394649699/125000000000000000:ℚ) (23056196855,23267837929), powerIntervalFromScaled (18474633559982587/500000000000000000:ℚ) (77973710394,78545317987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13510617343/10278988800:ℚ) (17852398721016,17901269299061), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17983118244757,18032967223102)⟩,⟨powerIntervalFromScaled (207507281007867413/500000000000000000:ℚ) (2740971573247,2746314990443), powerIntervalFromScaled (55377491700500301/125000000000000000:ℚ) (3017461865040,3022907107937)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2135192637592,2150726796246), powerIntervalFromScaled (63/128:ℚ) (2209215771565,2224932445168)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (14927149334696,14955382438516), powerIntervalFromScaled (41483779863/34263296000:ℚ) (14999067778240,15027777608979)⟩,⟨powerIntervalFromScaled (7132595410028113/62500000000000000:ℚ) (409948814527,411924038759), powerIntervalFromScaled (16788027793660969/125000000000000000:ℚ) (520968191198,523289586264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13422664018125,13441314175490), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13512886861889,13532089986256)⟩,⟨powerIntervalFromScaled (1908067490376531/125000000000000000:ℚ) (21229059602,21426590562), powerIntervalFromScaled (2270437818540637/62500000000000000:ℚ) (76048843026,76609221280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17983118244757,18032967223102), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18114341698732,18165177391012)⟩,⟨powerIntervalFromScaled (26232401097909363/62500000000000000:ℚ) (2786814358279,2792177453634), powerIntervalFromScaled (56005525069073469/125000000000000000:ℚ) (3067959116161,3073418729653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2209215771565,2224932445168), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (14999067778240,15027777608979), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (28198793722626071/250000000000000000:ℚ) (402956113671,404908127965), powerIntervalFromScaled (26642954845737303/200000000000000000:ℚ) (514760730695,517063792077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13512886861889,13532089986256), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (2900410568802697/200000000000000000:ℚ) (19686986323,19872423647), powerIntervalFromScaled (8955729186148929/250000000000000000:ℚ) (74500877638,75052171922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18114341698732,18165177391012), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (106080641734926071/250000000000000000:ℚ) (2831920755387,2837302104643), powerIntervalFromScaled (90593789955677303/200000000000000000:ℚ) (3117716070966,3123188620565)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (65/128:ℚ) (2361283945311,2377339358291)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (41671668073/34263296000:ℚ) (15143452640789,15173124493307)⟩,⟨powerIntervalFromScaled (111336704279182221/1000000000000000000:ℚ) (395311524348,397237955231), powerIntervalFromScaled (32998200575892783/250000000000000000:ℚ) (507826618464,510109066352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13694290799310,13714614364503)⟩,⟨powerIntervalFromScaled (3464552644207217/250000000000000000:ℚ) (18414245460,18589563891), powerIntervalFromScaled (35437273891717779/1000000000000000000:ℚ) (73323547408,73867900188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18378301226486,18431135371473)⟩,⟨powerIntervalFromScaled (428826746942182221/1000000000000000000:ℚ) (2876271746729,2881669989550), powerIntervalFromScaled (114448472530042783/250000000000000000:ℚ) (3166712728200,3172196848140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2361283945311,2377339358291), powerIntervalFromScaled (33/64:ℚ) (2439334439405,2455545623820)⟩ ![
    ⟨⟨powerIntervalFromScaled (41671668073/34263296000:ℚ) (15143452640789,15173124493307), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15215919158863,15246076316177)⟩,⟨powerIntervalFromScaled (5487291981317121/50000000000000000:ℚ) (387026699662,388925152345), powerIntervalFromScaled (130638002388923841/1000000000000000000:ℚ) (500174096616,502433629391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13694290799310,13714614364503), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13785472134131,13806363197206)⟩,⟨powerIntervalFromScaled (13333309508176159/1000000000000000000:ℚ) (17397014858,17564150267), powerIntervalFromScaled (1758517226077879/50000000000000000:ℚ) (72512166078,73051718351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18378301226486,18431135371473), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18511037713258,18564883638845)⟩,⟨powerIntervalFromScaled (21661534909802121/50000000000000000:ℚ) (2919848817623,2925262656434), powerIntervalFromScaled (462518734655723841/1000000000000000000:ℚ) (3214929583971,3220423976060)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2439334439405,2455545623820), powerIntervalFromScaled (67/128:ℚ) (2518732780460,2535090373222)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15215919158863,15246076316177), powerIntervalFromScaled (41859556283/34263296000:ℚ) (15288568467352,15319213798677)⟩,⟨powerIntervalFromScaled (54011154794214141/500000000000000000:ℚ) (378114716285,379982773699), powerIntervalFromScaled (25830014894087511/200000000000000000:ℚ) (491812643840,494046936515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13785472134131,13806363197206), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13876973206581,13898436635175)⟩,⟨powerIntervalFromScaled (2585528375952489/200000000000000000:ℚ) (16623655714,16784509785), powerIntervalFromScaled (17511196442385859/500000000000000000:ℚ) (72063687871,72600580852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18511037713258,18564883638845), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18644278956259,18699145059738)⟩,⟨powerIntervalFromScaled (218767082513964141/500000000000000000:ℚ) (2962633945837,2968062144633), powerIntervalFromScaled (93428640115307511/200000000000000000:ℚ) (3262347621345,3267851053793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2518732780460,2535090373222), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (41859556283/34263296000:ℚ) (15288568467352,15319213798677), powerIntervalFromScaled (616963241/503872000:ℚ) (15361400615546,15392536995043)⟩,⟨powerIntervalFromScaled (106165846472001103/1000000000000000000:ℚ) (368590134845,370425356822), powerIntervalFromScaled (6376436129230313/50000000000000000:ℚ) (482753015356,484959718092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13876973206581,13898436635175), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13968794136414,13990834810119)⟩,⟨powerIntervalFromScaled (632074795389687/50000000000000000:ℚ) (16084974896,16241421616), powerIntervalFromScaled (34993679605098897/1000000000000000000:ℚ) (71976754163,72513131174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18644278956259,18699145059738), powerIntervalFromScaled (1017399767/755808000:ℚ) (18778025160447,18833919859888)⟩,⟨powerIntervalFromScaled (441736895362701103/1000000000000000000:ℚ) (3004609591506,3010050974650), powerIntervalFromScaled (23583350453455313/50000000000000000:ℚ) (3308948300563,3314459606795)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (69/128:ℚ) (2681583519825,2698204962557)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15361400615546,15392536995043), powerIntervalFromScaled (42047444493/34263296000:ℚ) (15434415652639,15466045959403)⟩,⟨powerIntervalFromScaled (104176186132009667/1000000000000000000:ℚ) (358469068205,360268990855), powerIntervalFromScaled (31443413676178889/250000000000000000:ℚ) (473007287694,475184024405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13968794136414,13990834810119), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14060935043054,14083557853392)⟩,⟨powerIntervalFromScaled (3118788974096111/250000000000000000:ℚ) (15774458625,15928352400), powerIntervalFromScaled (35084461781190333/1000000000000000000:ℚ) (72251725540,72789734020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18778025160447,18833919859888), powerIntervalFromScaled (23138685073/17131648000:ℚ) (18912276530172,18969208264368)⟩,⟨powerIntervalFromScaled (445838640622109667/1000000000000000000:ℚ) (3045758687678,3051212138664), powerIntervalFromScaled (119022471300303889/250000000000000000:ℚ) (3354713549842,3360231627283)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2681583519825,2698204962557), powerIntervalFromScaled (35/64:ℚ) (2765041092175,2781779543939)⟩ ![
    ⟨⟨powerIntervalFromScaled (42047444493/34263296000:ℚ) (15434415652639,15466045959403), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15507613627724,15539740745785)⟩,⟨powerIntervalFromScaled (102053067873442909/1000000000000000000:ℚ) (347769258793,349531394087), powerIntervalFromScaled (4955383305254183/40000000000000000:ℚ) (462588908860,464733275915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14060935043054,14083557853392), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14153396045603,14176605895993)⟩,⟨powerIntervalFromScaled (497156093913817/40000000000000000:ℚ) (15688459885,15841644980), powerIntervalFromScaled (35294993085057091/1000000000000000000:ℚ) (72890698347,73432491893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (18912276530172,18969208264368), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19047033269180,19105010497594)⟩,⟨powerIntervalFromScaled (449839155626742909/1000000000000000000:ℚ) (3086064631398,3091529091615), powerIntervalFromScaled (19216462312490183/40000000000000000:ℚ) (3399625756697,3405149565537)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2765041092175,2781779543939), powerIntervalFromScaled (71/128:ℚ) (2849856861382,2866702093786)⟩ ![
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15507613627724,15539740745785), powerIntervalFromScaled (42235332703/34263296000:ℚ) (15580994589802,15613621408106)⟩,⟨powerIntervalFromScaled (49898117179123283/500000000000000000:ℚ) (336510166319,338232001935), powerIntervalFromScaled (4874448875484697/40000000000000000:ℚ) (451512754532,453622319590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14153396045603,14176605895993), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14246177262834,14269979068568)⟩,⟨powerIntervalFromScaled (500120482667303/40000000000000000:ℚ) (15826323960,15980644793), powerIntervalFromScaled (17812761926926717/500000000000000000:ℚ) (73897505342,74445245707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19047033269180,19105010497594), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19182295580616,19241326783327)⟩,⟨powerIntervalFromScaled (226869099251923283/500000000000000000:ℚ) (3125511275364,3130985742824), powerIntervalFromScaled (19385270376368697/40000000000000000:ℚ) (3443667759780,3449196321732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2849856861382,2866702093786), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (42235332703/34263296000:ℚ) (15580994589802,15613621408106), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15654558587776,15687688000183)⟩,⟨powerIntervalFromScaled (3043919734843533/31250000000000000:ℚ) (324713067561,326392067039), powerIntervalFromScaled (59851645808556621/500000000000000000:ℚ) (439795191083,441867492069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14246177262834,14269979068568), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14339278813202,14363677501414)⟩,⟨powerIntervalFromScaled (6348879129893379/500000000000000000:ℚ) (16190441220,16347752965), powerIntervalFromScaled (1127384411931467/31250000000000000:ℚ) (75277700703,75833559663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19182295580616,19241326783327), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19318063667029,19378157344680)⟩,⟨powerIntervalFromScaled (14297985331137283/31250000000000000:ℚ) (3164082920041,3169566448100), powerIntervalFromScaled (244375113033406621/500000000000000000:ℚ) (3486822841205,3492355238231)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15654558587776,15687688000183), powerIntervalFromScaled (21258582509/17131648000:ℚ) (15802235886546,15836379188346)⟩,⟨powerIntervalFromScaled (21211552278331509/250000000000000000:ℚ) (265014958442,266466722166), powerIntervalFromScaled (124854375753397619/1000000000000000000:ℚ) (467928103748,470089103304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14339278813202,14363677501414), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14526443385561,14552050667362)⟩,⟨powerIntervalFromScaled (3578476345002381/1000000000000000000:ℚ) (2510626935,2542140971), powerIntervalFromScaled (11670442086018491/250000000000000000:ℚ) (109998456494,110747472775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19318063667029,19378157344680), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19591117972014,19653362183460)⟩,⟨powerIntervalFromScaled (112799179259656509/250000000000000000:ℚ) (3099780863369,3105248888839), powerIntervalFromScaled (506552675264797619/1000000000000000000:ℚ) (3675332210714,3680872063583)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (21258582509/17131648000:ℚ) (15802235886546,15836379188346), powerIntervalFromScaled (10676263307/8565824000:ℚ) (15950645913353,15985814738724)⟩,⟨powerIntervalFromScaled (494288845225113/6250000000000000:ℚ) (238966495822,240312975444), powerIntervalFromScaled (11990041214837399/100000000000000000:ℚ) (440861452190,442937163393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14526443385561,14552050667362), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14714890703933,14741726429277)⟩,⟨powerIntervalFromScaled (450841879632601/100000000000000000:ℚ) (3527214876,3569662748), powerIntervalFromScaled (18942591743157/390625000000000:ℚ) (116336716151,117119018218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19591117972014,19653362183460), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19866197792724,19930626785982)⟩,⟨powerIntervalFromScaled (2862340148642613/6250000000000000:ℚ) (3168550772567,3174035304237), powerIntervalFromScaled (51438161687417399/100000000000000000:ℚ) (3759233703263,3764772149731)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (15950645913353,15985814738724), powerIntervalFromScaled (21446470719/17131648000:ℚ) (16099789056006,16135995078123)⟩,⟨powerIntervalFromScaled (36392715211818597/500000000000000000:ℚ) (211481786712,212712506346), powerIntervalFromScaled (114403838643745117/1000000000000000000:ℚ) (411442170912,413422328402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14714890703933,14741726429277), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14904621704532,14932705817117)⟩,⟨powerIntervalFromScaled (5925087456854883/1000000000000000000:ℚ) (5273258825,5333490874), powerIntervalFromScaled (25395045259181403/500000000000000000:ℚ) (124536706690,125361300164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19866197792724,19930626785982), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20143304728437,20209952914145)⟩,⟨powerIntervalFromScaled (232170309180368597/500000000000000000:ℚ) (3233584123056,3239082196418), powerIntervalFromScaled (521799622245945117/1000000000000000000:ℚ) (3839289110925,3844823587464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (21446470719/17131648000:ℚ) (16099789056006,16135995078123), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16249665700815,16286920631719)⟩,⟨powerIntervalFromScaled (65941976208050969/1000000000000000000:ℚ) (182878597337,183983086882), powerIntervalFromScaled (10836255445483703/100000000000000000:ℚ) (379868769488,381742834122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14904621704532,14932705817117), powerIntervalFromScaled (1040238779/856582400:ℚ) (15095637318594,15124989855425)⟩,⟨powerIntervalFromScaled (783052317456297/100000000000000000:ℚ) (7948695562,8034524126), powerIntervalFromScaled (53574758939349031/1000000000000000000:ℚ) (134714133559,135590086302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20143304728437,20209952914145), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20422440369227,20491342319830)⟩,⟨powerIntervalFromScaled (470293543451150969/1000000000000000000:ℚ) (3294777561961,3300286579020), powerIntervalFromScaled (52880472326593703/100000000000000000:ℚ) (3915383017275,3920911391031)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16249665700815,16286920631719), powerIntervalFromScaled (21634358929/17131648000:ℚ) (16400276232604,16438591823070)⟩,⟨powerIntervalFromScaled (914906511928967/15625000000000000:ℚ) (153537869506,154505808647), powerIntervalFromScaled (101774507166442599/1000000000000000000:ℚ) (346373135075,348130303487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15095637318594,15124989855425), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15287938472428,15318579563384)⟩,⟨powerIntervalFromScaled (10226718802157401/1000000000000000000:ℚ) (11774234722,11894336427), powerIntervalFromScaled (1776525670582691/31250000000000000:ℚ) (147002909566,147939332951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20422440369227,20491342319830), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20703606296085,20774796745020)⟩,⟨powerIntervalFromScaled (7434866931322717/15625000000000000:ℚ) (3352034228451,3357551935492), powerIntervalFromScaled (535394999361442599/1000000000000000000:ℚ) (3987406336917,3992926883778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (21634358929/17131648000:ℚ) (16400276232604,16438591823070), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16551621034723,16591009074131)⟩,⟨powerIntervalFromScaled (25309878458534469/500000000000000000:ℚ) (123922529615,124743984455), powerIntervalFromScaled (23659422607951023/250000000000000000:ℚ) (311225746010,312854977393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15287938472428,15318579563384), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15481526087476,15513475954886)⟩,⟨powerIntervalFromScaled (3278905373173977/250000000000000000:ℚ) (16980615896,17144375882), powerIntervalFromScaled (30307009550265531/500000000000000000:ℚ) (161553027485,162559048256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20703606296085,20774796745020), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20986804081021,21060317921919)⟩,⟨powerIntervalFromScaled (240476381632584469/500000000000000000:ℚ) (3405263611826,3410788076808), powerIntervalFromScaled (135392143802651023/250000000000000000:ℚ) (4055256173432,4060767555715)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16551621034723,16591009074131), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16856514976051,16898083435255)⟩,⟨powerIntervalFromScaled (447435054538221/25000000000000000:ℚ) (26830844102,27070957143), powerIntervalFromScaled (102341204833710783/1000000000000000000:ℚ) (349215270416,350982541151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15481526087476,15513475954886), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15872564362955,15907192817939)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2227802313579279/25000000000000000:ℚ) (284854928030,286384263255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20986804081021,21060317921919), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21559301468940,21637567411458)⟩,⟨powerIntervalFromScaled (11535392670283221/25000000000000000:ℚ) (3203652341961,3209144429655), powerIntervalFromScaled (576289602454010783/1000000000000000000:ℚ) (4443605477652,4449032366600)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16856514976051,16898083435255), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17164350562568,17208147059135)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42727887510321949/500000000000000000:ℚ) (267821759793,269284630238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15872564362955,15907192817939), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16268759421224,16306148451976)⟩,⟨powerIntervalFromScaled (2372042847628051/500000000000000000:ℚ) (3801876945,3847196079), powerIntervalFromScaled (50182459231425337/500000000000000000:ℚ) (339336064844,341068067941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21559301468940,21637567411458), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22139944933601,22223104454895)⟩,⟨powerIntervalFromScaled (234154396067824663/500000000000000000:ℚ) (3274334351157,3279839904053), powerIntervalFromScaled (293475757298321949/500000000000000000:ℚ) (4565121440084,4570511182113)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17164350562568,17208147059135), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17475130809208,17521203264963)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66345048554169129/1000000000000000000:ℚ) (184526105715,185638040082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16268759421224,16306148451976), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306)⟩,⟨powerIntervalFromScaled (14740199611530871/1000000000000000000:ℚ) (20164611427,20353813443), powerIntervalFromScaled (28403814675573721/250000000000000000:ℚ) (407275154612,409241525954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22139944933601,22223104454895), powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493)⟩,⟨powerIntervalFromScaled (118375823133851279/250000000000000000:ℚ) (3327924588119,3333438816850), powerIntervalFromScaled (595918979007169129/1000000000000000000:ℚ) (4668135479248,4673489913998)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17475130809208,17521203264963), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18105537230615,18156306577339)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26577103020418507/250000000000000000:ℚ) (369318803153,371156550179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17488356946473,17534526848088)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46702411651868507/250000000000000000:ℚ) (846680822212,849832316627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22728746738711,22816942569493), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23930873759575,24029575355956)⟩,⟨powerIntervalFromScaled (104763295217156493/250000000000000000:ℚ) (2780316316115,2785676691654), powerIntervalFromScaled (332113360297244931/500000000000000000:ℚ) (5476502578182,5481466760983)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18105537230615,18156306577339), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18747757916709,18803419443648)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (166799462970255777/1000000000000000000:ℚ) (716647072439,719495059489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17488356946473,17534526848088), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18327335993421,18379782866011)⟩,⟨powerIntervalFromScaled (14337035824140637/1000000000000000000:ℚ) (19358189361,19541024884), powerIntervalFromScaled (228517491384455777/1000000000000000000:ℚ) (1138997998580,1142727457538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23930873759575,24029575355956), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25165778021406,25275571053732)⟩,⟨powerIntervalFromScaled (415734189925744223/1000000000000000000:ℚ) (2747969114146,2753315609228), powerIntervalFromScaled (675241782947959363/1000000000000000000:ℚ) (5610681103912,5615562372215)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18747757916709,18803419443648), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (190302104164662769/500000000000000000:ℚ) (2413146942681,2418314769071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18327335993421,18379782866011), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (211323200329062769/500000000000000000:ℚ) (2815472656191,2820847475340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25165778021406,25275571053732), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (130598901070187231/500000000000000000:ℚ) (1386612592872,1390741093541), powerIntervalFromScaled (405293387965992781/500000000000000000:ℚ) (7341425859998,7344840766213)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T19Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T19Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T19Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T19Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T19Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T19Pack4Fast.wy smallRowParametersB2T19Pack4Fast.wz smallRowParametersB2T19Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T20Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9196508273129/8000000000000:ℚ),(4774756273129/8000000000000:ℚ),(-344397/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4495516583092,4512422403211), powerIntervalFromScaled (28611583/66920500:ℚ) (1636790785676,1650757748230)⟩,⟨powerIntervalFromScaled (81839539283687231/500000000000000000:ℚ) (697003940760,699803130849), powerIntervalFromScaled (483945712659994931/500000000000000000:ℚ) (9531057648179,9531746506266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (273875517/1070728000:ℚ) (547988857335,555511414631)⟩,⟨powerIntervalFromScaled (27399442866637231/500000000000000000:ℚ) (139268446563,140167000035), powerIntervalFromScaled (353838427278044931/500000000000000000:ℚ) (6011771159254,6016376244711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (85843723/377904000:ℚ) (425575510336,431929988797)⟩,⟨powerIntervalFromScaled (21278775516687231/500000000000000000:ℚ) (95999172866,96672663494), powerIntervalFromScaled (353838427278044931/500000000000000000:ℚ) (6011771159254,6016376244711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1636790785676,1650757748230), powerIntervalFromScaled (44982853/267682000:ℚ) (223955263649,227985378938)⟩,⟨powerIntervalFromScaled (134321081385051279/250000000000000000:ℚ) (4008131737694,4013649668055), powerIntervalFromScaled (258784031948967783/250000000000000000:ℚ) (10520552075249,10521356662709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (547988857335,555511414631), powerIntervalFromScaled (85987307/1606092000:ℚ) (19590890099,20172862535)⟩,⟨powerIntervalFromScaled (129211972046301279/250000000000000000:ℚ) (3785789778114,3791327189349), powerIntervalFromScaled (231402873608992783/250000000000000000:ℚ) (8924692033305,8926219945122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (425575510336,431929988797), powerIntervalFromScaled (3978399/1070728000:ℚ) (66705576,70544290)⟩,⟨powerIntervalFromScaled (128720436186576279/250000000000000000:ℚ) (3764614086849,3770152346312), powerIntervalFromScaled (228313337963142783/250000000000000000:ℚ) (8749883155239,8751641639564)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB2T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (223955263649,227985378938), powerIntervalFromScaled (12240313/133841000:ℚ) (61286262459,62769851794)⟩,⟨powerIntervalFromScaled (215497852971776071/250000000000000000:ℚ) (8036737749708,8039381323059), powerIntervalFromScaled (1091631019402734071/1000000000000000000:ℚ) (11375011968070,11377220705343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (19590890099,20172862535), powerIntervalFromScaled (477677323/3212184000:ℚ) (172612350634,175933492766)⟩,⟨powerIntervalFromScaled (212668761947476071/250000000000000000:ℚ) (7881944295281,7884767699247), powerIntervalFromScaled (1070849767762434071/1000000000000000000:ℚ) (11058229808614,11059906265677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (66705576,70544290), powerIntervalFromScaled (1507084079/6424368000:ℚ) (455778739295,462435314401)⟩,⟨powerIntervalFromScaled (205506216406601071/250000000000000000:ℚ) (7494391018710,7497644416417), powerIntervalFromScaled (1068825810951334071/1000000000000000000:ℚ) (11027530383187,11029155978776)⟩⟩]) (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (61286262459,62769851794), powerIntervalFromScaled (167385983/1070728000:ℚ) (192001687237,195598106324)⟩,⟨powerIntervalFromScaled (262112762634077167/250000000000000000:ℚ) (10720009797649,10721133085552), powerIntervalFromScaled (1089669323573891743/1000000000000000000:ℚ) (11344986547591,11347144256789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (172612350634,175933492766), powerIntervalFromScaled (853453743/4282912000:ℚ) (321965235808,327200962800)⟩,⟨powerIntervalFromScaled (258822691222177167/250000000000000000:ℚ) (10522861664255,10523669909599), powerIntervalFromScaled (1078536714756391743/1000000000000000000:ℚ) (11175073685065,11176944897612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (455778739295,462435314401), powerIntervalFromScaled (7511550001/25697472000:ℚ) (728177763827,737189297063)⟩,⟨powerIntervalFromScaled (248572982865602167/250000000000000000:ℚ) (9916107668789,9916233375991), powerIntervalFromScaled (1050220075890291743/1000000000000000000:ℚ) (10746599761196,10747765960923)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (192001687237,195598106324), powerIntervalFromScaled (118424731/535364000:ℚ) (402169940681,408283354808)⟩,⟨powerIntervalFromScaled (210886251101206319/200000000000000000:ℚ) (10809981998450,10811250886711), powerIntervalFromScaled (1095043368406474469/1000000000000000000:ℚ) (11427301235434,11429599123514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (321965235808,327200962800), powerIntervalFromScaled (1605006583/6424368000:ℚ) (521178928492,528457887794)⟩,⟨powerIntervalFromScaled (208482760441486319/200000000000000000:ℚ) (10629423447224,10630401292469), powerIntervalFromScaled (1082047013549374469/1000000000000000000:ℚ) (11228561612379,11230522595167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (728177763827,737189297063), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1068886591176,1080166329392)⟩,⟨powerIntervalFromScaled (197448591609526319/200000000000000000:ℚ) (9812821005153,9813100015025), powerIntervalFromScaled (1041425760747474469/1000000000000000000:ℚ) (10614621706186,10615575896707)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (402169940681,408283354808), powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936)⟩,⟨powerIntervalFromScaled (1005335752268198363/1000000000000000000:ℚ) (10078506118242,10078624892643), powerIntervalFromScaled (543736502966062769/500000000000000000:ℚ) (11311400141091,11313500912491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (521178928492,528457887794), powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936)⟩,⟨powerIntervalFromScaled (1005335752268198363/1000000000000000000:ℚ) (10078506118242,10078624892643), powerIntervalFromScaled (537786053575512769/500000000000000000:ℚ) (11129964294230,11131760098787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1068886591176,1080166329392), powerIntervalFromScaled (747574441/1606092000:ℚ) (1961521059256,1976578808717)⟩,⟨powerIntervalFromScaled (916303117490098363/1000000000000000000:ℚ) (8792919749567,8794621951717), powerIntervalFromScaled (510400670441312769/500000000000000000:ℚ) (10307159419634,10307629364033)⟩⟩]))

private theorem firstLRChecked : firstLR.check smallRowParametersB2T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T20Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936), powerIntervalFromScaled (257351689/535364000:ℚ) (2100873190803,2116318656474)⟩,⟨powerIntervalFromScaled (4580290671763/5000000000000:ℚ) (8789460184657,8791166922860), powerIntervalFromScaled (1033925236002101637/1000000000000000000:ℚ) (10502472349582,10503248329168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1074937656361,1086252460936), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1843329181272,1858021658129)⟩,⟨powerIntervalFromScaled (9418878341871/10000000000000:ℚ) (9156608653438,9157822742622), powerIntervalFromScaled (1033925236002101637/1000000000000000000:ℚ) (10502472349582,10503248329168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1961521059256,1976578808717), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3144367245216,3161493275147)⟩,⟨powerIntervalFromScaled (8115406724853/10000000000000:ℚ) (7354143935852,7357545594912), powerIntervalFromScaled (945266895712601637/1000000000000000000:ℚ) (9204994392135,9206141886756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2100873190803,2116318656474), powerIntervalFromScaled (10212974/16730125:ℚ) (3494950074271,3512242111747)⟩,⟨powerIntervalFromScaled (789912251695125531/1000000000000000000:ℚ) (7067519030952,7071211103895), powerIntervalFromScaled (244320454937747833/250000000000000000:ℚ) (9667455630280,9667947626597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1843329181272,1858021658129), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2833606564780,2850432268469)⟩,⟨powerIntervalFromScaled (856093236022925531/1000000000000000000:ℚ) (7955937811004,7958675817911), powerIntervalFromScaled (250759055176022833/250000000000000000:ℚ) (10044648546893,10044715983486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3144367245216,3161493275147), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4625968216214,4642741067450)⟩,⟨powerIntervalFromScaled (676862356124825531/1000000000000000000:ℚ) (5630509578702,5635378182109), powerIntervalFromScaled (218233103577422833/250000000000000000:ℚ) (8187311049330,8189775394333)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3494950074271,3512242111747), powerIntervalFromScaled (396278647/535364000:ℚ) (5268884891540,5284759104749)⟩,⟨powerIntervalFromScaled (658071608016165929/1000000000000000000:ℚ) (5401979646035,5406987751824), powerIntervalFromScaled (919168016894816389/1000000000000000000:ℚ) (8833409212043,8835058174065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2833606564780,2850432268469), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4051706018584,4068927971441)⟩,⟨powerIntervalFromScaled (779654721346965929/1000000000000000000:ℚ) (6932866513015,6936689027700), powerIntervalFromScaled (985302367843916389/1000000000000000000:ℚ) (9784446980318,9784767818899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4625968216214,4642741067450), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6413482218910,6426870624562)⟩,⟨powerIntervalFromScaled (543860456034865929/1000000000000000000:ℚ) (4080538004876,4086045533981), powerIntervalFromScaled (806066202700516389/1000000000000000000:ℚ) (7281250184482,7284727319669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5268884891540,5284759104749), powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016)⟩,⟨powerIntervalFromScaled (104602811325740919/200000000000000000:ℚ) (3852446753105,3857980335414), powerIntervalFromScaled (215055778444873929/250000000000000000:ℚ) (8012486125799,8015158171621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4051706018584,4068927971441), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5502675462155,5518129172799)⟩,⟨powerIntervalFromScaled (143094832250080919/200000000000000000:ℚ) (6109507422124,6114039004716), powerIntervalFromScaled (245485250268773929/250000000000000000:ℚ) (9735361662385,9735754569920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6413482218910,6426870624562), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8513092068306,8519528474246)⟩,⟨powerIntervalFromScaled (83066846221140919/200000000000000000:ℚ) (2744079275854,2749424063296), powerIntervalFromScaled (186440845260623929/250000000000000000:ℚ) (6493924159650,6498144178036)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB2T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7432368614627,7442730219016), powerIntervalFromScaled (107041121/107072800:ℚ) (9993699147626,9993728719818)⟩,⟨powerIntervalFromScaled (96486693761332217/250000000000000000:ℚ) (2463163150279,2468361889447), powerIntervalFromScaled (800800067929849031/1000000000000000000:ℚ) (7211350457422,7214898938461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5502675462155,5518129172799), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7190919696014,7202061280642)⟩,⟨powerIntervalFromScaled (166278379740732217/250000000000000000:ℚ) (5487266419055,5492224131230), powerIntervalFromScaled (993769383177049031/1000000000000000000:ℚ) (9908439023687,9908576168795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8513092068306,8519528474246), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10925689806200,10930253357284)⟩,⟨powerIntervalFromScaled (73073577824682217/250000000000000000:ℚ) (1636246898124,1640709909626), powerIntervalFromScaled (692727722561949031/1000000000000000000:ℚ) (5825808870221,5830547178357)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993699147626,9993728719818), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11418715561377,11425863577814)⟩,⟨powerIntervalFromScaled (399498317359157401/1000000000000000000:ℚ) (2591494612595,2596765744315), powerIntervalFromScaled (15947369663204279/25000000000000000:ℚ) (5159998189718,5165138142595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7190919696014,7202061280642), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8125259613976,8133183024648)⟩,⟨powerIntervalFromScaled (728766372675757401/1000000000000000000:ℚ) (6277279942836,6281679890560), powerIntervalFromScaled (22954318292234279/25000000000000000:ℚ) (8819336144191,8821003642763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10925689806200,10930253357284), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12247743605705,12259462941251)⟩,⟨powerIntervalFromScaled (316138381015457401/1000000000000000000:ℚ) (1836412564499,1841101788750), powerIntervalFromScaled (13617393016769279/25000000000000000:ℚ) (4089764356682,4095270420837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11418715561377,11425863577814), powerIntervalFromScaled (151167271/133841000:ℚ) (12944385317013,12960152688556)⟩,⟨powerIntervalFromScaled (169671831018628051/500000000000000000:ℚ) (2038184029227,2043067962772), powerIntervalFromScaled (149654911171748721/250000000000000000:ℚ) (4699303510626,4704646585451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8125259613976,8133183024648), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9120354681702,9124298113411)⟩,⟨powerIntervalFromScaled (361464559775878051/500000000000000000:ℚ) (6203423554215,6207882291439), powerIntervalFromScaled (231991309856773721/250000000000000000:ℚ) (8958111761377,8959595003642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12247743605705,12259462941251), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13649809255636,13669857019456)⟩,⟨powerIntervalFromScaled (134186614473628051/500000000000000000:ℚ) (1443033940453,1447243570162), powerIntervalFromScaled (128929210063548721/250000000000000000:ℚ) (3773603552970,3779141474179)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12944385317013,12960152688556), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14571455606277,14597355262656)⟩,⟨powerIntervalFromScaled (139497644367755069/500000000000000000:ℚ) (1527868436268,1532193832299), powerIntervalFromScaled (139845740325293507/250000000000000000:ℚ) (4253085909586,4258560922152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9120354681702,9124298113411), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10175798474430,10176634993500)⟩,⟨powerIntervalFromScaled (360533657825555069/500000000000000000:ℚ) (6179925906077,6184403070886), powerIntervalFromScaled (235446506208068507/250000000000000000:ℚ) (9155152085278,9156368173227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13649809255636,13669857019456), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15132379321805,15161977161677)⟩,⟨powerIntervalFromScaled (111266549416705069/500000000000000000:ℚ) (1095372635357,1099023834972), powerIntervalFromScaled (122210141859718507/250000000000000000:ℚ) (3487771406559,3493303878816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14571455606277,14597355262656), powerIntervalFromScaled (674132563/535364000:ℚ) (16300608613800,16338221565991)⟩,⟨powerIntervalFromScaled (218493165826140637/1000000000000000000:ℚ) (1066232560993,1069830033418), powerIntervalFromScaled (520207625404055777/1000000000000000000:ℚ) (3822062684004,3827598228698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10175798474430,10176634993500), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11288058215972,11294511306415)⟩,⟨powerIntervalFromScaled (722864191783740637/1000000000000000000:ℚ) (6202603626204,6207063008698), powerIntervalFromScaled (959773338588755777/1000000000000000000:ℚ) (9413642090808,9414498065862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15132379321805,15161977161677), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16695925205051,16736341925958)⟩,⟨powerIntervalFromScaled (178681129829440637/1000000000000000000:ℚ) (793022700192,796052892332), powerIntervalFromScaled (464115253851255777/1000000000000000000:ℚ) (3231274707825,3236772334252)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16300608613800,16338221565991), powerIntervalFromScaled (283545721/214145600:ℚ) (18132494631330,18183467178158)⟩,⟨powerIntervalFromScaled (78936329147607219/500000000000000000:ℚ) (660921392803,663628753770), powerIntervalFromScaled (240558308856836723/500000000000000000:ℚ) (3406971109715,3412495770645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11288058215972,11294511306415), powerIntervalFromScaled (950273073/856582400:ℚ) (12461435273857,12474376818278)⟩,⟨powerIntervalFromScaled (364390847141607219/500000000000000000:ℚ) (6277474169294,6281873960685), powerIntervalFromScaled (491185828748236723/500000000000000000:ℚ) (9741646025523,9742029726831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16695925205051,16736341925958), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18340898994718,18393448863553)⟩,⟨powerIntervalFromScaled (68437244877857219/500000000000000000:ℚ) (535707186268,538071668058), powerIntervalFromScaled (220792479294286723/500000000000000000:ℚ) (3003088796159,3008529717113)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18132494631330,18183467178158), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (221065268433612769/500000000000000000:ℚ) (3008550852932,3013993428483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12461435273857,12474376818278), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (738882084953656061/1000000000000000000:ℚ) (6405931298353,6410225728733), powerIntervalFromScaled (504618236307262769/500000000000000000:ℚ) (10136022252882,10136228631485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18340898994718,18393448863553), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (210645050264212769/500000000000000000:ℚ) (2802185878554,2807555317103)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T20Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T20Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4495516583092,4512422403211), powerIntervalFromScaled (829583349/1070728000:ℚ) (5807045730033,5821882518253)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (291094125912762769/500000000000000000:ℚ) (4510703742667,4516110729397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2753144882944,2769867388187)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (163553644137794931/500000000000000000:ℚ) (1930947711295,1935732108873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1895418967233,1910276695572), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3069872444446,3086940199402)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (163553644137794931/500000000000000000:ℚ) (1930947711295,1935732108873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5807045730033,5821882518253), powerIntervalFromScaled (461763727/535364000:ℚ) (7297792078448,7308593026666)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72338944992392783/250000000000000000:ℚ) (1612095363459,1616528670864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2753144882944,2769867388187), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036)⟩,⟨powerIntervalFromScaled (33737435167926279/250000000000000000:ℚ) (524657461382,526989699706), powerIntervalFromScaled (148686466169617783/250000000000000000:ℚ) (4654617444683,4659976709198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3069872444446,3086940199402), powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779)⟩,⟨powerIntervalFromScaled (14614333099351279/250000000000000000:ℚ) (153164907499,154131059468), powerIntervalFromScaled (140768277132067783/250000000000000000:ℚ) (4294441263319,4299906901489)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7297792078448,7308593026666), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8111168413583,8119144246308)⟩,⟨powerIntervalFromScaled (14088493108926071/250000000000000000:ℚ) (145123583985,146050863573), powerIntervalFromScaled (51662742724979081/200000000000000000:ℚ) (1364138702201,1368233931536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4361829938929,4378853597112)⟩,⟨powerIntervalFromScaled (107595759338826071/250000000000000000:ℚ) (2891647229418,2897051087735), powerIntervalFromScaled (121976853695559081/200000000000000000:ℚ) (4830021341354,4835313409805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4547459694169,4564314667779), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5402283105378,5417923205680)⟩,⟨powerIntervalFromScaled (81619019124626071/250000000000000000:ℚ) (1925466502398,1930245575518), powerIntervalFromScaled (106669390410559081/200000000000000000:ℚ) (3964978745144,3970501940780)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8111168413583,8119144246308), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8534988191679,8541338144405)⟩,⟨powerIntervalFromScaled (132583161237583611/1000000000000000000:ℚ) (511172862491,513465275701), powerIntervalFromScaled (693441990325153/3125000000000000:ℚ) (1090799861527,1094442708171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4361829938929,4378853597112), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4668190670217,4684916764646)⟩,⟨powerIntervalFromScaled (518225299213483611/1000000000000000000:ℚ) (3800647382705,3806184092341), powerIntervalFromScaled (14571173934801/24414062500000:ℚ) (4678702988123,4684053606265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5402283105378,5417923205680), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5859071657348,5873795404132)⟩,⟨powerIntervalFromScaled (399337435264883611/1000000000000000000:ℚ) (2589958862516,2595229185444), powerIntervalFromScaled (3079937298278431/6250000000000000:ℚ) (3529319990636,3534855378711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8534988191679,8541338144405), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8970276760899,8974854393718)⟩,⟨powerIntervalFromScaled (134425234927391117/1000000000000000000:ℚ) (521659167342,523982596272), powerIntervalFromScaled (215333662341034071/1000000000000000000:ℚ) (1043619249402,1047174202639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4668190670217,4684916764646), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405)⟩,⟨powerIntervalFromScaled (531718292958691117/1000000000000000000:ℚ) (3947172723102,3952697885816), powerIntervalFromScaled (602013414487234071/1000000000000000000:ℚ) (4738564693153,4743893016016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5859071657348,5873795404132), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069)⟩,⟨powerIntervalFromScaled (396994084892291117/1000000000000000000:ℚ) (2567622795381,2572881199790), powerIntervalFromScaled (482925315774134071/1000000000000000000:ℚ) (3425837444613,3431364185014)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8970276760899,8974854393718), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9192232767787,9195868355612)⟩,⟨powerIntervalFromScaled (37106006401877167/250000000000000000:ℚ) (603537561589,606092688818), powerIntervalFromScaled (93187517227934799/500000000000000000:ℚ) (843783461543,846928540034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5148472082285,5164544035926)⟩,⟨powerIntervalFromScaled (137889114394027167/250000000000000000:ℚ) (4165800346540,4171293151755), powerIntervalFromScaled (292421081998334799/500000000000000000:ℚ) (4540997451048,4546394958951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6581250857974,6594190010960)⟩,⟨powerIntervalFromScaled (102147965018177167/250000000000000000:ℚ) (2678772304848,2684087173561), powerIntervalFromScaled (224922564039134799/500000000000000000:ℚ) (3086124931839,3091589407931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9192232767787,9195868355612), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9417068995369,9419724771022)⟩,⟨powerIntervalFromScaled (140752002906382431/1000000000000000000:ℚ) (558190212775,560619246206), powerIntervalFromScaled (176574673041091743/1000000000000000000:ℚ) (779302308959,782300619238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5148472082285,5164544035926), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5314118801566,5329915383467)⟩,⟨powerIntervalFromScaled (549732941661882431/1000000000000000000:ℚ) (4145546953089,4151043495633), powerIntervalFromScaled (580950741591291743/1000000000000000000:ℚ) (4496600124550,4502011419980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6581250857974,6594190010960), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6831889936199,6844120772847)⟩,⟨powerIntervalFromScaled (398312402723882431/1000000000000000000:ℚ) (2580180950759,2585446092035), powerIntervalFromScaled (437672864022391743/1000000000000000000:ℚ) (2964016208370,2969444855513)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9417068995369,9419724771022), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9644789694787,9646427512400)⟩,⟨powerIntervalFromScaled (26123367949366319/200000000000000000:ℚ) (500054856142,502314030466), powerIntervalFromScaled (82177300635229961/500000000000000000:ℚ) (701241570078,704051357026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5314118801566,5329915383467), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5482551001920,5498042768764)⟩,⟨powerIntervalFromScaled (109091062822086319/200000000000000000:ℚ) (4098160639151,4103665342934), powerIntervalFromScaled (287324810325379961/500000000000000000:ℚ) (4425007713227,4430439849715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6831889936199,6844120772847), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7087504396743,7098968523098)⟩,⟨powerIntervalFromScaled (77072547735406319/200000000000000000:ℚ) (2457679505445,2462874930622), powerIntervalFromScaled (211436253593729961/500000000000000000:ℚ) (2817689631028,2823065338761)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (191794723662,195388255406), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9644789694787,9646427512400), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875399075656,9875980413945)⟩,⟨powerIntervalFromScaled (59029110215810393/500000000000000000:ℚ) (430929054196,432972846628), powerIntervalFromScaled (149764567651474469/1000000000000000000:ℚ) (611576930085,614153863732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5482551001920,5498042768764), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5653773993313,5668931041158)⟩,⟨powerIntervalFromScaled (269381578855160393/500000000000000000:ℚ) (4024378137477,4029893904014), powerIntervalFromScaled (565988436938174469/1000000000000000000:ℚ) (4327203807284,4332661593246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7087504396743,7098968523098), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7348105406688,7358743447938)⟩,⟨powerIntervalFromScaled (184890958516160393/500000000000000000:ℚ) (2312844619369,2317945715803), powerIntervalFromScaled (405493097455874469/1000000000000000000:ℚ) (2648927098975,2654227500339)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9875399075656,9875980413945), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10343651847813,10345300517759)⟩,⟨powerIntervalFromScaled (79430946585898363/1000000000000000000:ℚ) (240501047933,241853844572), powerIntervalFromScaled (267730746617841/1953125000000000:ℚ) (536880639535,539248525172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5653773993313,5668931041158), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6004613257014,6019009337901)⟩,⟨powerIntervalFromScaled (512060064571698363/1000000000000000000:ℚ) (3734290731765,3739829893538), powerIntervalFromScaled (17476270328207331/31250000000000000:ℚ) (4251493607552,4256968969002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7348105406688,7358743447938), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7884310923753,7893114810369)⟩,⟨powerIntervalFromScaled (324649517324898363/1000000000000000000:ℚ) (1909633507261,1914397067943), powerIntervalFromScaled (1522685582676307/3906250000000000:ℚ) (2499510772383,2504731015130)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (27241087232,28006938439), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10343651847813,10345300517759), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (41851065532172409/1000000000000000000:ℚ) (93663004640,94323602335), powerIntervalFromScaled (46662407609462769/500000000000000000:ℚ) (304892493733,306498053149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6004613257014,6019009337901), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (486512899131972409/1000000000000000000:ℚ) (3463357785819,3468888197913), powerIntervalFromScaled (263614337149412769/500000000000000000:ℚ) (3898221257326,3903751203355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7884310923753,7893114810369), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (279800346400672409/1000000000000000000:ℚ) (1534361207834,1538695166457), powerIntervalFromScaled (169629453812462769/500000000000000000:ℚ) (2037434895901,2042318164115)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11815457481674,11824758765388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59142100555301637/1000000000000000000:ℚ) (155812665552,156791475602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7124642354459,7135991458688)⟩,⟨powerIntervalFromScaled (32350847979/78125000000:ℚ) (2731997978470,2737337409241), powerIntervalFromScaled (504751224781001637/1000000000000000000:ℚ) (3656112431061,3661652202728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9613717167599,9615495379673)⟩,⟨powerIntervalFromScaled (1661404620327/10000000000000:ℚ) (712484035164,715321749091), powerIntervalFromScaled (297359739940701637/1000000000000000000:ℚ) (1678148390931,1682661667605)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11815457481674,11824758765388), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (145814335476074469/1000000000000000000:ℚ) (587985160952,590497642427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7124642354459,7135991458688), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002)⟩,⟨powerIntervalFromScaled (347473949869625531/1000000000000000000:ℚ) (2110455227013,2115401419740), powerIntervalFromScaled (118726225846347833/250000000000000000:ℚ) (3342432322285,3347948675430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9613717167599,9615495379673), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036)⟩,⟨powerIntervalFromScaled (54324218966225531/1000000000000000000:ℚ) (137496710332,138386498760), powerIntervalFromScaled (56499355517847833/250000000000000000:ℚ) (1120560521803,1124257218875)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13391050360231,13409507440508)⟩,⟨powerIntervalFromScaled (61958119495891117/1000000000000000000:ℚ) (166852700890,167883569340), powerIntervalFromScaled (154403225559734071/1000000000000000000:ℚ) (639656928995,642308790586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7927978287607,7936625130002), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8346753796060,8353838312130)⟩,⟨powerIntervalFromScaled (351163687278065929/1000000000000000000:ℚ) (2143518996189,2148492421691), powerIntervalFromScaled (430671496940108883/1000000000000000000:ℚ) (2894499971497,2899904858150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11518314927778,11525997448941)⟩,⟨powerIntervalFromScaled (33947773596965929/1000000000000000000:ℚ) (68833167987,69350778839), powerIntervalFromScaled (137081768214208883/1000000000000000000:ℚ) (536901539824,539269486051)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13391050360231,13409507440508), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13663791999433,13683926387195)⟩,⟨powerIntervalFromScaled (94188949223333143/1000000000000000000:ℚ) (309056345633,310677490511), powerIntervalFromScaled (228173307784139/1562500000000000:ℚ) (589270916234,591786946653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8346753796060,8353838312130), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8560434280321,8566683433413)⟩,⟨powerIntervalFromScaled (1142791807488597/3125000000000000:ℚ) (2275308322922,2280382777483), powerIntervalFromScaled (410240707193766857/1000000000000000000:ℚ) (2694696521046,2700018903799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11518314927778,11525997448941), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11853126486970,11862635532581)⟩,⟨powerIntervalFromScaled (112806776498597/3125000000000000:ℚ) (75344862184,75901115219), powerIntervalFromScaled (93084594021966857/1000000000000000000:ℚ) (303738201428,305339425126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13663791999433,13683926387195), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13939440525690,13961296351375)⟩,⟨powerIntervalFromScaled (97716175621383611/1000000000000000000:ℚ) (326238751893,327923327196), powerIntervalFromScaled (152458676299107863/1000000000000000000:ℚ) (627836488927,630457040661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8560434280321,8566683433413), powerIntervalFromScaled (355453673/377904000:ℚ) (8776982494687,8782359627716)⟩,⟨powerIntervalFromScaled (365434996066792137/1000000000000000000:ℚ) (2272942771924,2278015516429), powerIntervalFromScaled (412619596289816389/1000000000000000000:ℚ) (2717724561494,2723057559969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11853126486970,11862635532581), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12193010294538,12204419416127)⟩,⟨powerIntervalFromScaled (23229017225692137/1000000000000000000:ℚ) (39381355857,39710848145), powerIntervalFromScaled (83350375624916389/1000000000000000000:ℚ) (258167574207,259592052928)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13939440525690,13961296351375), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14217999227254,14241620949571)⟩,⟨powerIntervalFromScaled (19841948884231407/200000000000000000:ℚ) (333603733198,335315074184), powerIntervalFromScaled (31375003285359081/200000000000000000:ℚ) (654783945012,657475394947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8776982494687,8782359627716), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8996402815028,9000870882440)⟩,⟨powerIntervalFromScaled (73439998057260919/200000000000000000:ℚ) (2289117403465,2294201766814), powerIntervalFromScaled (83407211735828593/200000000000000000:ℚ) (2760642787187,2765994788574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12193010294538,12204419416127), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12537974474088,12551358028360)⟩,⟨powerIntervalFromScaled (2430255138860919/200000000000000000:ℚ) (15175451691,15324394299), powerIntervalFromScaled (15086655738808593/200000000000000000:ℚ) (222900766711,224180198699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14217999227254,14241620949571), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14499471365350,14524903768917)⟩,⟨powerIntervalFromScaled (9864752998099091/100000000000000000:ℚ) (330825198152,332526470577), powerIntervalFromScaled (159254024575663913/1000000000000000000:ℚ) (669449730840,672179058524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8996402815028,9000870882440), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9218699573048,9222221144278)⟩,⟨powerIntervalFromScaled (371014237888236087/1000000000000000000:ℚ) (2324196931738,2329305904265), powerIntervalFromScaled (42351211124160909/100000000000000000:ℚ) (2823963977541,2829342185863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12537974474088,12551358028360), powerIntervalFromScaled (567930197/503872000:ℚ) (12888027055068,12903460195738)⟩,⟨powerIntervalFromScaled (2890332742236087/1000000000000000000:ℚ) (1833503445,1857396303), powerIntervalFromScaled (6935494533560909/100000000000000000:ℚ) (196977148378,198144641595)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14499471365350,14524903768917), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14783860174654,14811148367675)⟩,⟨powerIntervalFromScaled (6000554895829647/62500000000000000:ℚ) (317884682394,319538593197), powerIntervalFromScaled (159571629184218553/1000000000000000000:ℚ) (671415521370,674149889084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9218699573048,9222221144278), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9443877057231,9446414320094)⟩,⟨powerIntervalFromScaled (376901775573881447/1000000000000000000:ℚ) (2378678882980,2383824499621), powerIntervalFromScaled (27004268806057853/62500000000000000:ℚ) (2908326511018,2913736321869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12888027055068,12903460195738), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13243175975067,13260734644888)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4070972043432853/62500000000000000:ℚ) (179596694722,180686286822)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14783860174654,14811148367675), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (22818603632976071/250000000000000000:ℚ) (295085362509,296653871925), powerIntervalFromScaled (9862833883040099/62500000000000000:ℚ) (660506689669,663212978257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9443877057231,9446414320094), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769)⟩,⟨powerIntervalFromScaled (24055316104172401/62500000000000000:ℚ) (2453197367424,2458390070180), powerIntervalFromScaled (110680974302598929/250000000000000000:ℚ) (3014494889935,3019939249128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13243175975067,13260734644888), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15698501356698929/250000000000000000:ℚ) (170176059312,171222379072)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (616963241/503872000:ℚ) (15361400615546,15392536995043)⟩,⟨powerIntervalFromScaled (84425886111101103/1000000000000000000:ℚ) (263085072366,264529173360), powerIntervalFromScaled (38483513119292783/250000000000000000:ℚ) (636798476081,639442796678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9671939513752,9673454277769), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902891147371,9903344847028)⟩,⟨powerIntervalFromScaled (98746290581082217/250000000000000000:ℚ) (2548523821932,2553771803213), powerIntervalFromScaled (455497048887998897/1000000000000000000:ℚ) (3143358058810,3148836807059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13968794136414,13990834810119)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (62348092059798897/1000000000000000000:ℚ) (168400559563,169438636812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15361400615546,15392536995043), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15654558587776,15687688000183)⟩,⟨powerIntervalFromScaled (2357688565293533/31250000000000000:ℚ) (222956239316,224235905749), powerIntervalFromScaled (36984464695678889/250000000000000000:ℚ) (600630405693,603177607728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902891147371,9903344847028), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136089820224,10136736122292)⟩,⟨powerIntervalFromScaled (101789332251596111/250000000000000000:ℚ) (2664942540081,2670250767449), powerIntervalFromScaled (7350076761376671/15625000000000000:ℚ) (3295925888682,3301435094654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13968794136414,13990834810119), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14339278813202,14363677501414)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1994206681993967/31250000000000000:ℚ) (174262216190,175327399456)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15654558587776,15687688000183), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16249665700815,16286920631719)⟩,⟨powerIntervalFromScaled (21418929385050969/1000000000000000000:ℚ) (34949278249,35248020722), powerIntervalFromScaled (169908520090697619/1000000000000000000:ℚ) (736392063537,739288282015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136089820224,10136736122292), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10610157965658,10613122554993)⟩,⟨powerIntervalFromScaled (397471287581902381/1000000000000000000:ℚ) (2572166309497,2577427161942), powerIntervalFromScaled (530427947370149031/1000000000000000000:ℚ) (3933083710441,3938610343986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14339278813202,14363677501414), powerIntervalFromScaled (1040238779/856582400:ℚ) (15095637318594,15124989855425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (110109048072349031/1000000000000000000:ℚ) (388913240424,390818087375)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16249665700815,16286920631719), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16856514976051,16898083435255)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147723668384942599/1000000000000000000:ℚ) (599351029240,601894736847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10610157965658,10613122554993), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11095688334334,11101131345244)⟩,⟨powerIntervalFromScaled (431971540616157401/1000000000000000000:ℚ) (2907368029661,2912777502354), powerIntervalFromScaled (14406222618124279/25000000000000000:ℚ) (4443143653773,4448570674448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15095637318594,15124989855425), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15872564362955,15907192817939)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3192524235784279/25000000000000000:ℚ) (483712913802,485922551857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16856514976051,16898083435255), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17475130809208,17521203264963)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (58380697801721949/500000000000000000:ℚ) (423980718220,426001976480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11095688334334,11101131345244), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11592709995571,11600794428116)⟩,⟨powerIntervalFromScaled (237639744040628051/500000000000000000:ℚ) (3346312981476,3351829886796), powerIntervalFromScaled (157730591847823721/250000000000000000:ℚ) (5077207876354,5082389059475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15872564362955,15907192817939), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38308691132298721/250000000000000000:ℚ) (632545664332,635178729568)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17475130809208,17521203264963), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18105537230615,18156306577339)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26577103020418507/250000000000000000:ℚ) (369318803153,371156550179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11592709995571,11600794428116), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12101251489188,12112143163528)⟩,⟨powerIntervalFromScaled (263758249324155069/500000000000000000:ℚ) (3901353602664,3906883270189), powerIntervalFromScaled (173637623361343507/250000000000000000:ℚ) (5848383144102,5853105750523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16670118463950,16710350783306), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17488356946473,17534526848088)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46702411651868507/250000000000000000:ℚ) (846680822212,849832316627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18105537230615,18156306577339), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18747757916709,18803419443648)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (166799462970255777/1000000000000000000:ℚ) (716647072439,719495059489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12101251489188,12112143163528), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12621340845689,12635208358063)⟩,⟨powerIntervalFromScaled (588794486618940637/1000000000000000000:ℚ) (4586232444681,4591615233390), powerIntervalFromScaled (767228037112955777/1000000000000000000:ℚ) (6770855607823,6774829848881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17488356946473,17534526848088), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18327335993421,18379782866011)⟩,⟨powerIntervalFromScaled (14337035824140637/1000000000000000000:ℚ) (19358189361,19541024884), powerIntervalFromScaled (228517491384455777/1000000000000000000:ℚ) (1138997998580,1142727457538)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18747757916709,18803419443648), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19401816200981,19462567561785)⟩,⟨powerIntervalFromScaled (14981309966257219/500000000000000000:ℚ) (57277670208,57724346826), powerIntervalFromScaled (118200843711386723/500000000000000000:ℚ) (1197299300802,1201129429461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12621340845689,12635208358063), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13153005605300,13170020285540)⟩,⟨powerIntervalFromScaled (329608673778507219/500000000000000000:ℚ) (5415826868376,5420826929085), powerIntervalFromScaled (424521697262386723/500000000000000000:ℚ) (7859705067667,7862553934659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18327335993421,18379782866011), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19187110693226,19246179499430)⟩,⟨powerIntervalFromScaled (25800713084007219/500000000000000000:ℚ) (127475481196,128315029693), powerIntervalFromScaled (139221939875786723/500000000000000000:ℚ) (1523426430656,1527745944683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19401816200981,19462567561785), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (157599189951062769/500000000000000000:ℚ) (1828382199094,1833063006151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13153005605300,13170020285540), powerIntervalFromScaled (232871063/200761500:ℚ) (13696272835932,13716608706432)⟩,⟨powerIntervalFromScaled (738882084953656061/1000000000000000000:ℚ) (6405931298353,6410225728733), powerIntervalFromScaled (470039719735112769/500000000000000000:ℚ) (9130747335177,9131996860545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19187110693226,19246179499430), powerIntervalFromScaled (371798021/267682000:ℚ) (20067735084423,20133776267584)⟩,⟨powerIntervalFromScaled (97165328838456061/1000000000000000000:ℚ) (323535787849,325210477396), powerIntervalFromScaled (168334465338812769/500000000000000000:ℚ) (2014585043766,2019447818215)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T20Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T20Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T20Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T20Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T20Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T20Pack4Fast.wy smallRowParametersB2T20Pack4Fast.wz smallRowParametersB2T20Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8681479273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5324359273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-357333/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9265160273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5751192273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-30743/62500:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9012184273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7458672273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-651913/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9088388273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2629180273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-54107/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9196508273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4774756273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-344397/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB2T16Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB2T17Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB2T18Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB2T19Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4.smallRow310TriangleB2T20Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
