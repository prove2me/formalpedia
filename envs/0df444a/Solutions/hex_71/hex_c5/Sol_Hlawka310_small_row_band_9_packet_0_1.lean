-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_0_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:53:31.826104+00:00
-- url     : https://prove2.me/submissions/8f1d3afd-6b0c-4f24-9473-0c3389cf9471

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

def smallRowParametersB9T0Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(3150337181/3212184000:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)],![(519/500:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)]⟩,(4557910273129/8000000000000:ℚ),(4020246273129/8000000000000:ℚ),(161/500:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6484584173/25697472000:ℚ) (483483666579,490187113237)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (514164628943,521147697319)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696), powerIntervalFromScaled (1066432811/3212184000:ℚ) (884082481466,893884597558)⟩,⟨powerIntervalFromScaled (109429337351340771/250000000000000000:ℚ) (3001617130419,3006768664631), powerIntervalFromScaled (348497424212697427/500000000000000000:ℚ) (5910781374237,5915211546836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/25697472000:ℚ) (483483666579,490187113237), powerIntervalFromScaled (6484584173/17131648000:ℚ) (1179729873542,1191246800007)⟩,⟨powerIntervalFromScaled (101995282290115771/250000000000000000:ℚ) (2709256698422,2714302781875), powerIntervalFromScaled (339179405918147427/500000000000000000:ℚ) (5681988168836,5686566724415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (514164628943,521147697319), powerIntervalFromScaled (1557/4000:ℚ) (1254593308135,1266486837370)⟩,⟨powerIntervalFromScaled (100114281356040771/250000000000000000:ℚ) (2636785238427,2641798404499), powerIntervalFromScaled (337645357799947427/500000000000000000:ℚ) (5644593702092,5649195276121)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (884082481466,893884597558), powerIntervalFromScaled (79676453/200761500:ℚ) (1309269444601,1321425054725)⟩,⟨powerIntervalFromScaled (296337801668579513/500000000000000000:ℚ) (4667459345563,4672529730795), powerIntervalFromScaled (180314549178360317/250000000000000000:ℚ) (6212866514808,6217081527273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/17131648000:ℚ) (1179729873542,1191246800007), powerIntervalFromScaled (45392089211/102789888000:ℚ) (1656019758187,1669610688438)⟩,⟨powerIntervalFromScaled (278928519982929513/500000000000000000:ℚ) (4273463100086,4278643110455), powerIntervalFromScaled (172923364376460317/250000000000000000:ℚ) (5845408759727,5849882638148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1254593308135,1266486837370), powerIntervalFromScaled (3633/8000:ℚ) (1761107651300,1775064546177)⟩,⟨powerIntervalFromScaled (273655827095979513/500000000000000000:ℚ) (4156302608553,4161505440724), powerIntervalFromScaled (171051778511635317/250000000000000000:ℚ) (5753482217674,5758015790953)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1309269444601,1321425054725), powerIntervalFromScaled (2758036933/6424368000:ℚ) (1556299823320,1569515364384)⟩,⟨powerIntervalFromScaled (650879840814594803/1000000000000000000:ℚ) (5349847200193,5354617665645), powerIntervalFromScaled (716318247630542527/1000000000000000000:ℚ) (6150980885512,6155241713530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/102789888000:ℚ) (1656019758187,1669610688438), powerIntervalFromScaled (6484584173/13705318400:ℚ) (1927456589296,1941934938736)⟩,⟨powerIntervalFromScaled (613637883379394803/1000000000000000000:ℚ) (4909852011371,4914831138053), powerIntervalFromScaled (681643216271942527/1000000000000000000:ℚ) (5722104706252,5726658178199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1761107651300,1775064546177), powerIntervalFromScaled (1557/3200:ℚ) (2049769352193,2064588999462)⟩,⟨powerIntervalFromScaled (601372477306794803/1000000000000000000:ℚ) (4767556550694,4772591371947), powerIntervalFromScaled (671134426960642527/1000000000000000000:ℚ) (5594059805189,5598691924811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/6424368000:ℚ) (1556299823320,1569515364384), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (330685080919747831/500000000000000000:ℚ) (5475904044403,5480605036821), powerIntervalFromScaled (726632226487296209/1000000000000000000:ℚ) (6280410248630,6284574255238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/13705318400:ℚ) (1927456589296,1941934938736), powerIntervalFromScaled (6484584173/12848736000:ℚ) (2221507569873,2236750691062)⟩,⟨powerIntervalFromScaled (310895312188547831/500000000000000000:ℚ) (5005157665365,5010096193917), powerIntervalFromScaled (689516549889696209/1000000000000000000:ℚ) (5818630926284,5823122407519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2049769352193,2064588999462), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (303831569999847831/500000000000000000:ℚ) (4840372964165,4845380029580), powerIntervalFromScaled (677285273599996209/1000000000000000000:ℚ) (5668894904070,5673481559298)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2121067424634,2136070538698)⟩,⟨powerIntervalFromScaled (166737017415566113/250000000000000000:ℚ) (5543304574101,5547966718730), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/12848736000:ℚ) (2221507569873,2236750691062), powerIntervalFromScaled (6484584173/12092928000:ℚ) (2538466653288,2554335598674)⟩,⟨powerIntervalFromScaled (156280390916166113/250000000000000000:ℚ) (5044261307456,5049182428057), powerIntervalFromScaled (13851952527447247/20000000000000000:ℚ) (5856542136265,5861008644537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (8823/16000:ℚ) (2699552963408,2715669342345)⟩,⟨powerIntervalFromScaled (152247047324391113/250000000000000000:ℚ) (4855754886361,4860755888157), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2121067424634,2136070538698), powerIntervalFromScaled (845802061/1606092000:ℚ) (2439474621860,2455168600774)⟩,⟨powerIntervalFromScaled (667611967275618721/1000000000000000000:ℚ) (5551343963569,5556001396334), powerIntervalFromScaled (183157362159712687/250000000000000000:ℚ) (6356056330481,6360161985397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/12092928000:ℚ) (2538466653288,2554335598674), powerIntervalFromScaled (19453752519/34263296000:ℚ) (2878613427365,2894953580396)⟩,⟨powerIntervalFromScaled (623633469313418721/1000000000000000000:ℚ) (5026779999185,5031708955586), powerIntervalFromScaled (172722381443362687/250000000000000000:ℚ) (5835515220619,5839995623098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2699552963408,2715669342345), powerIntervalFromScaled (4671/8000:ℚ) (3061284810766,3077801010124)⟩,⟨powerIntervalFromScaled (605348726340618721/1000000000000000000:ℚ) (4813542671459,4818560146718), powerIntervalFromScaled (168695223690362687/250000000000000000:ℚ) (5638387424670,5642992784950)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2439474621860,2455168600774), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2782314794454,2798541110767)⟩,⟨powerIntervalFromScaled (132672674263498619/200000000000000000:ℚ) (5499959262796,5504646525288), powerIntervalFromScaled (728312428647296449/1000000000000000000:ℚ) (6301574873936,6305722684664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19453752519/34263296000:ℚ) (2878613427365,2894953580396), powerIntervalFromScaled (123207099287/205579776000:ℚ) (3242214604367,3258856252647)⟩,⟨powerIntervalFromScaled (123466371425898619/200000000000000000:ℚ) (4952963442556,4957924528051), powerIntervalFromScaled (684398548096796449/1000000000000000000:ℚ) (5755827184406,5760359260776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3061284810766,3077801010124), powerIntervalFromScaled (9861/16000:ℚ) (3447959433260,3464688046872)⟩,⟨powerIntervalFromScaled (119349735541398619/200000000000000000:ℚ) (4714255745483,4719309880870), powerIntervalFromScaled (666131409756696449/1000000000000000000:ℚ) (5533420338961,5538088253954)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2782314794454,2798541110767), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (654206926771340109/1000000000000000000:ℚ) (5389727390899,5394476330154), powerIntervalFromScaled (89890535278665071/125000000000000000:ℚ) (6186109896280,6190344825592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123207099287/205579776000:ℚ) (3242214604367,3258856252647), powerIntervalFromScaled (6484584173/10278988800:ℚ) (3629525283501,3646284142119)⟩,⟨powerIntervalFromScaled (606225058206340109/1000000000000000000:ℚ) (4823696219878,4828709780666), powerIntervalFromScaled (84141787654752571/125000000000000000:ℚ) (5618357331106,5622974844686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3447959433260,3464688046872), powerIntervalFromScaled (519/800:ℚ) (3859848118212,3876586171126)⟩,⟨powerIntervalFromScaled (583194855305640109/1000000000000000000:ℚ) (4559101839074,4564207274135), powerIntervalFromScaled (81569977293590071/125000000000000000:ℚ) (5369972684024,5374732339030)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (527096249/803046000:ℚ) (3960307473634,3977016660419)⟩,⟨powerIntervalFromScaled (598369449502678621/1000000000000000000:ℚ) (4732917789068,4737965259223), powerIntervalFromScaled (72543285244433903/100000000000000000:ℚ) (6265316023280,6269491518474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/10278988800:ℚ) (3629525283501,3646284142119), powerIntervalFromScaled (71330425903/102789888000:ℚ) (4476243809659,4492628307080)⟩,⟨powerIntervalFromScaled (546808284836578621/1000000000000000000:ℚ) (4150735693597,4155939494095), powerIntervalFromScaled (67746851636653903/100000000000000000:ℚ) (5671129129576,5675714405731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3859848118212,3876586171126), powerIntervalFromScaled (5709/8000:ℚ) (4760297806413,4776386065491)⟩,⟨powerIntervalFromScaled (518432508995478621/1000000000000000000:ℚ) (3840738197777,3845978704967), powerIntervalFromScaled (65443623289543903/100000000000000000:ℚ) (5392479392195,5397226830461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (3960307473634,3977016660419), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (137629829691294511/250000000000000000:ℚ) (4191832026662,4197028429089), powerIntervalFromScaled (678244927171515623/1000000000000000000:ℚ) (5680598740911,5685178158046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/102789888000:ℚ) (4476243809659,4492628307080), powerIntervalFromScaled (6484584173/8565824000:ℚ) (5420615060318,5435724504365)⟩,⟨powerIntervalFromScaled (123956899592419511/250000000000000000:ℚ) (3599252318047,3604496842355), powerIntervalFromScaled (626651293569015623/1000000000000000000:ℚ) (5062251544456,5067164511048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4760297806413,4776386065491), powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782)⟩,⟨powerIntervalFromScaled (115373789131994511/250000000000000000:ℚ) (3242043314734,3247250936699), powerIntervalFromScaled (598245893893615623/1000000000000000000:ℚ) (4731494319760,4736542302011)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (320202100728662769/500000000000000000:ℚ) (5224889165996,5229724323896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/8565824000:ℚ) (5420615060318,5435724504365), powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514)⟩,⟨powerIntervalFromScaled (26396600943173787/500000000000000000:ℚ) (137809858522,138653756455), powerIntervalFromScaled (292814246984212769/500000000000000000:ℚ) (4586840246877,4591937055456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (275615146150762769/500000000000000000:ℚ) (4199719888887,4204914805526)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (239102922067/500000000000:ℚ) (3414446432216,3419678508476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514), powerIntervalFromScaled (6484584173/5139494400:ℚ) (16638194588296,16676918890319)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5400018890319/10000000000000:ℚ) (4075691865147,4080907674992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (519/400:ℚ) (17689075381824,17735204735723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6458304735723/10000000000000:ℚ) (5289500558944,5294302791717)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19925782647894,19988609435756)⟩,⟨powerIntervalFromScaled (343133026757878621/1000000000000000000:ℚ) (2105450090307,2110129561492), powerIntervalFromScaled (817756618110515623/1000000000000000000:ℚ) (7459786215286,7462901930665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/5139494400:ℚ) (16638194588296,16676918890319), powerIntervalFromScaled (71330425903/51394944000:ℚ) (20500109446395,20567415602892)⟩,⟨powerIntervalFromScaled (404510574374178621/1000000000000000000:ℚ) (2675751672551,2680782885662), powerIntervalFromScaled (875637234824115623/1000000000000000000:ℚ) (8241158153411,8243430059985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17689075381824,17735204735723), powerIntervalFromScaled (5709/4000:ℚ) (21794911665957,21872585038099)⟩,⟨powerIntervalFromScaled (509598653726978621/1000000000000000000:ℚ) (3745782457882,3751027203725), powerIntervalFromScaled (1006154178344815623/1000000000000000000:ℚ) (10089640384627,10089768868552)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19925782647894,19988609435756), powerIntervalFromScaled (28806689/20076150:ℚ) (22050593210427,22130356321823)⟩,⟨powerIntervalFromScaled (136083149436718619/200000000000000000:ℚ) (5707101738728,5711664638601), powerIntervalFromScaled (119376424232127571/125000000000000000:ℚ) (9351473303957,9352366802625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/51394944000:ℚ) (20500109446395,20567415602892), powerIntervalFromScaled (149145435979/102789888000:ℚ) (22596151067097,22680418572969)⟩,⟨powerIntervalFromScaled (147569685406738619/200000000000000000:ℚ) (6422116591904,6426170240387), powerIntervalFromScaled (126252202371452571/125000000000000000:ℚ) (10146041963926,10146251873667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21794911665957,21872585038099), powerIntervalFromScaled (11937/8000:ℚ) (24023340840486,24119675194738)⟩,⟨powerIntervalFromScaled (173465729797978619/200000000000000000:ℚ) (8127501667115,8129903115062), powerIntervalFromScaled (144242910143565071/125000000000000000:ℚ) (12315445530198,12319106072611)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (28806689/20076150:ℚ) (22050593210427,22130356321823), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630)⟩,⟨powerIntervalFromScaled (207558611143691113/250000000000000000:ℚ) (7626163488960,7629108901984), powerIntervalFromScaled (282127350316312687/250000000000000000:ℚ) (11922605468949,11925597573188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149145435979/102789888000:ℚ) (22596151067097,22680418572969), powerIntervalFromScaled (6484584173/4282912000:ℚ) (24803509136136,24906606411445)⟩,⟨powerIntervalFromScaled (221197557560441113/250000000000000000:ℚ) (8366936855353,8369062804754), powerIntervalFromScaled (295004208061687687/250000000000000000:ℚ) (12722271455654,12726643109641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (24023340840486,24119675194738), powerIntervalFromScaled (1557/1000:ℚ) (26370117293345,26487132718231)⟩,⟨powerIntervalFromScaled (256877301895166113/250000000000000000:ℚ) (10402623221428,10403209170943), powerIntervalFromScaled (334517365731337687/250000000000000000:ℚ) (15274568807933,15283804434604)⟩⟩])))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26653617290079,26773197986335)⟩,⟨powerIntervalFromScaled (981738806276794803/1000000000000000000:ℚ) (9735116308790,9735488707096), powerIntervalFromScaled (1304202007452796209/1000000000000000000:ℚ) (14715477131646,14723591247634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4282912000:ℚ) (24803509136136,24906606411445), powerIntervalFromScaled (6484584173/4111595520:ℚ) (27123087666071,27246946886053)⟩,⟨powerIntervalFromScaled (1032802290866594803/1000000000000000000:ℚ) (10480660273829,10481362396708), powerIntervalFromScaled (1351576897424596209/1000000000000000000:ℚ) (15499362381126,15509057241821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (26370117293345,26487132718231), powerIntervalFromScaled (519/320:ℚ) (28836202135203,28975986789024)⟩,⟨powerIntervalFromScaled (1189463106587494803/1000000000000000000:ℚ) (12870677840186,12875313562311), powerIntervalFromScaled (1524480887721696209/1000000000000000000:ℚ) (18465422520015,18481589864083)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26653617290079,26773197986335), powerIntervalFromScaled (2052018533/1284873600:ℚ) (27878712409119,28009536392086)⟩,⟨powerIntervalFromScaled (1177606103168213803/1000000000000000000:ℚ) (12684483761582,12688788571856), powerIntervalFromScaled (338810021017160317/250000000000000000:ℚ) (15560502562020,15570323136117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4111595520:ℚ) (27123087666071,27246946886053), powerIntervalFromScaled (6484584173/4030976000:ℚ) (28325233836583,28460218042666)⟩,⟨powerIntervalFromScaled (1224553140767413803/1000000000000000000:ℚ) (13426643917434,13432290425587), powerIntervalFromScaled (350077062281660317/250000000000000000:ℚ) (16318827113911,16330235053241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28836202135203,28975986789024), powerIntervalFromScaled (26469/16000:ℚ) (30114276755458,30266249846846)⟩,⟨powerIntervalFromScaled (1395864587680613803/1000000000000000000:ℚ) (16243557438801,16254805527819), powerIntervalFromScaled (395227857386160317/250000000000000000:ℚ) (19467942603261,19486457727588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (2052018533/1284873600:ℚ) (27878712409119,28009536392086), powerIntervalFromScaled (5234241551/3212184000:ℚ) (29133779443321,29276379055656)⟩,⟨powerIntervalFromScaled (628654674860779513/500000000000000000:ℚ) (13952213719785,13958846043267), powerIntervalFromScaled (57670176273863339/40000000000000000:ℚ) (17026077271161,17039011140858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4030976000:ℚ) (28325233836583,28460218042666), powerIntervalFromScaled (84299594249/51394944000:ℚ) (29555760640657,29702376008370)⟩,⟨powerIntervalFromScaled (650980746233979513/500000000000000000:ℚ) (14678720561142,14686761996876), powerIntervalFromScaled (59374164084719339/40000000000000000:ℚ) (17762705510692,17777273350517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (30114276755458,30266249846846), powerIntervalFromScaled (6747/4000:ℚ) (31422524551281,31587232816229)⟩,⟨powerIntervalFromScaled (740432892177729513/500000000000000000:ℚ) (17702020306736,17716451859643), powerIntervalFromScaled (66913591316155339/40000000000000000:ℚ) (21136083034910,21158666684440)⟩⟩]))

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (29133779443321,29276379055656), powerIntervalFromScaled (10676873539/6424368000:ℚ) (30418933122064,30573848902101)⟩,⟨powerIntervalFromScaled (668692530447861281/500000000000000000:ℚ) (15263206190278,15272418729107), powerIntervalFromScaled (764356034352147427/500000000000000000:ℚ) (18540015832016,18556355234647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84299594249/51394944000:ℚ) (29555760640657,29702376008370), powerIntervalFromScaled (343682961169/205579776000:ℚ) (30814772985579,30973533192263)⟩,⟨powerIntervalFromScaled (689791590314661281/500000000000000000:ℚ) (15968703588860,15979372223687), powerIntervalFromScaled (784340248860247427/500000000000000000:ℚ) (19249250058505,19267246599217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (31422524551281,31587232816229), powerIntervalFromScaled (27507/16000:ℚ) (32761057055982,32939055239537)⟩,⟨powerIntervalFromScaled (783129785845861281/500000000000000000:ℚ) (19206054833844,19223949365129), powerIntervalFromScaled (882616351223947427/500000000000000000:ℚ) (22855181561623,22882155125491)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (30418933122064,30573848902101), powerIntervalFromScaled (1360657997/803046000:ℚ) (31734286339255,31902066913971)⟩,⟨powerIntervalFromScaled (1417820257034782697/1000000000000000000:ℚ) (16616513083508,16628558061446), powerIntervalFromScaled (161609814873588327/100000000000000000:ℚ) (20101376273931,20121413144369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343682961169/205579776000:ℚ) (30814772985579,30973533192263), powerIntervalFromScaled (58361257557/34263296000:ℚ) (32102374156846,32273800286967)⟩,⟨powerIntervalFromScaled (1457404243386282697/1000000000000000000:ℚ) (17295558421287,17309084862045), powerIntervalFromScaled (165327148603548327/100000000000000000:ℚ) (20777415658076,20799108110035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (32761057055982,32939055239537), powerIntervalFromScaled (14013/8000:ℚ) (34129984078647,34321834833739)⟩,⟨powerIntervalFromScaled (1652032650426582697/1000000000000000000:ℚ) (20754773680650,20776410168645), powerIntervalFromScaled (185807494071268327/100000000000000000:ℚ) (24624345305524,24656029829589)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31734286339255,31902066913971), powerIntervalFromScaled (21978918389/12848736000:ℚ) (32403322568133,32577743774578)⟩,⟨powerIntervalFromScaled (304862932909501309/200000000000000000:ℚ) (18462494019048,18478654616952), powerIntervalFromScaled (1635557756936969573/1000000000000000000:ℚ) (20454399874741,20475297290215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58361257557/34263296000:ℚ) (32102374156846,32273800286967), powerIntervalFromScaled (706819674857/411159552000:ℚ) (32756927399208,32934884187275)⟩,⟨powerIntervalFromScaled (312224689261321309/200000000000000000:ℚ) (19114514317789,19132193127519), powerIntervalFromScaled (1671271798206669573/1000000000000000000:ℚ) (21107272804372,21129784544204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (34129984078647,34321834833739), powerIntervalFromScaled (56571/32000:ℚ) (34825879392535,35024869872559)⟩,⟨powerIntervalFromScaled (352776887697341309/200000000000000000:ℚ) (22829794669983,22856702024215), powerIntervalFromScaled (1880270366735069573/1000000000000000000:ℚ) (25053355051862,25086209864921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (21978918389/12848736000:ℚ) (32403322568133,32577743774578), powerIntervalFromScaled (11093654413/6424368000:ℚ) (33079950217674,33261152199047)⟩,⟨powerIntervalFromScaled (7827531620713019/5000000000000000:ℚ) (19192621247351,19210484082320), powerIntervalFromScaled (1678834582545204853/1000000000000000000:ℚ) (21246344933999,21269204313041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706819674857/411159552000:ℚ) (32756927399208,32934884187275), powerIntervalFromScaled (71330425903/41115955200:ℚ) (33418665873144,33603286326509)⟩,⟨powerIntervalFromScaled (8004334036250519/5000000000000000:ℚ) (19826402890966,19845775611138), powerIntervalFromScaled (1713047995291404853/1000000000000000000:ℚ) (21879047376093,21903504637758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (34825879392535,35024869872559), powerIntervalFromScaled (5709/3200:ℚ) (35529413762589,35735687551956)⟩,⟨powerIntervalFromScaled (9038810032914019/5000000000000000:ℚ) (23660485024936,23689579543617), powerIntervalFromScaled (1926288117836104853/1000000000000000000:ℚ) (25950157244459,25985492177455)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (33079950217674,33261152199047), powerIntervalFromScaled (22395699263/12848736000:ℚ) (33764182911479,33952306793439)⟩,⟨powerIntervalFromScaled (200847908547396023/125000000000000000:ℚ) (19933072923824,19952702643375), powerIntervalFromScaled (1722208637368165429/1000000000000000000:ℚ) (22049435405677,22074327485875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/41115955200:ℚ) (33418665873144,33603286326509), powerIntervalFromScaled (239929614401/137053184000:ℚ) (34087602057231,34279020083772)⟩,⟨powerIntervalFromScaled (205081854240771023/125000000000000000:ℚ) (20547184638310,20568309682332), powerIntervalFromScaled (1754879966401465429/1000000000000000000:ℚ) (22660472900986,22686939695073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (35529413762589,35735687551956), powerIntervalFromScaled (57609/32000:ℚ) (36240600455541,36454302100046)⟩,⟨powerIntervalFromScaled (231466202858833523/125000000000000000:ℚ) (24502124614977,24533477684431), powerIntervalFromScaled (1972408168028865429/1000000000000000000:ℚ) (26858777617582,26896670584127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (22395699263/12848736000:ℚ) (33764182911479,33952306793439), powerIntervalFromScaled (226040897/128487360:ℚ) (34456034169897,34651222054473)⟩,⟨powerIntervalFromScaled (412036025077265771/250000000000000000:ℚ) (20683753481700,20705214659142), powerIntervalFromScaled (1765678386682026843/1000000000000000000:ℚ) (22863575430848,22890570895010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239929614401/137053184000:ℚ) (34087602057231,34279020083772), powerIntervalFromScaled (45392089211/25697472000:ℚ) (34763748338490,34962098741212)⟩,⟨powerIntervalFromScaled (420121503721065771/250000000000000000:ℚ) (21276751086380,21299686645593), powerIntervalFromScaled (1796766055355926843/1000000000000000000:ℚ) (23451439423855,23479979548742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (36240600455541,36454302100046), powerIntervalFromScaled (3633/2000:ℚ) (36959452640786,37180727641837)⟩,⟨powerIntervalFromScaled (473946463678815771/250000000000000000:ℚ) (25354621538596,25388304465268), powerIntervalFromScaled (2018628945418426843/1000000000000000000:ℚ) (27779123604107,27819652458666)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (34456034169897,34651222054473), powerIntervalFromScaled (22812480137/12848736000:ℚ) (35155517411747,35357912371351)⟩,⟨powerIntervalFromScaled (1689587459817143383/1000000000000000000:ℚ) (21444570335367,21467927468121), powerIntervalFromScaled (226155292059809049/125000000000000000:ℚ) (23688672034442,23717841508420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/25697472000:ℚ) (34763748338490,34962098741212), powerIntervalFromScaled (732758011549/411159552000:ℚ) (35447117013874,35652535485591)⟩,⟨powerIntervalFromScaled (1720358876676443383/1000000000000000000:ℚ) (22014996566291,22039800608583), powerIntervalFromScaled (229838080987809049/125000000000000000:ℚ) (24251839718046,24282516757975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (36959452640786,37180727641837), powerIntervalFromScaled (58647/32000:ℚ) (37685983391962,37914978200898)⟩,⟨powerIntervalFromScaled (1939929306906043383/1000000000000000000:ℚ) (26217886476678,26253970485562), powerIntervalFromScaled (258118614929146549/125000000000000000:ℚ) (28711105156742,28754347692514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (35155517411747,35357912371351), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35862645956015,36072392027535)⟩,⟨powerIntervalFromScaled (216389002753662153/125000000000000000:ℚ) (22215433704925,22240751212968), powerIntervalFromScaled (1852899031686414823/1000000000000000000:ℚ) (24524634960062,24556049010710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (732758011549/411159552000:ℚ) (35447117013874,35652535485591), powerIntervalFromScaled (123207099287/68526592000:ℚ) (36137720291723,36350343409812)⟩,⟨powerIntervalFromScaled (220033997780249653/125000000000000000:ℚ) (22761818060098,22788548328645), powerIntervalFromScaled (1880694169914114823/1000000000000000000:ℚ) (25061569139743,25094446463019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (37685983391962,37914978200898), powerIntervalFromScaled (29583/16000:ℚ) (38420205688497,38657067700983)⟩,⟨powerIntervalFromScaled (248019827506349653/125000000000000000:ℚ) (27091832553936,27130388787091), powerIntervalFromScaled (2111366599031214823/1000000000000000000:ℚ) (29654634615882,29700668562798)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35862645956015,36072392027535), powerIntervalFromScaled (23229261011/12848736000:ℚ) (36577433023496,36794675202481)⟩,⟨powerIntervalFromScaled (221589561977294023/125000000000000000:ℚ) (22996256455115,23023598679531), powerIntervalFromScaled (1896647054504104101/1000000000000000000:ℚ) (25371376517988,25405105651238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123207099287/68526592000:ℚ) (36137720291723,36350343409812), powerIntervalFromScaled (149145435979/82231910400:ℚ) (36835570293172,37055535514408)⟩,⟨powerIntervalFromScaled (225027991173644023/125000000000000000:ℚ) (23517115059133,23545829071225), powerIntervalFromScaled (1922733085696804101/1000000000000000000:ℚ) (25880525493336,25915666250651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (38420205688497,38657067700983), powerIntervalFromScaled (11937/6400:ℚ) (39162132417105,39407009967613)⟩,⟨powerIntervalFromScaled (253559058633319023/125000000000000000:ℚ) (27976375210732,28017474725903), powerIntervalFromScaled (2157880531017304101/1000000000000000000:ℚ) (30609626587184,30658529610013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (36577433023496,36794675202481), powerIntervalFromScaled (2929706431/1606092000:ℚ) (37299891738392,37524775973327)⟩,⟨powerIntervalFromScaled (1814399622397741411/1000000000000000000:ℚ) (23786953947085,23816385148714), powerIntervalFromScaled (1940485022829931581/1000000000000000000:ℚ) (26228811444990,26264926104040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149145435979/82231910400:ℚ) (36835570293172,37055535514408), powerIntervalFromScaled (188052941017/102789888000:ℚ) (37540679053536,37768124708994)⟩,⟨powerIntervalFromScaled (1840213349365341411/1000000000000000000:ℚ) (24280789433082,24311544479056), powerIntervalFromScaled (1964819896396631581/1000000000000000000:ℚ) (26708608906770,26746076029628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (39162132417105,39407009967613), powerIntervalFromScaled (15051/8000:ℚ) (39911776373260,40164818729625)⟩,⟨powerIntervalFromScaled (2072869561758641411/1000000000000000000:ℚ) (28871432084296,28915145853613), powerIntervalFromScaled (2204489298459731581/1000000000000000000:ℚ) (31575997827918,31627847524475)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (37299891738392,37524775973327), powerIntervalFromScaled (47083693333/25697472000:ℚ) (37664002038910,37892762328746)⟩,⟨powerIntervalFromScaled (467872302154817983/250000000000000000:ℚ) (24883349505950,24915739296044), powerIntervalFromScaled (973708495003470529/500000000000000000:ℚ) (26365208293492,26401706163248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188052941017/102789888000:ℚ) (37540679053536,37768124708994), powerIntervalFromScaled (1510908112309/822319104000:ℚ) (37895959206212,38127197224779)⟩,⟨powerIntervalFromScaled (473891985033417983/250000000000000000:ℚ) (25350382473389,25384053712156), powerIntervalFromScaled (985430239805120529/500000000000000000:ℚ) (26828128158524,26865934112497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (39911776373260,40164818729625), powerIntervalFromScaled (120927/64000:ℚ) (40289496285658,40546677310596)⟩,⟨powerIntervalFromScaled (533169418026517983/250000000000000000:ℚ) (30091004579638,30138344132508), powerIntervalFromScaled (1106404244095970529/500000000000000000:ℚ) (31749469866470,31801853036161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (47083693333/25697472000:ℚ) (37664002038910,37892762328746), powerIntervalFromScaled (4729208377/2569747200:ℚ) (38030035129884,38262708316538)⟩,⟨powerIntervalFromScaled (1892571204048274201/1000000000000000000:ℚ) (25292109813579,25325620486455), powerIntervalFromScaled (393843389700512233/200000000000000000:ℚ) (26795592665896,26833306307751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1510908112309/822319104000:ℚ) (37895959206212,38127197224779), powerIntervalFromScaled (252898782747/137053184000:ℚ) (38253058523653,38488123813690)⟩,⟨powerIntervalFromScaled (1915766920778474201/1000000000000000000:ℚ) (25744250192541,25779011707796), powerIntervalFromScaled (398351699643552233/200000000000000000:ℚ) (27242900928417,27281888631273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (40289496285658,40546677310596), powerIntervalFromScaled (60723/32000:ℚ) (40669150262626,40930507620679)⟩,⟨powerIntervalFromScaled (2155120628723074201/1000000000000000000:ℚ) (30552698662497,30601429448524), powerIntervalFromScaled (447199375783332233/200000000000000000:ℚ) (32234559168531,32288441295863)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (38030035129884,38262708316538), powerIntervalFromScaled (47500474207/25697472000:ℚ) (38397992625364,38634615668294)⟩,⟨powerIntervalFromScaled (382734483553859523/200000000000000000:ℚ) (25703320553318,25737968366340), powerIntervalFromScaled (497759598301622793/250000000000000000:ℚ) (27228575615620,27267522352082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252898782747/137053184000:ℚ) (38253058523653,38488123813690), powerIntervalFromScaled (304775456131/164463820800:ℚ) (38611978486730,38850906064485)⟩,⟨powerIntervalFromScaled (387194951429239523/200000000000000000:ℚ) (26140184013084,26176050214607), powerIntervalFromScaled (503166858206397793/250000000000000000:ℚ) (27659874793249,27700059625174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (40669150262626,40930507620679), powerIntervalFromScaled (24393/12800:ℚ) (41050739878568,41316311349452)⟩,⟨powerIntervalFromScaled (435516786208699523/200000000000000000:ℚ) (31017004928495,31067144889682), powerIntervalFromScaled (564801990330572793/250000000000000000:ℚ) (32722418603431,32777818787006)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (47500474207/25697472000:ℚ) (38397992625364,38634615668294), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38767876133648,39008486109514)⟩,⟨powerIntervalFromScaled (1934792702158895951/1000000000000000000:ℚ) (26116971954882,26152773154878), powerIntervalFromScaled (251610145657236717/125000000000000000:ℚ) (27664147335809,27704344480966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304775456131/164463820800:ℚ) (38611978486730,38850906064485), powerIntervalFromScaled (382590466207/205579776000:ℚ) (38972720571198,39215545560500)⟩,⟨powerIntervalFromScaled (1956191288295495951/1000000000000000000:ℚ) (26538172433400,26575157702083), powerIntervalFromScaled (254198388794561717/125000000000000000:ℚ) (28079038102188,28120435415596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (41050739878568,41316311349452), powerIntervalFromScaled (30621/16000:ℚ) (41434266702448,41704090180727)⟩,⟨powerIntervalFromScaled (2200067427479295951/1000000000000000000:ℚ) (31483913790724,31535480857880), powerIntervalFromScaled (285305196547399217/125000000000000000:ℚ) (33213038536708,33269975866181)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38767876133648,39008486109514), powerIntervalFromScaled (47917255081/25697472000:ℚ) (39139687257331,39384321359648)⟩,⟨powerIntervalFromScaled (1955931911349019909/1000000000000000000:ℚ) (26533054374566,26570025197762), powerIntervalFromScaled (508686276920725219/250000000000000000:ℚ) (28102298144242,28143763003667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (382590466207/205579776000:ℚ) (38972720571198,39215545560500), powerIntervalFromScaled (512282149667/274106368000:ℚ) (39335286247731,39582043879688)⟩,⟨powerIntervalFromScaled (1976416355104019909/1000000000000000000:ℚ) (26938204074402,26976322762203), powerIntervalFromScaled (513629339921725219/250000000000000000:ℚ) (28500379325286,28543004444741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (41434266702448,41704090180727), powerIntervalFromScaled (123003/64000:ℚ) (41819732297830,42093845792591)⟩,⟨powerIntervalFromScaled (2222570968229019909/1000000000000000000:ℚ) (31953415775829,32006427868502), powerIntervalFromScaled (576424387744300219/250000000000000000:ℚ) (33706409445988,33764903001975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (47917255081/25697472000:ℚ) (39139687257331,39384321359648), powerIntervalFromScaled (24062822759/12848736000:ℚ) (39513427593345,39762123132154)⟩,⟨powerIntervalFromScaled (61784059412285143/31250000000000000:ℚ) (26951558292038,26989714963993), powerIntervalFromScaled (411326013071692781/200000000000000000:ℚ) (28543018480211,28585768350879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (512282149667/274106368000:ℚ) (39335286247731,39582043879688), powerIntervalFromScaled (45392089211/24185856000:ℚ) (39699676981967,39950402594665)⟩,⟨powerIntervalFromScaled (62395306257285143/31250000000000000:ℚ) (27340267676632,27379534106525), powerIntervalFromScaled (415091602321912781/200000000000000000:ℚ) (28923887050660,28967755272802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (41819732297830,42093845792591), powerIntervalFromScaled (61761/32000:ℚ) (42207138222921,42485579857454)⟩,⟨powerIntervalFromScaled (35079600081922259/15625000000000000:ℚ) (32425501521350,32479976547764), powerIntervalFromScaled (465795147577692781/200000000000000000:ℚ) (34202521918391,34262590772381)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (39513427593345,39762123132154), powerIntervalFromScaled (9666807191/5139494400:ℚ) (39889098733009,40141893134533)⟩,⟨powerIntervalFromScaled (1998266529232391811/1000000000000000000:ℚ) (27372474307227,27411833042770), powerIntervalFromScaled (2078535884975143821/1000000000000000000:ℚ) (28986298901470,29030351071668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/24185856000:ℚ) (39699676981967,39950402594665), powerIntervalFromScaled (1549815617347/822319104000:ℚ) (40065894234541,40320623272745)⟩,⟨powerIntervalFromScaled (2016891468094591811/1000000000000000000:ℚ) (27744352097473,27784780563404), powerIntervalFromScaled (2096408898796343821/1000000000000000000:ℚ) (29349549981742,29394676575216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (42207138222921,42485579857454), powerIntervalFromScaled (124041/64000:ℚ) (42596486030613,42879294042091)⟩,⟨powerIntervalFromScaled (2267637592189991811/1000000000000000000:ℚ) (32900161773151,32956117630141), powerIntervalFromScaled (2352275975730943821/1000000000000000000:ℚ) (34701366648007,34763029862273)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (9666807191/5139494400:ℚ) (39889098733009,40141893134533), powerIntervalFromScaled (6067803299/3212184000:ℚ) (40266702262070,40523633068384)⟩,⟨powerIntervalFromScaled (2019461654663290937/1000000000000000000:ℚ) (27795793137330,27836370140499), powerIntervalFromScaled (131278900937717529/62500000000000000:ℚ) (29432130081350,29477501830593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1549815617347/822319104000:ℚ) (40065894234541,40320623272745), powerIntervalFromScaled (6484584173/3426329600:ℚ) (40433939461126,40692707475984)⟩,⟨powerIntervalFromScaled (2037141204816490937/1000000000000000000:ℚ) (28150446308432,28192051075273), powerIntervalFromScaled (132335615985217529/62500000000000000:ℚ) (29777356934660,29823757140046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (42596486030613,42879294042091), powerIntervalFromScaled (1557/800:ℚ) (42987777268521,43274990007681)⟩,⟨powerIntervalFromScaled (2290200384423690937/1000000000000000000:ℚ) (33377387382925,33434841955880), powerIntervalFromScaled (148474881808323779/62500000000000000:ℚ) (35202934433464,35266211060983)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (40266702262070,40523633068384), powerIntervalFromScaled (48750816829/25697472000:ℚ) (40646239760745,40907344629449)⟩,⟨powerIntervalFromScaled (255084392288241371/125000000000000000:ℚ) (28221505613924,28263317077910), powerIntervalFromScaled (2122409505659361673/1000000000000000000:ℚ) (29880502805927,29927211404879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3426329600:ℚ) (40433939461126,40692707475984), powerIntervalFromScaled (1562784785693/822319104000:ℚ) (40803814112472,41066656761217)⟩,⟨powerIntervalFromScaled (257174857276441371/125000000000000000:ℚ) (28558539392533,28601334696040), powerIntervalFromScaled (2138340718836161673/1000000000000000000:ℚ) (30207296835664,30254985865412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (42987777268521,43274990007681), powerIntervalFromScaled (125079/64000:ℚ) (43381013479021,43672669409854)⟩,⟨powerIntervalFromScaled (289097829868878871/125000000000000000:ℚ) (33857169305787,33916140468590), powerIntervalFromScaled (2398941983699861673/1000000000000000000:ℚ) (35707216175576,35772125259941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (40646239760745,40907344629449), powerIntervalFromScaled (24479603633/12848736000:ℚ) (41027712803767,41293029507652)⟩,⟨powerIntervalFromScaled (2061906842573302219/1000000000000000000:ℚ) (28649602680183,28692664787268), powerIntervalFromScaled (1072188504435016451/500000000000000000:ℚ) (30331407971287,30379470681680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1562784785693/822319104000:ℚ) (40803814112472,41066656761217), powerIntervalFromScaled (784634684933/411159552000:ℚ) (41175519634437,41442472680099)⟩,⟨powerIntervalFromScaled (2077664277746002219/1000000000000000000:ℚ) (28968620541798,29012620588570), powerIntervalFromScaled (1079660663057366451/500000000000000000:ℚ) (30639358718661,30688351757024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (43381013479021,43672669409854), powerIntervalFromScaled (62799/32000:ℚ) (43776196199298,44072333898729)⟩,⟨powerIntervalFromScaled (2335384214400902219/1000000000000000000:ℚ) (34339498597947,34400004212915), powerIntervalFromScaled (1211153723988866451/500000000000000000:ℚ) (36214202875043,36280763450387)⟩⟩])

private theorem firstRRRRLLLChecked : firstRRRRLLL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def firstRRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (41027712803767,41293029507652), powerIntervalFromScaled (49167597703/25697472000:ℚ) (41411122960425,41680689387151)⟩,⟨powerIntervalFromScaled (2083156631441481761/1000000000000000000:ℚ) (29080075388186,29124404309689), powerIntervalFromScaled (2166364778243549447/1000000000000000000:ℚ) (30784836580939,30834270655493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784634684933/411159552000:ℚ) (41175519634437,41442472680099), powerIntervalFromScaled (525251318013/274106368000:ℚ) (41549057468031,41820156779143)⟩,⟨powerIntervalFromScaled (2097937314508481761/1000000000000000000:ℚ) (29380679054794,29425898022233), powerIntervalFromScaled (2180311517442749447/1000000000000000000:ℚ) (31073531722844,31123843925815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (43776196199298,44072333898729), powerIntervalFromScaled (126117/64000:ℚ) (44173326961373,44473985118959)⟩,⟨powerIntervalFromScaled (2358004970994581761/1000000000000000000:ℚ) (34824366414466,34886424332301), powerIntervalFromScaled (2445694351424349447/1000000000000000000:ℚ) (36723885630279,36792116721194)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (41411122960425,41680689387151), powerIntervalFromScaled (98543585843/51394944000:ℚ) (41603554945293,41875260477119)⟩,⟨powerIntervalFromScaled (84519319882144829/40000000000000000:ℚ) (29687662449301,29733794894731), powerIntervalFromScaled (1084433061054944107/500000000000000000:ℚ) (30836551981160,30886143075384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (525251318013/274106368000:ℚ) (41549057468031,41820156779143), powerIntervalFromScaled (3157992492251/1644638208000:ℚ) (41736513950687,42009699878113)⟩,⟨powerIntervalFromScaled (85071057912568829/40000000000000000:ℚ) (29969970535930,30016947045243), powerIntervalFromScaled (1091155031104644107/500000000000000000:ℚ) (31114970191333,31165408754230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (44173326961373,44473985118959), powerIntervalFromScaled (252753/128000:ℚ) (44372623335442,44675556265799)⟩,⟨powerIntervalFromScaled (95568135885936829/40000000000000000:ℚ) (35496567708598,35560793635178), powerIntervalFromScaled (1224447850488944107/500000000000000000:ℚ) (36793827299087,36862288421354)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (98543585843/51394944000:ℚ) (41603554945293,41875260477119), powerIntervalFromScaled (2468799407/1284873600:ℚ) (41796471794609,42070325946377)⟩,⟨powerIntervalFromScaled (212366756890671549/100000000000000000:ℚ) (29906268805080,29953054520841), powerIntervalFromScaled (2179828109427844681/1000000000000000000:ℚ) (31063511178218,31113792837027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3157992492251/1644638208000:ℚ) (41736513950687,42009699878113), powerIntervalFromScaled (395559634553/205579776000:ℚ) (41924429049448,42199710599756)⟩,⟨powerIntervalFromScaled (213696346944611549/100000000000000000:ℚ) (30179001733969,30226605673320), powerIntervalFromScaled (2192766574765744681/1000000000000000000:ℚ) (31332059963303,31383161794878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252753/128000:ℚ) (44372623335442,44675556265799), powerIntervalFromScaled (31659/16000:ℚ) (44572407292152,44877624709765)⟩,⟨powerIntervalFromScaled (240057440792161549/100000000000000000:ℚ) (35742564084490,35807587980882), powerIntervalFromScaled (2460557985766644681/1000000000000000000:ℚ) (37048971092231,37118272968599)⟩⟩]))

private theorem firstRRRRLLRChecked : firstRRRRLLR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def firstRRRRLL : SmallRowFastTree := .split firstRRRRLLL firstRRRRLLR

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLLChecked firstRRRRLLRChecked

private def firstRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (41796471794609,42070325946377), powerIntervalFromScaled (98960366717/51394944000:ℚ) (41989873703021,42265886003843)⟩,⟨powerIntervalFromScaled (2134356614516496101/1000000000000000000:ℚ) (30125467513569,30172910566127), powerIntervalFromScaled (2190795052696565943/1000000000000000000:ℚ) (31291092722086,31342069222269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (395559634553/205579776000:ℚ) (41924429049448,42199710599756), powerIntervalFromScaled (1056987220199/548212736000:ℚ) (42112802943092,42390189135955)⟩,⟨powerIntervalFromScaled (2147152340000396101/1000000000000000000:ℚ) (30388524424299,30436759348451), powerIntervalFromScaled (2203225365907765943/1000000000000000000:ℚ) (31549668262889,31601437108006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (44572407292152,44877624709765), powerIntervalFromScaled (253791/128000:ℚ) (44772679021573,45080190654917)⟩,⟨powerIntervalFromScaled (2411950164270796101/1000000000000000000:ℚ) (35989193679549,36055020032919), powerIntervalFromScaled (2472225517803965943/1000000000000000000:ℚ) (37304780331466,37374927680116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (98960366717/51394944000:ℚ) (41989873703021,42265886003843), powerIntervalFromScaled (49584378577/25697472000:ℚ) (42183760864847,42461940858080)⟩,⟨powerIntervalFromScaled (2145050117365317269/1000000000000000000:ℚ) (30345257493054,30393361947484), powerIntervalFromScaled (68805216697131229/31250000000000000:ℚ) (31519295528838,31570971146032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1056987220199/548212736000:ℚ) (42112802943092,42390189135955), powerIntervalFromScaled (317744624477/164463820800:ℚ) (42301635810100,42581135678280)⟩,⟨powerIntervalFromScaled (2157343041372417269/1000000000000000000:ℚ) (30598537304691,30647406764737), powerIntervalFromScaled (69177700510256229/31250000000000000:ℚ) (31767793773111,31820233373088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (44772679021573,45080190654917), powerIntervalFromScaled (25431/12800:ℚ) (44973438713459,45283254304984)⟩,⟨powerIntervalFromScaled (2423330649220517269/1000000000000000000:ℚ) (36236455421171,36303088717211), powerIntervalFromScaled (77621821218706229/31250000000000000:ℚ) (37561253941654,37632251479547)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (42183760864847,42461940858080), powerIntervalFromScaled (99377147591/51394944000:ℚ) (42378133474071,42658490717303)⟩,⟨powerIntervalFromScaled (2155748061027932833/1000000000000000000:ℚ) (30565637668055,30614407588032), powerIntervalFromScaled (2212743736752595739/1000000000000000000:ℚ) (31748118520704,31800497529391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317744624477/164463820800:ℚ) (42301635810100,42581135678280), powerIntervalFromScaled (3183930828943/1644638208000:ℚ) (42490927828659,42772550417990)⟩,⟨powerIntervalFromScaled (2167535555553232833/1000000000000000000:ℚ) (30809039079055,30858546622409), powerIntervalFromScaled (2224149706821295739/1000000000000000000:ℚ) (31986435183061,32039549275666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (44973438713459,45283254304984), powerIntervalFromScaled (254829/128000:ℚ) (45174686557249,45486815863358)⟩,⟨powerIntervalFromScaled (2434715845889132833/1000000000000000000:ℚ) (36484348242449,36551792965367), powerIntervalFromScaled (2495576251358095739/1000000000000000000:ℚ) (37818390853276,37890243296152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (99377147591/51394944000:ℚ) (42378133474071,42658490717303), powerIntervalFromScaled (24896384507/12848736000:ℚ) (42572991724348,42855535789373)⟩,⟨powerIntervalFromScaled (2166450429169178687/1000000000000000000:ℚ) (30786606969224,30836046417023), powerIntervalFromScaled (2223725442615243657/1000000000000000000:ℚ) (31977560625981,32030647299481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3183930828943/1644638208000:ℚ) (42490927828659,42772550417990), powerIntervalFromScaled (265867951093/137053184000:ℚ) (42680679176659,42964433546030)⟩,⟨powerIntervalFromScaled (2177729864627978687/1000000000000000000:ℚ) (31020028457353,31070177627750), powerIntervalFromScaled (2234615218280943657/1000000000000000000:ℚ) (32205591187817,32259383507269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (45174686557249,45486815863358), powerIntervalFromScaled (63837/32000:ℚ) (45376422742072,45690875533102)⟩,⟨powerIntervalFromScaled (2446105737486978687/1000000000000000000:ℚ) (36732871082086,36801131714610), powerIntervalFromScaled (2507259416988143657/1000000000000000000:ℚ) (38076190002382,38148902064753)⟩⟩]))

private theorem firstRRRRLRLChecked : firstRRRRLRL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (42572991724348,42855535789373), powerIntervalFromScaled (19958785693/10278988800:ℚ) (42768335809006,43053076281806)⟩,⟨powerIntervalFromScaled (272144650693002713/125000000000000000:ℚ) (31008164333288,31058277369782), powerIntervalFromScaled (1117356017288915417/500000000000000000:ℚ) (32207620778988,32261419389458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265867951093/137053184000:ℚ) (42680679176659,42964433546030), powerIntervalFromScaled (188052941017/96743424000:ℚ) (42870890031699,43156785253033)⟩,⟨powerIntervalFromScaled (273490743846890213/125000000000000000:ℚ) (31231504155537,31282298493033), powerIntervalFromScaled (1122541465850265417/500000000000000000:ℚ) (32425260488400,32479734765361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (45376422742072,45690875533102), powerIntervalFromScaled (255867/128000:ℚ) (45578647456742,45895433516948)⟩,⟨powerIntervalFromScaled (307187538414552713/125000000000000000:ℚ) (36982022884359,37051103907732), powerIntervalFromScaled (1259473879046015417/500000000000000000:ℚ) (38334650330532,38408226725678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (19958785693/10278988800:ℚ) (42768335809006,43053076281806), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42964165921044,43251112401771)⟩,⟨powerIntervalFromScaled (2187868373996970353/1000000000000000000:ℚ) (31230308702992,31281099387645), powerIntervalFromScaled (449140699083338213/200000000000000000:ℚ) (32438297919988,32492812738416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188052941017/96743424000:ℚ) (42870890031699,43156785253033), powerIntervalFromScaled (1601692290731/822319104000:ℚ) (43061560571085,43349605729325)⟩,⟨powerIntervalFromScaled (2198123796266270353/1000000000000000000:ℚ) (31443464895501,31494907936469), powerIntervalFromScaled (451110565634418213/200000000000000000:ℚ) (32645441791708,32700601753281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (45578647456742,45895433516948), powerIntervalFromScaled (128193/64000:ℚ) (45781360889765,46100490017299)⟩,⟨powerIntervalFromScaled (2468899538770570353/1000000000000000000:ℚ) (37231802599049,37301708493022), powerIntervalFromScaled (506128251393898213/200000000000000000:ℚ) (38593770784737,38668216224703)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42964165921044,43251112401771), powerIntervalFromScaled (100210709339/51394944000:ℚ) (43160482253135,43449644356088)⟩,⟨powerIntervalFromScaled (1099291959230204351/500000000000000000:ℚ) (31453039027006,31504511417874), powerIntervalFromScaled (1128349904000738249/500000000000000000:ℚ) (32669590995109,32724826291308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1601692290731/822319104000:ℚ) (43061560571085,43349605729325), powerIntervalFromScaled (213991277709/109642547200:ℚ) (43252690971833,43542895164922)⟩,⟨powerIntervalFromScaled (1104161691732254351/500000000000000000:ℚ) (31655909404999,31708004682126), powerIntervalFromScaled (1133012444442438249/500000000000000000:ℚ) (32866133810444,32921983180170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (45781360889765,46100490017299), powerIntervalFromScaled (51381/25600:ℚ) (45984563229336,46306045236228)⟩,⟨powerIntervalFromScaled (1240151707666254351/500000000000000000:ℚ) (37482209181383,37552944424216), powerIntervalFromScaled (1271169948007738249/500000000000000000:ℚ) (38853550317395,38928869512985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (100210709339/51394944000:ℚ) (43160482253135,43449644356088), powerIntervalFromScaled (784524217/401523000:ℚ) (43357284997628,43648672351237)⟩,⟨powerIntervalFromScaled (2209303822954558111/1000000000000000000:ℚ) (31676354259875,31728512413601), powerIntervalFromScaled (1133850477647803279/500000000000000000:ℚ) (32901498956304,32957458998910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (213991277709/109642547200:ℚ) (43252690971833,43542895164922), powerIntervalFromScaled (201022109363/102789888000:ℚ) (43444281410666,43736653749532)⟩,⟨powerIntervalFromScaled (2218524694824358111/1000000000000000000:ℚ) (31868836417598,31921587459886), powerIntervalFromScaled (1138249547562553279/500000000000000000:ℚ) (33087335263067,33143877760923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (45984563229336,46306045236228), powerIntervalFromScaled (16089/8000:ℚ) (46188254663341,46512099375482)⟩,⟨powerIntervalFromScaled (2491711920574658111/1000000000000000000:ℚ) (37733241591978,37804810660439), powerIntervalFromScaled (1277021828860053279/500000000000000000:ℚ) (39113987886245,39190185547019)⟩⟩]))

private theorem firstRRRRLRRChecked : firstRRRRLRR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split firstRRRRLRL firstRRRRLRR

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRRLRLChecked firstRRRRLRRChecked

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (43357284997628,43648672351237), powerIntervalFromScaled (100627490213/51394944000:ℚ) (43554574346546,43848196593350)⟩,⟨powerIntervalFromScaled (444005614317242247/200000000000000000:ℚ) (31900253361947,31953101333758), powerIntervalFromScaled (569676730088444103/250000000000000000:ℚ) (33134020761250,33190709817719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201022109363/102789888000:ℚ) (43444281410666,43736653749532), powerIntervalFromScaled (3222838333981/1644638208000:ℚ) (43636332064021,43930881672558)⟩,⟨powerIntervalFromScaled (445745542578002247/200000000000000000:ℚ) (32082244672603,32135655005365), powerIntervalFromScaled (571743857068644103/250000000000000000:ℚ) (33309044873724,33366284216118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (46188254663341,46512099375482), powerIntervalFromScaled (257943/128000:ℚ) (46392435379362,46718652636484)⟩,⟨powerIntervalFromScaled (500625007631502247/200000000000000000:ℚ) (37984898796781,38057306166137), powerIntervalFromScaled (641438131166794103/250000000000000000:ℚ) (39375082454305,39452163288574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (100627490213/51394944000:ℚ) (43554574346546,43848196593350), powerIntervalFromScaled (2016717613/1027898880:ℚ) (43752350491592,44048217288220)⟩,⟨powerIntervalFromScaled (2230756648548193717/1000000000000000000:ℚ) (32124735299307,32178277143014), powerIntervalFromScaled (2289717686322405893/1000000000000000000:ℚ) (33367155373315,33424577709918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3222838333981/1644638208000:ℚ) (43636332064021,43930881672558), powerIntervalFromScaled (538220486359/274106368000:ℚ) (43828843108047,44125579123096)⟩,⟨powerIntervalFromScaled (2238932420295693717/1000000000000000000:ℚ) (32296132915014,32350206059873), powerIntervalFromScaled (2297453869810005893/1000000000000000000:ℚ) (33531261372192,33589201271960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (46392435379362,46718652636484), powerIntervalFromScaled (129231/64000:ℚ) (46597105564672,46925705220329)⟩,⟨powerIntervalFromScaled (2514542751829793717/1000000000000000000:ℚ) (38237179767028,38310429911047), powerIntervalFromScaled (2577466479533305893/1000000000000000000:ℚ) (39636832989812,39714801704634)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (43752350491592,44048217288220), powerIntervalFromScaled (101044271087/51394944000:ℚ) (43950613624147,44248734641300)⟩,⟨powerIntervalFromScaled (2241489538118723729/1000000000000000000:ℚ) (32349799043722,32404038811712), powerIntervalFromScaled (2300733236438750117/1000000000000000000:ℚ) (33600901761491,33659061643307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (538220486359/274106368000:ℚ) (43828843108047,44125579123096), powerIntervalFromScaled (3235807502327/1644638208000:ℚ) (44021814718605,44320746289939)⟩,⟨powerIntervalFromScaled (2249138799764223729/1000000000000000000:ℚ) (32510499895459,32565239370344), powerIntervalFromScaled (2307934401302650117/1000000000000000000:ℚ) (33753983493829,33812627660232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (46597105564672,46925705220329), powerIntervalFromScaled (258981/128000:ℚ) (46802265406240,47133257327791)⟩,⟨powerIntervalFromScaled (2525965045426723729/1000000000000000000:ℚ) (38490083479172,38564180870117), powerIntervalFromScaled (2589185505087850117/1000000000000000000:ℚ) (39899238466187,39978099767363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (101044271087/51394944000:ℚ) (43950613624147,44248734641300), powerIntervalFromScaled (25313165381/12848736000:ℚ) (44149363935271,44449748857701)⟩,⟨powerIntervalFromScaled (112611336233015491/50000000000000000:ℚ) (32575443572565,32630385315802), powerIntervalFromScaled (2311753554029120717/1000000000000000000:ℚ) (33835258900307,33894160591224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3235807502327/1644638208000:ℚ) (44021814718605,44320746289939), powerIntervalFromScaled (6484584173/3289276416:ℚ) (44215247071269,44516383361578)⟩,⟨powerIntervalFromScaled (112967341705305491/50000000000000000:ℚ) (32725344370129,32780753689279), powerIntervalFromScaled (2318417004416820717/1000000000000000000:ℚ) (33977209979504,34036562118227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (46802265406240,47133257327791), powerIntervalFromScaled (519/256:ℚ) (47007915090730,47341309159321)⟩,⟨powerIntervalFromScaled (126869595143480491/50000000000000000:ℚ) (38743608914834,38818558023462), powerIntervalFromScaled (2600909584191120717/1000000000000000000:ℚ) (40162297861957,40242056454027)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (44149363935271,44449748857701), powerIntervalFromScaled (101461051961/51394944000:ℚ) (44348601615706,44651260142198)⟩,⟨powerIntervalFromScaled (1131484096309587151/500000000000000000:ℚ) (32801667868760,32857315636782), powerIntervalFromScaled (2322778622509034767/1000000000000000000:ℚ) (34070225769797,34129873532504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3289276416:ℚ) (44215247071269,44516383361578), powerIntervalFromScaled (1082925556891/548212736000:ℚ) (44409140341332,44712490526200)⟩,⟨powerIntervalFromScaled (1134778253109487151/500000000000000000:ℚ) (32940665100730,32996747774686), powerIntervalFromScaled (2328901660909234767/1000000000000000000:ℚ) (34200939575546,34261003388692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (47007915090730,47341309159321), powerIntervalFromScaled (260019/128000:ℚ) (47214054804505,47549860915050)⟩,⟨powerIntervalFromScaled (1274411654082537151/500000000000000000:ℚ) (38997755060752,39073560356311), powerIntervalFromScaled (2612638699794234767/1000000000000000000:ℚ) (40426010160720,40506670746961)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (101461051961/51394944000:ℚ) (44348601615706,44651260142198), powerIntervalFromScaled (50834721199/25697472000:ℚ) (44548326855876,44853268699228)⟩,⟨powerIntervalFromScaled (56842848163110639/25000000000000000:ℚ) (33028470920718,33084828761633), powerIntervalFromScaled (291726053172792271/125000000000000000:ℚ) (34305801355429,34366199451415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1082925556891/548212736000:ℚ) (44409140341332,44712490526200), powerIntervalFromScaled (1627630627423/822319104000:ℚ) (44603494703799,44909067971692)⟩,⟨powerIntervalFromScaled (56994194977175639/25000000000000000:ℚ) (33156460854427,33213220390033), powerIntervalFromScaled (292423544078592271/125000000000000000:ℚ) (34425171033696,34485950219785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (47214054804505,47549860915050), powerIntervalFromScaled (130269/64000:ℚ) (47420684733625,47758912794786)⟩,⟨powerIntervalFromScaled (64006481135108139/25000000000000000:ℚ) (39252520908728,39329186858955), powerIntervalFromScaled (328046604367267271/125000000000000000:ℚ) (40690374351090,40771941633506)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (44548326855876,44853268699228), powerIntervalFromScaled (20375566567/10278988800:ℚ) (44748539845888,45055774732892)⟩,⟨powerIntervalFromScaled (1142231955493916257/500000000000000000:ℚ) (33255851722288,33312923682772), powerIntervalFromScaled (1172421473119913441/500000000000000000:ℚ) (34541984648039,34603137337586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1627630627423/822319104000:ℚ) (44603494703799,44909067971692), powerIntervalFromScaled (3261745839019/1644638208000:ℚ) (44798310333396,45106115885642)⟩,⟨powerIntervalFromScaled (1144990347890066257/500000000000000000:ℚ) (33372730403787,33430170304187), powerIntervalFromScaled (1174938530757413441/500000000000000000:ℚ) (34649903111040,34711401365004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (47420684733625,47758912794786), powerIntervalFromScaled (261057/128000:ℚ) (47627805063851,47968464998022)⟩,⟨powerIntervalFromScaled (1285849849381366257/500000000000000000:ℚ) (39507905455583,39585436526699), powerIntervalFromScaled (1318055986376413441/500000000000000000:ℚ) (40955389426643,41037868105969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (20375566567/10278988800:ℚ) (44748539845888,45055774732892), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44949240775535,45258778446959)⟩,⟨powerIntervalFromScaled (573804532675558271/250000000000000000:ℚ) (33483809272680,33541599397975), powerIntervalFromScaled (18847057350074469/8000000000000000:ℚ) (34778774643785,34840686185968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3261745839019/1644638208000:ℚ) (44798310333396,45106115885642), powerIntervalFromScaled (136176267633/68526592000:ℚ) (44993587404565,45303634455338)⟩,⟨powerIntervalFromScaled (575048794863258271/250000000000000000:ℚ) (33589472526722,33647596291363), powerIntervalFromScaled (18882942156777669/8000000000000000:ℚ) (34875134569961,34937355583145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (47627805063851,47968464998022), powerIntervalFromScaled (32697/16000:ℚ) (47835415980644,48178517723930)⟩,⟨powerIntervalFromScaled (645786163124633271/250000000000000000:ℚ) (39763907703096,39842308359806), powerIntervalFromScaled (21182848771651269/8000000000000000:ℚ) (41221054385866,41304449161557)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44949240775535,45258778446959), powerIntervalFromScaled (102294613709/51394944000:ℚ) (45150429834294,45462280044862)⟩,⟨powerIntervalFromScaled (2305976570441495883/1000000000000000000:ℚ) (33712342576419,33770854910329), powerIntervalFromScaled (2366926076704075177/1000000000000000000:ℚ) (35016170344080,35078844996760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136176267633/68526592000:ℚ) (44993587404565,45303634455338), powerIntervalFromScaled (654943001473/328927641600:ℚ) (45189326091467,45501623867771)⟩,⟨powerIntervalFromScaled (2310411233344495883/1000000000000000000:ℚ) (33806686006436,33865497131059), powerIntervalFromScaled (2370860458994975177/1000000000000000000:ℚ) (35100864178088,35163811638242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (47835415980644,48178517723930), powerIntervalFromScaled (52419/25600:ℚ) (48043517669164,48389071171368)⟩,⟨powerIntervalFromScaled (2594594090952395883/1000000000000000000:ℚ) (40020526657958,40099801363444), powerIntervalFromScaled (2659605189354675177/1000000000000000000:ℚ) (41487368232112,41571683802344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (102294613709/51394944000:ℚ) (45150429834294,45462280044862), powerIntervalFromScaled (51251502073/25697472000:ℚ) (45352107211330,45666279729704)⟩,⟨powerIntervalFromScaled (1158369607529765417/500000000000000000:ℚ) (33941450643286,34000689228175), powerIntervalFromScaled (297246831740353221/125000000000000000:ℚ) (35254170755543,35317612775366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (654943001473/328927641600:ℚ) (45189326091467,45501623867771), powerIntervalFromScaled (1640599795769/822319104000:ℚ) (45385526567985,45700084309636)⟩,⟨powerIntervalFromScaled (1160314420388415417/500000000000000000:ℚ) (34024369631373,34083871608017), powerIntervalFromScaled (297669388989503221/125000000000000000:ℚ) (35327090708243,35390768299523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (48043517669164,48389071171368), powerIntervalFromScaled (131307/64000:ℚ) (48252110314277,48600125538878)⟩,⟨powerIntervalFromScaled (1303023999273265417/500000000000000000:ℚ) (40277761331717,40357914547643), powerIntervalFromScaled (333919904355028221/125000000000000000:ℚ) (41754329973554,41839571035218)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (45352107211330,45666279729704), powerIntervalFromScaled (102711394583/51394944000:ℚ) (45554273095496,45870777704255)⟩,⟨powerIntervalFromScaled (1163753024744893509/500000000000000000:ℚ) (34171132488260,34231101365051), powerIntervalFromScaled (2389027884348126619/1000000000000000000:ℚ) (35492774889930,35556988532321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1640599795769/822319104000:ℚ) (45385526567985,45700084309636), powerIntervalFromScaled (1095894725237/548212736000:ℚ) (45582189007723,45899015967330)⟩,⟨powerIntervalFromScaled (1165423992577643509/500000000000000000:ℚ) (34242522195169,34302718512169), powerIntervalFromScaled (2391851710655626619/1000000000000000000:ℚ) (35553812938378,35618224341344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (48252110314277,48600125538878), powerIntervalFromScaled (263133/128000:ℚ) (48461194100552,48811681024686)⟩,⟨powerIntervalFromScaled (1308753179892243509/500000000000000000:ℚ) (40535610740747,40616646927248), powerIntervalFromScaled (2683118216391226619/1000000000000000000:ℚ) (42021938623119,42108109871819)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (102711394583/51394944000:ℚ) (45554273095496,45870777704255), powerIntervalFromScaled (5145989251/2569747200:ℚ) (45756927675334,46075774170958)⟩,⟨powerIntervalFromScaled (1169138529372175261/500000000000000000:ℚ) (34401387131463,34462090339631), powerIntervalFromScaled (480017150399334527/200000000000000000:ℚ) (35731981764100,35796971283261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1095894725237/548212736000:ℚ) (45582189007723,45899015967330), powerIntervalFromScaled (823542189971/411159552000:ℚ) (45779313584006,46098419026959)⟩,⟨powerIntervalFromScaled (1170534324983525261/500000000000000000:ℚ) (34461142496594,34522036638577), powerIntervalFromScaled (480470047519354527/200000000000000000:ℚ) (35781029651549,35846178543157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (48461194100552,48811681024686), powerIntervalFromScaled (65913/32000:ℚ) (48670769212261,49023737826708)⟩,⟨powerIntervalFromScaled (1314484579624975261/500000000000000000:ℚ) (40794073906182,40875997521866), powerIntervalFromScaled (538976423514334527/200000000000000000:ℚ) (42290193198468,42377299328515)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (45756927675334,46075774170958), powerIntervalFromScaled (103128175457/51394944000:ℚ) (45960071139078,46281269331926)⟩,⟨powerIntervalFromScaled (1174526113956740297/500000000000000000:ℚ) (34632213598105,34693655175682), powerIntervalFromScaled (482229648193571943/200000000000000000:ℚ) (35971790399946,36037560048850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (823542189971/411159552000:ℚ) (45779313584006,46098419026959), powerIntervalFromScaled (3300653344057/1644638208000:ℚ) (45976900469883,46298293674334)⟩,⟨powerIntervalFromScaled (1175645409390340297/500000000000000000:ℚ) (34680229339506,34741824787391), powerIntervalFromScaled (482570135041731943/200000000000000000:ℚ) (36008739635845,36074629689451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (48670769212261,49023737826708), powerIntervalFromScaled (264171/128000:ℚ) (48880835833384,49236296142544)⟩,⟨powerIntervalFromScaled (1320218190803090297/500000000000000000:ℚ) (41053149853874,41135965355820), powerIntervalFromScaled (541330184405931943/200000000000000000:ℚ) (42559092721928,42647138426337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (45960071139078,46281269331926), powerIntervalFromScaled (51668282947/25697472000:ℚ) (46163703674651,46487263388946)⟩,⟨powerIntervalFromScaled (9218091961580739/3906250000000000:ℚ) (34863610918432,34925794901996), powerIntervalFromScaled (2422215335443395369/1000000000000000000:ℚ) (36212199824347,36278753854738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3300653344057/1644638208000:ℚ) (45976900469883,46298293674334), powerIntervalFromScaled (6484584173/3224780800:ℚ) (46174949838129,46498640094972)⟩,⟨powerIntervalFromScaled (73797327351411537/31250000000000000:ℚ) (34899781532793,34962081763789), powerIntervalFromScaled (2423353006045995369/1000000000000000000:ℚ) (36236941684343,36303576569696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (48880835833384,49236296142544), powerIntervalFromScaled (26469/12800:ℚ) (49091394147606,49449356169487)⟩,⟨powerIntervalFromScaled (41436062681176081/15625000000000000:ℚ) (41312837614347,41396549458100), powerIntervalFromScaled (2718424613497495369/1000000000000000000:ℚ) (42828636220458,42917626190945)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (46163703674651,46487263388946), powerIntervalFromScaled (103544956331/51394944000:ℚ) (46367825469670,46693756543479)⟩,⟨powerIntervalFromScaled (148163436671396309/62500000000000000:ℚ) (35095578127671,35158508552350), powerIntervalFromScaled (2433287019686283797/1000000000000000000:ℚ) (36453209069110,36520551731497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3224780800:ℚ) (46174949838129,46498640094972), powerIntervalFromScaled (3313622512403/1644638208000:ℚ) (46373461861241,46699458474102)⟩,⟨powerIntervalFromScaled (148233725193133809/62500000000000000:ℚ) (35119797890342,35182806377948), powerIntervalFromScaled (2433857212748583797/1000000000000000000:ℚ) (36465634595066,36533017978304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (49091394147606,49449356169487), powerIntervalFromScaled (265209/128000:ℚ) (49302444338322,49662918104517)⟩,⟨powerIntervalFromScaled (166461502127365059/62500000000000000:ℚ) (41573136222756,41657748862327), powerIntervalFromScaled (2730203175790083797/1000000000000000000:ℚ) (43098822725591,43188761652569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (46367825469670,46693756543479), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1190701273483387231/500000000000000000:ℚ) (35328114265975,35391795165444), powerIntervalFromScaled (2444363278040600351/1000000000000000000:ℚ) (36694817170930,36762952714585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3313622512403/1644638208000:ℚ) (46373461861241,46699458474102), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1190983093061937231/500000000000000000:ℚ) (35340277230967,35403997444970), powerIntervalFromScaled (2444363278040600351/1000000000000000000:ℚ) (36694817170930,36762952714585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (49302444338322,49662918104517), powerIntervalFromScaled (519/250:ℚ) (49513986588635,49876982144308)⟩,⟨powerIntervalFromScaled (1337432216915987231/500000000000000000:ℚ) (41834044718836,41919562606697), powerIntervalFromScaled (2741986592805400351/1000000000000000000:ℚ) (43369651273411,43460543845987)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T0Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T0Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6484584173/25697472000:ℚ) (483483666579,490187113237)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (514164628943,521147697319)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1522408734047,1535490146334)⟩,⟨powerIntervalFromScaled (93389198631940771/250000000000000000:ℚ) (2382789619706,2387664457831), powerIntervalFromScaled (327347374543397427/500000000000000000:ℚ) (5395582484101,5400328227489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/25697472000:ℚ) (483483666579,490187113237), powerIntervalFromScaled (6484584173/17131648000:ℚ) (1179729873542,1191246800007)⟩,⟨powerIntervalFromScaled (101995282290115771/250000000000000000:ℚ) (2709256698422,2714302781875), powerIntervalFromScaled (339179405918147427/500000000000000000:ℚ) (5681988168836,5686566724415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (514164628943,521147697319), powerIntervalFromScaled (1557/4000:ℚ) (1254593308135,1266486837370)⟩,⟨powerIntervalFromScaled (100114281356040771/250000000000000000:ℚ) (2636785238427,2641798404499), powerIntervalFromScaled (337645357799947427/500000000000000000:ℚ) (5644593702092,5649195276121)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1522408734047,1535490146334), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2047617691157,2062431627950)⟩,⟨powerIntervalFromScaled (259287473007329513/500000000000000000:ℚ) (3842275358088,3847515768923), powerIntervalFromScaled (164356392863835317/250000000000000000:ℚ) (5428395985502,5433123651227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/17131648000:ℚ) (1179729873542,1191246800007), powerIntervalFromScaled (45392089211/102789888000:ℚ) (1656019758187,1669610688438)⟩,⟨powerIntervalFromScaled (278928519982929513/500000000000000000:ℚ) (4273463100086,4278643110455), powerIntervalFromScaled (172923364376460317/250000000000000000:ℚ) (5845408759727,5849882638148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1254593308135,1266486837370), powerIntervalFromScaled (3633/8000:ℚ) (1761107651300,1775064546177)⟩,⟨powerIntervalFromScaled (273655827095979513/500000000000000000:ℚ) (4156302608553,4161505440724), powerIntervalFromScaled (171051778511635317/250000000000000000:ℚ) (5753482217674,5758015790953)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2047617691157,2062431627950), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2342284434973,2357788835011)⟩,⟨powerIntervalFromScaled (572052493751894803/1000000000000000000:ℚ) (4432778313577,4437919971885), powerIntervalFromScaled (642483422974942527/1000000000000000000:ℚ) (5249617329142,5254440019544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/102789888000:ℚ) (1656019758187,1669610688438), powerIntervalFromScaled (6484584173/13705318400:ℚ) (1927456589296,1941934938736)⟩,⟨powerIntervalFromScaled (613637883379394803/1000000000000000000:ℚ) (4909852011371,4914831138053), powerIntervalFromScaled (681643216271942527/1000000000000000000:ℚ) (5722104706252,5726658178199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1761107651300,1775064546177), powerIntervalFromScaled (1557/3200:ℚ) (2049769352193,2064588999462)⟩,⟨powerIntervalFromScaled (601372477306794803/1000000000000000000:ℚ) (4767556550694,4772591371947), powerIntervalFromScaled (671134426960642527/1000000000000000000:ℚ) (5594059805189,5598691924811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2342284434973,2357788835011), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401)⟩,⟨powerIntervalFromScaled (288995816121597831/500000000000000000:ℚ) (4499973233470,4505096252907), powerIntervalFromScaled (648033765321996209/1000000000000000000:ℚ) (5315806427171,5320594932060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/13705318400:ℚ) (1927456589296,1941934938736), powerIntervalFromScaled (6484584173/12848736000:ℚ) (2221507569873,2236750691062)⟩,⟨powerIntervalFromScaled (310895312188547831/500000000000000000:ℚ) (5005157665365,5010096193917), powerIntervalFromScaled (689516549889696209/1000000000000000000:ℚ) (5818630926284,5823122407519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2049769352193,2064588999462), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (303831569999847831/500000000000000000:ℚ) (4840372964165,4845380029580), powerIntervalFromScaled (677285273599996209/1000000000000000000:ℚ) (5668894904070,5673481559298)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401), powerIntervalFromScaled (19813615343/34263296000:ℚ) (2997064548058,3013524666224)⟩,⟨powerIntervalFromScaled (144800664227416113/250000000000000000:ℚ) (4513713512703,4518832544070), powerIntervalFromScaled (12977602143187247/20000000000000000:ℚ) (5325922066767,5330705243343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/12848736000:ℚ) (2221507569873,2236750691062), powerIntervalFromScaled (6484584173/12092928000:ℚ) (2538466653288,2554335598674)⟩,⟨powerIntervalFromScaled (156280390916166113/250000000000000000:ℚ) (5044261307456,5049182428057), powerIntervalFromScaled (13851952527447247/20000000000000000:ℚ) (5856542136265,5861008644537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (8823/16000:ℚ) (2699552963408,2715669342345)⟩,⟨powerIntervalFromScaled (152247047324391113/250000000000000000:ℚ) (4855754886361,4860755888157), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (2997064548058,3013524666224), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3357670622468,3374368150085)⟩,⟨powerIntervalFromScaled (575692012344518721/1000000000000000000:ℚ) (4473917935541,4479048353173), powerIntervalFromScaled (161257434074112687/250000000000000000:ℚ) (5279950418318,5284757588842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/12092928000:ℚ) (2538466653288,2554335598674), powerIntervalFromScaled (19453752519/34263296000:ℚ) (2878613427365,2894953580396)⟩,⟨powerIntervalFromScaled (623633469313418721/1000000000000000000:ℚ) (5026779999185,5031708955586), powerIntervalFromScaled (172722381443362687/250000000000000000:ℚ) (5835515220619,5839995623098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2699552963408,2715669342345), powerIntervalFromScaled (4671/8000:ℚ) (3061284810766,3077801010124)⟩,⟨powerIntervalFromScaled (605348726340618721/1000000000000000000:ℚ) (4813542671459,4818560146718), powerIntervalFromScaled (168695223690362687/250000000000000000:ℚ) (5638387424670,5642992784950)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3357670622468,3374368150085), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3740731802220,3757488658212)⟩,⟨powerIntervalFromScaled (113493723314598619/200000000000000000:ℚ) (4381133910857,4386288909516), powerIntervalFromScaled (636492828586496449/1000000000000000000:ℚ) (5178470569724,5183328680325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19453752519/34263296000:ℚ) (2878613427365,2894953580396), powerIntervalFromScaled (123207099287/205579776000:ℚ) (3242214604367,3258856252647)⟩,⟨powerIntervalFromScaled (123466371425898619/200000000000000000:ℚ) (4952963442556,4957924528051), powerIntervalFromScaled (684398548096796449/1000000000000000000:ℚ) (5755827184406,5760359260776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3061284810766,3077801010124), powerIntervalFromScaled (9861/16000:ℚ) (3447959433260,3464688046872)⟩,⟨powerIntervalFromScaled (119349735541398619/200000000000000000:ℚ) (4714255745483,4719309880870), powerIntervalFromScaled (666131409756696449/1000000000000000000:ℚ) (5533420338961,5538088253954)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3740731802220,3757488658212), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4146469782852,4163095080561)⟩,⟨powerIntervalFromScaled (554543964362140109/1000000000000000000:ℚ) (4236544514791,4241732216374), powerIntervalFromScaled (77910322681590071/125000000000000000:ℚ) (5022660735654,5027591525874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123207099287/205579776000:ℚ) (3242214604367,3258856252647), powerIntervalFromScaled (6484584173/10278988800:ℚ) (3629525283501,3646284142119)⟩,⟨powerIntervalFromScaled (606225058206340109/1000000000000000000:ℚ) (4823696219878,4828709780666), powerIntervalFromScaled (84141787654752571/125000000000000000:ℚ) (5618357331106,5622974844686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3447959433260,3464688046872), powerIntervalFromScaled (519/800:ℚ) (3859848118212,3876586171126)⟩,⟨powerIntervalFromScaled (583194855305640109/1000000000000000000:ℚ) (4559101839074,4564207274135), powerIntervalFromScaled (81569977293590071/125000000000000000:ℚ) (5369972684024,5374732339030)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4146469782852,4163095080561), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5026821864120,5042562063836)⟩,⟨powerIntervalFromScaled (491814909160978621/1000000000000000000:ℚ) (3556901742202,3562144633990), powerIntervalFromScaled (62577406643143903/100000000000000000:ℚ) (5051932545986,5056850200783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/10278988800:ℚ) (3629525283501,3646284142119), powerIntervalFromScaled (71330425903/102789888000:ℚ) (4476243809659,4492628307080)⟩,⟨powerIntervalFromScaled (546808284836578621/1000000000000000000:ℚ) (4150735693597,4155939494095), powerIntervalFromScaled (67746851636653903/100000000000000000:ℚ) (5671129129576,5675714405731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3859848118212,3876586171126), powerIntervalFromScaled (5709/8000:ℚ) (4760297806413,4776386065491)⟩,⟨powerIntervalFromScaled (518432508995478621/1000000000000000000:ℚ) (3840738197777,3845978704967), powerIntervalFromScaled (65443623289543903/100000000000000000:ℚ) (5392479392195,5397226830461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5026821864120,5042562063836), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489)⟩,⟨powerIntervalFromScaled (109492709689319511/250000000000000000:ℚ) (3004149489199,3009301753487), powerIntervalFromScaled (571593488122915623/1000000000000000000:ℚ) (4427598368790,4432741403978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/102789888000:ℚ) (4476243809659,4492628307080), powerIntervalFromScaled (6484584173/8565824000:ℚ) (5420615060318,5435724504365)⟩,⟨powerIntervalFromScaled (123956899592419511/250000000000000000:ℚ) (3599252318047,3604496842355), powerIntervalFromScaled (626651293569015623/1000000000000000000:ℚ) (5062251544456,5067164511048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4760297806413,4776386065491), powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782)⟩,⟨powerIntervalFromScaled (115373789131994511/250000000000000000:ℚ) (3242043314734,3247250936699), powerIntervalFromScaled (598245893893615623/1000000000000000000:ℚ) (4731494319760,4736542302011)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263827746203062769/500000000000000000:ℚ) (3940668049093,3945900484418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/8565824000:ℚ) (5420615060318,5435724504365), powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514)⟩,⟨powerIntervalFromScaled (26396600943173787/500000000000000000:ℚ) (137809858522,138653756455), powerIntervalFromScaled (292814246984212769/500000000000000000:ℚ) (4586840246877,4591937055456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (275615146150762769/500000000000000000:ℚ) (4199719888887,4204914805526)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17264525844400,17307628045111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6030728045111/10000000000000:ℚ) (4787204240454,4792231727537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514), powerIntervalFromScaled (6484584173/5139494400:ℚ) (16638194588296,16676918890319)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5400018890319/10000000000000:ℚ) (4075691865147,4080907674992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (519/400:ℚ) (17689075381824,17735204735723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6458304735723/10000000000000:ℚ) (5289500558944,5294302791717)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17264525844400,17307628045111), powerIntervalFromScaled (12041662493/8565824000:ℚ) (21083314885994,21155245432846)⟩,⟨powerIntervalFromScaled (467143699984578621/1000000000000000000:ℚ) (3300005393956,3305222661807), powerIntervalFromScaled (934420217819515623/1000000000000000000:ℚ) (9059227969020,9060503439967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/5139494400:ℚ) (16638194588296,16676918890319), powerIntervalFromScaled (71330425903/51394944000:ℚ) (20500109446395,20567415602892)⟩,⟨powerIntervalFromScaled (404510574374178621/1000000000000000000:ℚ) (2675751672551,2680782885662), powerIntervalFromScaled (875637234824115623/1000000000000000000:ℚ) (8241158153411,8243430059985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17689075381824,17735204735723), powerIntervalFromScaled (5709/4000:ℚ) (21794911665957,21872585038099)⟩,⟨powerIntervalFromScaled (509598653726978621/1000000000000000000:ℚ) (3745782457882,3751027203725), powerIntervalFromScaled (1006154178344815623/1000000000000000000:ℚ) (10089640384627,10089768868552)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (21083314885994,21155245432846), powerIntervalFromScaled (75400312139/51394944000:ℚ) (23148961624186,23237855266009)⟩,⟨powerIntervalFromScaled (159233794198718619/200000000000000000:ℚ) (7174673870265,7178069075009), powerIntervalFromScaled (133220161034452571/125000000000000000:ℚ) (10970657123938,10972107436119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/51394944000:ℚ) (20500109446395,20567415602892), powerIntervalFromScaled (149145435979/102789888000:ℚ) (22596151067097,22680418572969)⟩,⟨powerIntervalFromScaled (147569685406738619/200000000000000000:ℚ) (6422116591904,6426170240387), powerIntervalFromScaled (126252202371452571/125000000000000000:ℚ) (10146041963926,10146251873667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21794911665957,21872585038099), powerIntervalFromScaled (11937/8000:ℚ) (24023340840486,24119675194738)⟩,⟨powerIntervalFromScaled (173465729797978619/200000000000000000:ℚ) (8127501667115,8129903115062), powerIntervalFromScaled (144242910143565071/125000000000000000:ℚ) (12315445530198,12319106072611)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (23148961624186,23237855266009), powerIntervalFromScaled (1963766233/1284873600:ℚ) (25319921040053,25427557251698)⟩,⟨powerIntervalFromScaled (235017821487666113/250000000000000000:ℚ) (9139142297857,9140314633461), powerIntervalFromScaled (308027979068012687/250000000000000000:ℚ) (13547363224811,13553233606108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149145435979/102789888000:ℚ) (22596151067097,22680418572969), powerIntervalFromScaled (6484584173/4282912000:ℚ) (24803509136136,24906606411445)⟩,⟨powerIntervalFromScaled (221197557560441113/250000000000000000:ℚ) (8366936855353,8369062804754), powerIntervalFromScaled (295004208061687687/250000000000000000:ℚ) (12722271455654,12726643109641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (24023340840486,24119675194738), powerIntervalFromScaled (1557/1000:ℚ) (26370117293345,26487132718231)⟩,⟨powerIntervalFromScaled (256877301895166113/250000000000000000:ℚ) (10402623221428,10403209170943), powerIntervalFromScaled (334517365731337687/250000000000000000:ℚ) (15274568807933,15283804434604)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (25319921040053,25427557251698), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27597015543045,27725231889757)⟩,⟨powerIntervalFromScaled (1084443481258294803/1000000000000000000:ℚ) (11251490791522,11253384109525), powerIntervalFromScaled (1399405397794996209/1000000000000000000:ℚ) (16303525220115,16314900622514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4282912000:ℚ) (24803509136136,24906606411445), powerIntervalFromScaled (6484584173/4111595520:ℚ) (27123087666071,27246946886053)⟩,⟨powerIntervalFromScaled (1032802290866594803/1000000000000000000:ℚ) (10480660273829,10481362396708), powerIntervalFromScaled (1351576897424596209/1000000000000000000:ℚ) (15499362381126,15509057241821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (26370117293345,26487132718231), powerIntervalFromScaled (519/320:ℚ) (28836202135203,28975986789024)⟩,⟨powerIntervalFromScaled (1189463106587494803/1000000000000000000:ℚ) (12870677840186,12875313562311), powerIntervalFromScaled (1524480887721696209/1000000000000000000:ℚ) (18465422520015,18481589864083)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27597015543045,27725231889757), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28775613210305,28914826447580)⟩,⟨powerIntervalFromScaled (1271945928464813803/1000000000000000000:ℚ) (14189085289420,14196171233035), powerIntervalFromScaled (361442272404510317/250000000000000000:ℚ) (17095081620607,17108166649108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4111595520:ℚ) (27123087666071,27246946886053), powerIntervalFromScaled (6484584173/4030976000:ℚ) (28325233836583,28460218042666)⟩,⟨powerIntervalFromScaled (1224553140767413803/1000000000000000000:ℚ) (13426643917434,13432290425587), powerIntervalFromScaled (350077062281660317/250000000000000000:ℚ) (16318827113911,16330235053241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28836202135203,28975986789024), powerIntervalFromScaled (26469/16000:ℚ) (30114276755458,30266249846846)⟩,⟨powerIntervalFromScaled (1395864587680613803/1000000000000000000:ℚ) (16243557438801,16254805527819), powerIntervalFromScaled (395227857386160317/250000000000000000:ℚ) (19467942603261,19486457727588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28775613210305,28914826447580), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29981041233019,30131731854379)⟩,⟨powerIntervalFromScaled (673499714920079513/500000000000000000:ℚ) (15423068268136,15432606740486), powerIntervalFromScaled (61091587468755339/40000000000000000:ℚ) (18514929562489,18531211052592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4030976000:ℚ) (28325233836583,28460218042666), powerIntervalFromScaled (84299594249/51394944000:ℚ) (29555760640657,29702376008370)⟩,⟨powerIntervalFromScaled (650980746233979513/500000000000000000:ℚ) (14678720561142,14686761996876), powerIntervalFromScaled (59374164084719339/40000000000000000:ℚ) (17762705510692,17777273350517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (30114276755458,30266249846846), powerIntervalFromScaled (6747/4000:ℚ) (31422524551281,31587232816229)⟩,⟨powerIntervalFromScaled (740432892177729513/500000000000000000:ℚ) (17702020306736,17716451859643), powerIntervalFromScaled (66913591316155339/40000000000000000:ℚ) (21136083034910,21158666684440)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29981041233019,30131731854379), powerIntervalFromScaled (11523532303/6852659200:ℚ) (31213395309667,31376050658973)⟩,⟨powerIntervalFromScaled (711055619932761281/500000000000000000:ℚ) (16689711425903,16701914219475), powerIntervalFromScaled (804466122195747427/500000000000000000:ℚ) (19971861851863,19991585227984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84299594249/51394944000:ℚ) (29555760640657,29702376008370), powerIntervalFromScaled (343682961169/205579776000:ℚ) (30814772985579,30973533192263)⟩,⟨powerIntervalFromScaled (689791590314661281/500000000000000000:ℚ) (15968703588860,15979372223687), powerIntervalFromScaled (784340248860247427/500000000000000000:ℚ) (19249250058505,19267246599217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (31422524551281,31587232816229), powerIntervalFromScaled (27507/16000:ℚ) (32761057055982,32939055239537)⟩,⟨powerIntervalFromScaled (783129785845861281/500000000000000000:ℚ) (19206054833844,19223949365129), powerIntervalFromScaled (882616351223947427/500000000000000000:ℚ) (22855181561623,22882155125491)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (31213395309667,31376050658973), powerIntervalFromScaled (348856306271/205579776000:ℚ) (31839699132092,32008521717151)⟩,⟨powerIntervalFromScaled (1521639200275408739/1000000000000000000:ℚ) (18415377970554,18431430122223), powerIntervalFromScaled (162674362905388327/100000000000000000:ℚ) (20294261751558,20314767718507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343682961169/205579776000:ℚ) (30814772985579,30973533192263), powerIntervalFromScaled (693850506511/411159552000:ℚ) (31454993574404,31620021147921)⟩,⟨powerIntervalFromScaled (1481776967866608739/1000000000000000000:ℚ) (17717865626469,17732332736159), powerIntervalFromScaled (158789357213088327/100000000000000000:ℚ) (19593130945129,19611944511435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (32761057055982,32939055239537), powerIntervalFromScaled (55533/32000:ℚ) (33441714455234,33626568102565)⟩,⟨powerIntervalFromScaled (1676405374906908739/1000000000000000000:ℚ) (21201643096456,21224390591693), powerIntervalFromScaled (178854826759528327/100000000000000000:ℚ) (23295588944564,23323717483793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (348856306271/205579776000:ℚ) (31839699132092,32008521717151), powerIntervalFromScaled (88001660863/51394944000:ℚ) (32472769710238,32647883898196)⟩,⟨powerIntervalFromScaled (1559896858037582697/1000000000000000000:ℚ) (19092673215372,19110300647572), powerIntervalFromScaled (1666961436299432937/1000000000000000000:ℚ) (21028137311231,21050451820326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (693850506511/411159552000:ℚ) (31454993574404,31620021147921), powerIntervalFromScaled (58361257557/34263296000:ℚ) (32102374156846,32273800286967)⟩,⟨powerIntervalFromScaled (1521426302268782697/1000000000000000000:ℚ) (18411630363642,18427673896903), powerIntervalFromScaled (1629553075176532937/1000000000000000000:ℚ) (20345262027480,20365892466217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55533/32000:ℚ) (33441714455234,33626568102565), powerIntervalFromScaled (14013/8000:ℚ) (34129984078647,34321834833739)⟩,⟨powerIntervalFromScaled (1720098390351782697/1000000000000000000:ℚ) (22010148184078,22034939838370), powerIntervalFromScaled (1834356529853732937/1000000000000000000:ℚ) (24168466269539,24198918933173)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (32472769710238,32647883898196), powerIntervalFromScaled (118385660211/68526592000:ℚ) (33112618612327,33294149603543)⟩,⟨powerIntervalFromScaled (319632600329161309/200000000000000000:ℚ) (19777714581084,19796970269437), powerIntervalFromScaled (1707198339833469573/1000000000000000000:ℚ) (21770460066435,21794641210199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58361257557/34263296000:ℚ) (32102374156846,32273800286967), powerIntervalFromScaled (706819674857/411159552000:ℚ) (32756927399208,32934884187275)⟩,⟨powerIntervalFromScaled (312224689261321309/200000000000000000:ℚ) (19114514317789,19132193127519), powerIntervalFromScaled (1671271798206669573/1000000000000000000:ℚ) (21107272804372,21129784544204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (34129984078647,34321834833739), powerIntervalFromScaled (56571/32000:ℚ) (34825879392535,35024869872559)⟩,⟨powerIntervalFromScaled (352776887697341309/200000000000000000:ℚ) (22829794669983,22856702024215), powerIntervalFromScaled (1880270366735069573/1000000000000000000:ℚ) (25053355051862,25086209864921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (33112618612327,33294149603543), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33759257323022,33947331146154)⟩,⟨powerIntervalFromScaled (8182179642810019/5000000000000000:ℚ) (20470376334231,20491312901866), powerIntervalFromScaled (1747452477255904853/1000000000000000000:ℚ) (22521101844140,22547207364679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706819674857/411159552000:ℚ) (32756927399208,32934884187275), powerIntervalFromScaled (71330425903/41115955200:ℚ) (33418665873144,33603286326509)⟩,⟨powerIntervalFromScaled (8004334036250519/5000000000000000:ℚ) (19826402890966,19845775611138), powerIntervalFromScaled (1713047995291404853/1000000000000000000:ℚ) (21879047376093,21903504637758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (34825879392535,35024869872559), powerIntervalFromScaled (5709/3200:ℚ) (35529413762589,35735687551956)⟩,⟨powerIntervalFromScaled (9038810032914019/5000000000000000:ℚ) (23660485024936,23689579543617), powerIntervalFromScaled (1926288117836104853/1000000000000000000:ℚ) (25950157244459,25985492177455)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33759257323022,33947331146154), powerIntervalFromScaled (72291530999/41115955200:ℚ) (34412697244761,34607440751917)⟩,⟨powerIntervalFromScaled (209339247364246023/125000000000000000:ℚ) (21170535715051,21193205431458), powerIntervalFromScaled (1787722033215965429/1000000000000000000:ℚ) (23279937371754,23308024658994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/41115955200:ℚ) (33418665873144,33603286326509), powerIntervalFromScaled (239929614401/137053184000:ℚ) (34087602057231,34279020083772)⟩,⟨powerIntervalFromScaled (205081854240771023/125000000000000000:ℚ) (20547184638310,20568309682332), powerIntervalFromScaled (1754879966401465429/1000000000000000000:ℚ) (22660472900986,22686939695073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (35529413762589,35735687551956), powerIntervalFromScaled (57609/32000:ℚ) (36240600455541,36454302100046)⟩,⟨powerIntervalFromScaled (231466202858833523/125000000000000000:ℚ) (24502124614977,24533477684431), powerIntervalFromScaled (1972408168028865429/1000000000000000000:ℚ) (26858777617582,26896670584127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (34412697244761,34607440751917), powerIntervalFromScaled (7595999837/4282912000:ℚ) (35072949699062,35274490561026)⟩,⟨powerIntervalFromScaled (428248883409315771/250000000000000000:ℚ) (21878072778953,21902527558959), powerIntervalFromScaled (1828005237337326843/1000000000000000000:ℚ) (24046844126314,24076970216380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239929614401/137053184000:ℚ) (34087602057231,34279020083772), powerIntervalFromScaled (45392089211/25697472000:ℚ) (34763748338490,34962098741212)⟩,⟨powerIntervalFromScaled (420121503721065771/250000000000000000:ℚ) (21276751086380,21299686645593), powerIntervalFromScaled (1796766055355926843/1000000000000000000:ℚ) (23451439423855,23479979548742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (36240600455541,36454302100046), powerIntervalFromScaled (3633/2000:ℚ) (36959452640786,37180727641837)⟩,⟨powerIntervalFromScaled (473946463678815771/250000000000000000:ℚ) (25354621538596,25388304465268), powerIntervalFromScaled (2018628945418426843/1000000000000000000:ℚ) (27779123604107,27819652458666)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (35072949699062,35274490561026), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35740025927795,35948492629318)⟩,⟨powerIntervalFromScaled (1751279012733643383/1000000000000000000:ℚ) (22592870250265,22619161653130), powerIntervalFromScaled (233537545284396549/125000000000000000:ℚ) (24821702195086,24853923768819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/25697472000:ℚ) (34763748338490,34962098741212), powerIntervalFromScaled (732758011549/411159552000:ℚ) (35447117013874,35652535485591)⟩,⟨powerIntervalFromScaled (1720358876676443383/1000000000000000000:ℚ) (22014996566291,22039800608583), powerIntervalFromScaled (229838080987809049/125000000000000000:ℚ) (24251839718046,24282516757975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (36959452640786,37180727641837), powerIntervalFromScaled (58647/32000:ℚ) (37685983391962,37914978200898)⟩,⟨powerIntervalFromScaled (1939929306906043383/1000000000000000000:ℚ) (26217886476678,26253970485562), powerIntervalFromScaled (258118614929146549/125000000000000000:ℚ) (28711105156742,28754347692514)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35740025927795,35948492629318), powerIntervalFromScaled (49244466393/27410636800:ℚ) (36076126449185,36288104505362)⟩,⟨powerIntervalFromScaled (1803860169020625761/1000000000000000000:ℚ) (23586240284024,23615137600119), powerIntervalFromScaled (1874470279469114823/1000000000000000000:ℚ) (24941023264770,24973570626502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (732758011549/411159552000:ℚ) (35447117013874,35652535485591), powerIntervalFromScaled (1472000607271/822319104000:ℚ) (35791513567892,36000517235541)⟩,⟨powerIntervalFromScaled (1774569277628525761/1000000000000000000:ℚ) (23031224597553,23058658393405), powerIntervalFromScaled (1845711552487014823/1000000000000000000:ℚ) (24386382973105,24417422962805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (37685983391962,37914978200898), powerIntervalFromScaled (117813/64000:ℚ) (38052132289484,38285042216933)⟩,⟨powerIntervalFromScaled (1998455915437325761/1000000000000000000:ℚ) (27376247818363,27415617372509), powerIntervalFromScaled (2074164050626214823/1000000000000000000:ℚ) (28897661196887,28941452180381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (49244466393/27410636800:ℚ) (36076126449185,36288104505362), powerIntervalFromScaled (185454333269/102789888000:ℚ) (36413937094424,36629458929580)⟩,⟨powerIntervalFromScaled (227896615721637153/125000000000000000:ℚ) (23954437789815,23984316343245), powerIntervalFromScaled (947225939003025439/500000000000000000:ℚ) (25328675328465,25362286732417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1472000607271/822319104000:ℚ) (35791513567892,36000517235541), powerIntervalFromScaled (123207099287/68526592000:ℚ) (36137720291723,36350343409812)⟩,⟨powerIntervalFromScaled (224338954705474653/125000000000000000:ℚ) (23412446920064,23440883930237), powerIntervalFromScaled (933270163014625439/500000000000000000:ℚ) (24787697352998,24819826231794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117813/64000:ℚ) (38052132289484,38285042216933), powerIntervalFromScaled (29583/16000:ℚ) (38420205688497,38657067700983)⟩,⟨powerIntervalFromScaled (252596688725374653/125000000000000000:ℚ) (27822060758499,27862713662618), powerIntervalFromScaled (1048606377573175439/500000000000000000:ℚ) (29365920749192,29411095916210)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (36413937094424,36629458929580), powerIntervalFromScaled (744967670257/411159552000:ℚ) (36753459246891,36972557385802)⟩,⟨powerIntervalFromScaled (184248553958558843/100000000000000000:ℚ) (24324409712012,24355282387640), powerIntervalFromScaled (1914435272836204101/1000000000000000000:ℚ) (25718225495980,25752914704033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123207099287/68526592000:ℚ) (36137720291723,36350343409812), powerIntervalFromScaled (1484969775617/822319104000:ℚ) (36485738697795,36702015630598)⟩,⟨powerIntervalFromScaled (181486385931548843/100000000000000000:ℚ) (23795807102926,23825261909332), powerIntervalFromScaled (1887381097315804101/1000000000000000000:ℚ) (25191285443321,25224518756301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (38420205688497,38657067700983), powerIntervalFromScaled (118851/64000:ℚ) (38790205196953,39031056378179)⟩,⟨powerIntervalFromScaled (204311239899288843/100000000000000000:ℚ) (28270545949207,28312500210979), powerIntervalFromScaled (2120285172073904101/1000000000000000000:ℚ) (29837010752795,29883589253580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (36753459246891,36972557385802), powerIntervalFromScaled (7334490269/4030976000:ℚ) (37094694285217,37317401352827)⟩,⟨powerIntervalFromScaled (232724728113244023/125000000000000000:ℚ) (24696142246073,24728021883779), powerIntervalFromScaled (77376810581371907/40000000000000000:ℚ) (26109659718427,26145440447828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1484969775617/822319104000:ℚ) (36485738697795,36702015630598), powerIntervalFromScaled (149145435979/82231910400:ℚ) (36835570293172,37055535514408)⟩,⟨powerIntervalFromScaled (229378221249544023/125000000000000000:ℚ) (24181292842273,24211779998287), powerIntervalFromScaled (76329347227695907/40000000000000000:ℚ) (25597134802481,25631488067469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118851/64000:ℚ) (38790205196953,39031056378179), powerIntervalFromScaled (11937/6400:ℚ) (39162132417105,39407009967613)⟩,⟨powerIntervalFromScaled (258184052489019023/125000000000000000:ℚ) (28721693060837,28764966677184), powerIntervalFromScaled (85735245040515907/40000000000000000:ℚ) (30310920840651,30358921817095)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (37094694285217,37317401352827), powerIntervalFromScaled (751268344619/411159552000:ℚ) (37437643583317,37663992304459)⟩,⟨powerIntervalFromScaled (1881109598293936613/1000000000000000000:ℚ) (25069621725185,25102521119830), powerIntervalFromScaled (1954406655943131581/1000000000000000000:ℚ) (26502964082889,26539850006189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149145435979/82231910400:ℚ) (36835570293172,37055535514408), powerIntervalFromScaled (499312981321/274106368000:ℚ) (37187216579598,37410904672114)⟩,⟨powerIntervalFromScaled (1855197199089436613/1000000000000000000:ℚ) (24568891976519,24600426006914), powerIntervalFromScaled (1929097892708631581/1000000000000000000:ℚ) (26005233129045,26040721836512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (39162132417105,39407009967613), powerIntervalFromScaled (119889/64000:ℚ) (39535988945547,39784930182380)⟩,⟨powerIntervalFromScaled (2087853411482736613/1000000000000000000:ℚ) (29175491895369,29220102852377), powerIntervalFromScaled (2166500443735231581/1000000000000000000:ℚ) (30787640775471,30837083361008)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (37437643583317,37663992304459), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37782308510429,38012331709547)⟩,⟨powerIntervalFromScaled (1900420678379841411/1000000000000000000:ℚ) (25444834617061,25478766518452), powerIntervalFromScaled (394878850425660509/200000000000000000:ℚ) (26898124809276,26936129554264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499312981321/274106368000:ℚ) (37187216579598,37410904672114), powerIntervalFromScaled (188052941017/102789888000:ℚ) (37540679053536,37768124708994)⟩,⟨powerIntervalFromScaled (1875377978007941411/1000000000000000000:ℚ) (24958592482782,24991187883669), powerIntervalFromScaled (389994710414600509/200000000000000000:ℚ) (26415568258228,26452207871200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119889/64000:ℚ) (39535988945547,39784930182380), powerIntervalFromScaled (15051/8000:ℚ) (39911776373260,40164818729625)⟩,⟨powerIntervalFromScaled (2110255214602841411/1000000000000000000:ℚ) (29631932383135,29677898655980), powerIntervalFromScaled (437928590827220509/200000000000000000:ℚ) (31267160446504,31318063766010)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37782308510429,38012331709547), powerIntervalFromScaled (252523006327/137053184000:ℚ) (38128690431149,38362421032017)⟩,⟨powerIntervalFromScaled (479932721455742983/250000000000000000:ℚ) (25821767520810,25856744633674), powerIntervalFromScaled (997191430167020529/500000000000000000:ℚ) (27295128247281,27334265396928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188052941017/102789888000:ℚ) (37540679053536,37768124708994), powerIntervalFromScaled (1510908112309/822319104000:ℚ) (37895959206212,38127197224779)⟩,⟨powerIntervalFromScaled (473891985033417983/250000000000000000:ℚ) (25350382473389,25384053712156), powerIntervalFromScaled (985430239805120529/500000000000000000:ℚ) (26828128158524,26865934112497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (39911776373260,40164818729625), powerIntervalFromScaled (120927/64000:ℚ) (40289496285658,40546677310596)⟩,⟨powerIntervalFromScaled (533169418026517983/250000000000000000:ℚ) (30091004579638,30138344132508), powerIntervalFromScaled (1106404244095970529/500000000000000000:ℚ) (31749469866470,31801853036161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (38128690431149,38362421032017), powerIntervalFromScaled (380359678081/205579776000:ℚ) (38476790705461,38714261730916)⟩,⟨powerIntervalFromScaled (1939040043272174201/1000000000000000000:ℚ) (26200407163944,26236442147897), powerIntervalFromScaled (402874457988072233/200000000000000000:ℚ) (27693960873446,27734243965846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1510908112309/822319104000:ℚ) (37895959206212,38127197224779), powerIntervalFromScaled (252898782747/137053184000:ℚ) (38253058523653,38488123813690)⟩,⟨powerIntervalFromScaled (1915766920778474201/1000000000000000000:ℚ) (25744250192541,25779011707796), powerIntervalFromScaled (398351699643552233/200000000000000000:ℚ) (27242900928417,27281888631273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (40289496285658,40546677310596), powerIntervalFromScaled (60723/32000:ℚ) (40669150262626,40930507620679)⟩,⟨powerIntervalFromScaled (2155120628723074201/1000000000000000000:ℚ) (30552698662497,30601429448524), powerIntervalFromScaled (447199375783332233/200000000000000000:ℚ) (32234559168531,32288441295863)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (38476790705461,38714261730916), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38826610688780,39067855260445)⟩,⟨powerIntervalFromScaled (391669595065399523/200000000000000000:ℚ) (26580740399469,26617845868992), powerIntervalFromScaled (508590588105397793/250000000000000000:ℚ) (28094609288325,28136051816642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252898782747/137053184000:ℚ) (38253058523653,38488123813690), powerIntervalFromScaled (304775456131/164463820800:ℚ) (38611978486730,38850906064485)⟩,⟨powerIntervalFromScaled (387194951429239523/200000000000000000:ℚ) (26140184013084,26176050214607), powerIntervalFromScaled (503166858206397793/250000000000000000:ℚ) (27659874793249,27700059625174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (40669150262626,40930507620679), powerIntervalFromScaled (24393/12800:ℚ) (41050739878568,41316311349452)⟩,⟨powerIntervalFromScaled (435516786208699523/200000000000000000:ℚ) (31017004928495,31067144889682), powerIntervalFromScaled (564801990330572793/250000000000000000:ℚ) (32722418603431,32777818787006)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38826610688780,39067855260445), powerIntervalFromScaled (63918335877/34263296000:ℚ) (39178151731980,39423203069992)⟩,⟨powerIntervalFromScaled (1977654508500495951/1000000000000000000:ℚ) (26962754203093,27000942727506), powerIntervalFromScaled (256794107663211717/125000000000000000:ℚ) (28497060213740,28539675626155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304775456131/164463820800:ℚ) (38611978486730,38850906064485), powerIntervalFromScaled (382590466207/205579776000:ℚ) (38972720571198,39215545560500)⟩,⟨powerIntervalFromScaled (1956191288295495951/1000000000000000000:ℚ) (26538172433400,26575157702083), powerIntervalFromScaled (254198388794561717/125000000000000000:ℚ) (28079038102188,28120435415596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (41050739878568,41316311349452), powerIntervalFromScaled (30621/16000:ℚ) (41434266702448,41704090180727)⟩,⟨powerIntervalFromScaled (2200067427479295951/1000000000000000000:ℚ) (31483913790724,31535480857880), powerIntervalFromScaled (285305196547399217/125000000000000000:ℚ) (33213038536708,33269975866181)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (39178151731980,39423203069992), powerIntervalFromScaled (154034073541/82231910400:ℚ) (39531415181430,39780306604174)⟩,⟨powerIntervalFromScaled (1996959471182219909/1000000000000000000:ℚ) (27346435670504,27385719773943), powerIntervalFromScaled (518585908033875219/250000000000000000:ℚ) (28901300490142,28945102189806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (382590466207/205579776000:ℚ) (38972720571198,39215545560500), powerIntervalFromScaled (512282149667/274106368000:ℚ) (39335286247731,39582043879688)⟩,⟨powerIntervalFromScaled (1976416355104019909/1000000000000000000:ℚ) (26938204074402,26976322762203), powerIntervalFromScaled (513629339921725219/250000000000000000:ℚ) (28500379325286,28543004444741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (41434266702448,41704090180727), powerIntervalFromScaled (123003/64000:ℚ) (41819732297830,42093845792591)⟩,⟨powerIntervalFromScaled (2222570968229019909/1000000000000000000:ℚ) (31953415775829,32006427868502), powerIntervalFromScaled (576424387744300219/250000000000000000:ℚ) (33706409445988,33764903001975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (39531415181430,39780306604174), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39886402379027,40139167302869)⟩,⟨powerIntervalFromScaled (31504104587547259/15625000000000000:ℚ) (27731772014754,27772164176156), powerIntervalFromScaled (418866896485992781/200000000000000000:ℚ) (29307317074034,29352318419020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (512282149667/274106368000:ℚ) (39335286247731,39582043879688), powerIntervalFromScaled (45392089211/24185856000:ℚ) (39699676981967,39950402594665)⟩,⟨powerIntervalFromScaled (62395306257285143/31250000000000000:ℚ) (27340267676632,27379534106525), powerIntervalFromScaled (415091602321912781/200000000000000000:ℚ) (28923887050660,28967755272802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (41819732297830,42093845792591), powerIntervalFromScaled (61761/32000:ℚ) (42207138222921,42485579857454)⟩,⟨powerIntervalFromScaled (35079600081922259/15625000000000000:ℚ) (32425501521350,32479976547764), powerIntervalFromScaled (465795147577692781/200000000000000000:ℚ) (34202521918391,34262590772381)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39886402379027,40139167302869), powerIntervalFromScaled (258823680689/137053184000:ℚ) (40243114662230,40499786601247)⟩,⟨powerIntervalFromScaled (2035564007800591811/1000000000000000000:ℚ) (28118750563735,28160263216814), powerIntervalFromScaled (2114325231646543821/1000000000000000000:ℚ) (29715097035487,29761311338743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/24185856000:ℚ) (39699676981967,39950402594665), powerIntervalFromScaled (1549815617347/822319104000:ℚ) (40065894234541,40320623272745)⟩,⟨powerIntervalFromScaled (2016891468094591811/1000000000000000000:ℚ) (27744352097473,27784780563404), powerIntervalFromScaled (2096408898796343821/1000000000000000000:ℚ) (29349549981742,29394676575216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (42207138222921,42485579857454), powerIntervalFromScaled (124041/64000:ℚ) (42596486030613,42879294042091)⟩,⟨powerIntervalFromScaled (2267637592189991811/1000000000000000000:ℚ) (32900161773151,32956117630141), powerIntervalFromScaled (2352275975730943821/1000000000000000000:ℚ) (34701366648007,34763029862273)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122)⟩ ![
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (40243114662230,40499786601247), powerIntervalFromScaled (311218484263/164463820800:ℚ) (40422118127684,40680756172532)⟩,⟨powerIntervalFromScaled (1031535541692596091/500000000000000000:ℚ) (28673135577676,28716266700496), powerIntervalFromScaled (132260920338642529/62500000000000000:ℚ) (29752912709779,29799239904802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1549815617347/822319104000:ℚ) (40065894234541,40320623272745), powerIntervalFromScaled (3106115818867/1644638208000:ℚ) (40249688260295,40506432336296)⟩,⟨powerIntervalFromScaled (1022674520308146091/500000000000000000:ℚ) (28315573015751,28357658496509), powerIntervalFromScaled (131171396362167529/62500000000000000:ℚ) (29397079101711,29442346754456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (42596486030613,42879294042091), powerIntervalFromScaled (248601/128000:ℚ) (42791888624269,43076894198660)⟩,⟨powerIntervalFromScaled (1149204110111746091/500000000000000000:ℚ) (33551523229391,33609527111555), powerIntervalFromScaled (147236783001942529/62500000000000000:ℚ) (34776763936423,34838669025054)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (311218484263/164463820800:ℚ) (40422118127684,40680756172532), powerIntervalFromScaled (48726336203/25697472000:ℚ) (40601553364092,40862165929814)⟩,⟨powerIntervalFromScaled (2072763594130790937/1000000000000000000:ℚ) (28869285283162,28912992734160), powerIntervalFromScaled (212612576355282899/100000000000000000:ℚ) (29956634342908,30003570892834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3106115818867/1644638208000:ℚ) (40249688260295,40506432336296), powerIntervalFromScaled (6484584173/3426329600:ℚ) (40433939461126,40692707475984)⟩,⟨powerIntervalFromScaled (2055520607391890937/1000000000000000000:ℚ) (28520624637967,28563308978631), powerIntervalFromScaled (210917991816982899/100000000000000000:ℚ) (29609972491537,29655873326872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248601/128000:ℚ) (42791888624269,43076894198660), powerIntervalFromScaled (1557/800:ℚ) (42987777268521,43274990007681)⟩,⟨powerIntervalFromScaled (2309740643789290937/1000000000000000000:ℚ) (33792414535284,33851180437172), powerIntervalFromScaled (236740817133952899/100000000000000000:ℚ) (35026544759897,35089252813882)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443)⟩ ![
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (40601553364092,40862165929814), powerIntervalFromScaled (520797698559/274106368000:ℚ) (40781420537402,41044016051181)⟩,⟨powerIntervalFromScaled (2082455561756279333/1000000000000000000:ℚ) (29065841325726,29110128212052), powerIntervalFromScaled (2136076647832561673/1000000000000000000:ℚ) (30160786683769,30208335866026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3426329600:ℚ) (40433939461126,40692707475984), powerIntervalFromScaled (3119084987213/1644638208000:ℚ) (40618648018224,40879448886252)⟩,⟨powerIntervalFromScaled (2065694171459679333/1000000000000000000:ℚ) (28726178398984,28769465183634), powerIntervalFromScaled (2119619931339661673/1000000000000000000:ℚ) (29823395171258,29869932962275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (42987777268521,43274990007681), powerIntervalFromScaled (249639/128000:ℚ) (43184152156002,43473581675933)⟩,⟨powerIntervalFromScaled (2321077952199179333/1000000000000000000:ℚ) (34033947853436,34093480273906), powerIntervalFromScaled (2379033210307761673/1000000000000000000:ℚ) (35276999840693,35340515587791)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (520797698559/274106368000:ℚ) (40781420537402,41044016051181), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40961719813291,41226306714436)⟩,⟨powerIntervalFromScaled (261518370729891371/125000000000000000:ℚ) (29262802159281,29307671582408), powerIntervalFromScaled (536506839119011291/250000000000000000:ℚ) (30365368160377,30413533246756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3119084987213/1644638208000:ℚ) (40618648018224,40879448886252), powerIntervalFromScaled (1562784785693/822319104000:ℚ) (40803814112472,41066656761217)⟩,⟨powerIntervalFromScaled (259483714240166371/125000000000000000:ℚ) (28932232945087,28976125754144), powerIntervalFromScaled (532515590288536291/250000000000000000:ℚ) (30037345772918,30084524289192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (249639/128000:ℚ) (43184152156002,43473581675933), powerIntervalFromScaled (125079/64000:ℚ) (43381013479021,43672669409854)⟩,⟨powerIntervalFromScaled (291552515962391371/125000000000000000:ℚ) (34276122063455,34336425499916), powerIntervalFromScaled (597665906504461291/250000000000000000:ℚ) (35528128056379,35592456223168)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061)⟩ ![
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40961719813291,41226306714436), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (41142451357165,41409038097092)⟩,⟨powerIntervalFromScaled (2101837786062674091/1000000000000000000:ℚ) (29460166244360,29505621300086), powerIntervalFromScaled (1077988933907016451/500000000000000000:ℚ) (30570377207310,30619161463959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1562784785693/822319104000:ℚ) (40803814112472,41066656761217), powerIntervalFromScaled (1044018051853/548212736000:ℚ) (40989437924451,41254331294675)⟩,⟨powerIntervalFromScaled (2086047215980774091/1000000000000000000:ℚ) (29138786929246,29183289339475), powerIntervalFromScaled (1070253593786166451/500000000000000000:ℚ) (30251822935187,30299645942776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (43381013479021,43672669409854), powerIntervalFromScaled (250677/128000:ℚ) (43578361429566,43872253415535)⟩,⟨powerIntervalFromScaled (2343767152635674091/1000000000000000000:ℚ) (34518936051154,34580014999563), powerIntervalFromScaled (1201149699829166451/500000000000000000:ℚ) (35779928290659,35845073602533)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (41142451357165,41409038097092), powerIntervalFromScaled (26197401787/13705318400:ℚ) (41323615334163,41592210376378)⟩,⟨powerIntervalFromScaled (2111528002215302219/1000000000000000000:ℚ) (29657932048056,29703975826500), powerIntervalFromScaled (1082964080144355943/500000000000000000:ℚ) (30775812265639,30825218953064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1044018051853/548212736000:ℚ) (40989437924451,41254331294675), powerIntervalFromScaled (784634684933/411159552000:ℚ) (41175519634437,41442472680099)⟩,⟨powerIntervalFromScaled (2096226658943902219/1000000000000000000:ℚ) (29345839011053,29390954595558), powerIntervalFromScaled (1075477195330405943/500000000000000000:ℚ) (30466825303280,30515296564716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250677/128000:ℚ) (43578361429566,43872253415535), powerIntervalFromScaled (62799/32000:ℚ) (43776196199298,44072333898729)⟩,⟨powerIntervalFromScaled (2355119009455402219/1000000000000000000:ℚ) (34762388708500,34824247663356), powerIntervalFromScaled (1206970256261905943/500000000000000000:ℚ) (36032399433320,36098366614482)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941)⟩ ![
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (41323615334163,41592210376378), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41505211909153,41775823729240)⟩,⟨powerIntervalFromScaled (2121217594189295371/1000000000000000000:ℚ) (29856098043947,29902733629552), powerIntervalFromScaled (2175878212452449447/1000000000000000000:ℚ) (30981671782862,31031704155922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784634684933/411159552000:ℚ) (41175519634437,41442472680099), powerIntervalFromScaled (629004664781/328927641600:ℚ) (41362059422406,41631081110644)⟩,⟨powerIntervalFromScaled (2106408024216695371/1000000000000000000:ℚ) (29553387856634,29599120184856), powerIntervalFromScaled (2161403950592849447/1000000000000000000:ℚ) (30682351528883,30731474803174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (43776196199298,44072333898729), powerIntervalFromScaled (50343/25600:ℚ) (43974517979559,44272911064847)⟩,⟨powerIntervalFromScaled (2366475680702795371/1000000000000000000:ℚ) (35006478933510,35069122387854), powerIntervalFromScaled (2425586946013149447/1000000000000000000:ℚ) (36285540380145,36352334153602)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41505211909153,41775823729240), powerIntervalFromScaled (789072390791/411159552000:ℚ) (41687241246737,41959878332339)⟩,⟨powerIntervalFromScaled (2130906541980081761/1000000000000000000:ℚ) (30054662712035,30101893183565), powerIntervalFromScaled (2185828002967254941/1000000000000000000:ℚ) (31187954212845,31238615520753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (629004664781/328927641600:ℚ) (41362059422406,41631081110644), powerIntervalFromScaled (525251318013/274106368000:ℚ) (41549057468031,41820156779143)⟩,⟨powerIntervalFromScaled (2116591293305381761/1000000000000000000:ℚ) (29761432138596,29807784776310), powerIntervalFromScaled (2171855847647654941/1000000000000000000:ℚ) (30898400270091,30948179312714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50343/25600:ℚ) (43974517979559,44272911064847), powerIntervalFromScaled (126117/64000:ℚ) (44173326961373,44473985118959)⟩,⟨powerIntervalFromScaled (2377837149020681761/1000000000000000000:ℚ) (35251205630221,35314638075627), powerIntervalFromScaled (2437238681629254941/1000000000000000000:ℚ) (36539350032865,36606975120425)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (41687241246737,41959878332339), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41869703511249,42144374362052)⟩,⟨powerIntervalFromScaled (85623793027392829/40000000000000000:ℚ) (30253624538672,30301452969213), powerIntervalFromScaled (1097888755301594107/500000000000000000:ℚ) (31394658015750,31445951502067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (525251318013/274106368000:ℚ) (41549057468031,41820156779143), powerIntervalFromScaled (3157992492251/1644638208000:ℚ) (41736513950687,42009699878113)⟩,⟨powerIntervalFromScaled (85071057912568829/40000000000000000:ℚ) (29969970535930,30016947045243), powerIntervalFromScaled (1091155031104644107/500000000000000000:ℚ) (31114970191333,31165408754230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (44173326961373,44473985118959), powerIntervalFromScaled (252753/128000:ℚ) (44372623335442,44675556265799)⟩,⟨powerIntervalFromScaled (95568135885936829/40000000000000000:ℚ) (35496567708598,35560793635178), powerIntervalFromScaled (1224447850488944107/500000000000000000:ℚ) (36793827299087,36862288421354)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41869703511249,42144374362052), powerIntervalFromScaled (198055681993/102789888000:ℚ) (42052598866759,42329311994477)⟩,⟨powerIntervalFromScaled (215028242550231549/100000000000000000:ℚ) (30452982016511,30501411473467), powerIntervalFromScaled (2205726714237844681/1000000000000000000:ℚ) (31601781657974,31653710560611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3157992492251/1644638208000:ℚ) (41736513950687,42009699878113), powerIntervalFromScaled (395559634553/205579776000:ℚ) (41924429049448,42199710599756)⟩,⟨powerIntervalFromScaled (213696346944611549/100000000000000000:ℚ) (30179001733969,30226605673320), powerIntervalFromScaled (2192766574765744681/1000000000000000000:ℚ) (31332059963303,31383161794878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252753/128000:ℚ) (44372623335442,44675556265799), powerIntervalFromScaled (31659/16000:ℚ) (44572407292152,44877624709765)⟩,⟨powerIntervalFromScaled (240057440792161549/100000000000000000:ℚ) (35742564084490,35807587980882), powerIntervalFromScaled (2460557985766644681/1000000000000000000:ℚ) (37048971092231,37118272968599)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (42052598866759,42329311994477), powerIntervalFromScaled (12700766345/6578552832:ℚ) (42235927477072,42514691405432)⟩,⟨powerIntervalFromScaled (2159969321731496101/1000000000000000000:ℚ) (30652733644432,30701767189529), powerIntervalFromScaled (2215675592855465943/1000000000000000000:ℚ) (31809323612094,31861891163308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (395559634553/205579776000:ℚ) (41924429049448,42199710599756), powerIntervalFromScaled (1056987220199/548212736000:ℚ) (42112802943092,42390189135955)⟩,⟨powerIntervalFromScaled (2147152340000396101/1000000000000000000:ℚ) (30388524424299,30436759348451), powerIntervalFromScaled (2203225365907765943/1000000000000000000:ℚ) (31549668262889,31601437108006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (44572407292152,44877624709765), powerIntervalFromScaled (253791/128000:ℚ) (44772679021573,45080190654917)⟩,⟨powerIntervalFromScaled (2411950164270796101/1000000000000000000:ℚ) (35989193679549,36055020032919), powerIntervalFromScaled (2472225517803965943/1000000000000000000:ℚ) (37304780331466,37374927680116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (42235927477072,42514691405432), powerIntervalFromScaled (265124355051/137053184000:ℚ) (42419689505729,42700512770452)⟩,⟨powerIntervalFromScaled (2169655494770417269/1000000000000000000:ℚ) (30852877927475,30902518616759), powerIntervalFromScaled (69550753923293729/31250000000000000:ℚ) (32017282356792,32070491783185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1056987220199/548212736000:ℚ) (42112802943092,42390189135955), powerIntervalFromScaled (317744624477/164463820800:ℚ) (42301635810100,42581135678280)⟩,⟨powerIntervalFromScaled (2157343041372417269/1000000000000000000:ℚ) (30598537304691,30647406764737), powerIntervalFromScaled (69177700510256229/31250000000000000:ℚ) (31767793773111,31820233373088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (44772679021573,45080190654917), powerIntervalFromScaled (25431/12800:ℚ) (44973438713459,45283254304984)⟩,⟨powerIntervalFromScaled (2423330649220517269/1000000000000000000:ℚ) (36236455421171,36303088717211), powerIntervalFromScaled (77621821218706229/31250000000000000:ℚ) (37561253941654,37632251479547)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (42419689505729,42700512770452), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42603885116009,42886776264798)⟩,⟨powerIntervalFromScaled (2179340925116132833/1000000000000000000:ℚ) (31053413376798,31103664260634), powerIntervalFromScaled (2235572291502095739/1000000000000000000:ℚ) (32225656376814,32279510899330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317744624477/164463820800:ℚ) (42301635810100,42581135678280), powerIntervalFromScaled (3183930828943/1644638208000:ℚ) (42490927828659,42772550417990)⟩,⟨powerIntervalFromScaled (2167535555553232833/1000000000000000000:ℚ) (30809039079055,30858546622409), powerIntervalFromScaled (2224149706821295739/1000000000000000000:ℚ) (31986435183061,32039549275666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (44973438713459,45283254304984), powerIntervalFromScaled (254829/128000:ℚ) (45174686557249,45486815863358)⟩,⟨powerIntervalFromScaled (2434715845889132833/1000000000000000000:ℚ) (36484348242449,36551792965367), powerIntervalFromScaled (2495576251358095739/1000000000000000000:ℚ) (37818390853276,37890243296152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42603885116009,42886776264798), powerIntervalFromScaled (399261701167/205579776000:ℚ) (42788514470929,43073482063450)⟩,⟨powerIntervalFromScaled (2189025593362978687/1000000000000000000:ℚ) (31254338509598,31305202632668), powerIntervalFromScaled (2245520070022943657/1000000000000000000:ℚ) (32434444162882,32488946996806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3183930828943/1644638208000:ℚ) (42490927828659,42772550417990), powerIntervalFromScaled (265867951093/137053184000:ℚ) (42680679176659,42964433546030)⟩,⟨powerIntervalFromScaled (2177729864627978687/1000000000000000000:ℚ) (31020028457353,31070177627750), powerIntervalFromScaled (2234615218280943657/1000000000000000000:ℚ) (32205591187817,32259383507269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (45174686557249,45486815863358), powerIntervalFromScaled (63837/32000:ℚ) (45376422742072,45690875533102)⟩,⟨powerIntervalFromScaled (2446105737486978687/1000000000000000000:ℚ) (36732871082086,36801131714610), powerIntervalFromScaled (2507259416988143657/1000000000000000000:ℚ) (38076190002382,38148902064753)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (42788514470929,43073482063450), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42973577733245,43260630341114)⟩,⟨powerIntervalFromScaled (274838685025265213/125000000000000000:ℚ) (31455651849056,31507132250364), powerIntervalFromScaled (1127733720254315417/500000000000000000:ℚ) (32643644211666,32698798566622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265867951093/137053184000:ℚ) (42680679176659,42964433546030), powerIntervalFromScaled (188052941017/96743424000:ℚ) (42870890031699,43156785253033)⟩,⟨powerIntervalFromScaled (273490743846890213/125000000000000000:ℚ) (31231504155537,31282298493033), powerIntervalFromScaled (1122541465850265417/500000000000000000:ℚ) (32425260488400,32479734765361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (45376422742072,45690875533102), powerIntervalFromScaled (255867/128000:ℚ) (45578647456742,45895433516948)⟩,⟨powerIntervalFromScaled (307187538414552713/125000000000000000:ℚ) (36982022884359,37051103907732), powerIntervalFromScaled (1259473879046015417/500000000000000000:ℚ) (38334650330532,38408226725678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42973577733245,43260630341114), powerIntervalFromScaled (9431455759/4837171200:ℚ) (43159075065453,43448221272219)⟩,⟨powerIntervalFromScaled (2208392566420870353/1000000000000000000:ℚ) (31657351924289,31709451637155), powerIntervalFromScaled (453082876492298213/200000000000000000:ℚ) (32853255025709,32909064105659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188052941017/96743424000:ℚ) (42870890031699,43156785253033), powerIntervalFromScaled (1601692290731/822319104000:ℚ) (43061560571085,43349605729325)⟩,⟨powerIntervalFromScaled (2198123796266270353/1000000000000000000:ℚ) (31443464895501,31494907936469), powerIntervalFromScaled (451110565634418213/200000000000000000:ℚ) (32645441791708,32700601753281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (45578647456742,45895433516948), powerIntervalFromScaled (128193/64000:ℚ) (45781360889765,46100490017299)⟩,⟨powerIntervalFromScaled (2468899538770570353/1000000000000000000:ℚ) (37231802599049,37301708493022), powerIntervalFromScaled (506128251393898213/200000000000000000:ℚ) (38593770784737,38668216224703)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (43159075065453,43448221272219), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43345006629791,43636255030920)⟩,⟨powerIntervalFromScaled (1109037416450654351/500000000000000000:ℚ) (31859437270276,31912159322339), powerIntervalFromScaled (1137680437742338249/500000000000000000:ℚ) (33063275113369,33119742116611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1601692290731/822319104000:ℚ) (43061560571085,43349605729325), powerIntervalFromScaled (213991277709/109642547200:ℚ) (43252690971833,43542895164922)⟩,⟨powerIntervalFromScaled (1104161691732254351/500000000000000000:ℚ) (31655909404999,31708004682126), powerIntervalFromScaled (1133012444442438249/500000000000000000:ℚ) (32866133810444,32921983180170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (45781360889765,46100490017299), powerIntervalFromScaled (51381/25600:ℚ) (45984563229336,46306045236228)⟩,⟨powerIntervalFromScaled (1240151707666254351/500000000000000000:ℚ) (37482209181383,37552944424216), powerIntervalFromScaled (1271169948007738249/500000000000000000:ℚ) (38853550317395,38928869512985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43345006629791,43636255030920), powerIntervalFromScaled (33534336529/17131648000:ℚ) (43531372588239,43824731791098)⟩,⟨powerIntervalFromScaled (2227756260620158111/1000000000000000000:ℚ) (32061906427817,32115253841035), powerIntervalFromScaled (1142653449640853279/500000000000000000:ℚ) (33273702988776,33330831107943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (213991277709/109642547200:ℚ) (43252690971833,43542895164922), powerIntervalFromScaled (201022109363/102789888000:ℚ) (43444281410666,43736653749532)⟩,⟨powerIntervalFromScaled (2218524694824358111/1000000000000000000:ℚ) (31868836417598,31921587459886), powerIntervalFromScaled (1138249547562553279/500000000000000000:ℚ) (33087335263067,33143877760923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (45984563229336,46306045236228), powerIntervalFromScaled (16089/8000:ℚ) (46188254663341,46512099375482)⟩,⟨powerIntervalFromScaled (2491711920574658111/1000000000000000000:ℚ) (37733241591978,37804810660439), powerIntervalFromScaled (1277021828860053279/500000000000000000:ℚ) (39113987886245,39190185547019)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (43531372588239,43824731791098), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43718173102518,44013651726363)⟩,⟨powerIntervalFromScaled (447487366129462247/200000000000000000:ℚ) (32264757943465,32318733734112), powerIntervalFromScaled (573813108413769103/250000000000000000:ℚ) (33484537171763,33542329593821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201022109363/102789888000:ℚ) (43444281410666,43736653749532), powerIntervalFromScaled (3222838333981/1644638208000:ℚ) (43636332064021,43930881672558)⟩,⟨powerIntervalFromScaled (445745542578002247/200000000000000000:ℚ) (32082244672603,32135655005365), powerIntervalFromScaled (571743857068644103/250000000000000000:ℚ) (33309044873724,33366284216118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (46188254663341,46512099375482), powerIntervalFromScaled (257943/128000:ℚ) (46392435379362,46718652636484)⟩,⟨powerIntervalFromScaled (500625007631502247/200000000000000000:ℚ) (37984898796781,38057306166137), powerIntervalFromScaled (641438131166794103/250000000000000000:ℚ) (39375082454305,39452163288574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43718173102518,44013651726363), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43905408334094,44203015010051)⟩,⟨powerIntervalFromScaled (2247116524145393717/1000000000000000000:ℚ) (32467990369477,32522597548147), powerIntervalFromScaled (2305197458505505893/1000000000000000000:ℚ) (33695776187817,33754236094062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3222838333981/1644638208000:ℚ) (43636332064021,43930881672558), powerIntervalFromScaled (538220486359/274106368000:ℚ) (43828843108047,44125579123096)⟩,⟨powerIntervalFromScaled (2238932420295693717/1000000000000000000:ℚ) (32296132915014,32350206059873), powerIntervalFromScaled (2297453869810005893/1000000000000000000:ℚ) (33531261372192,33589201271960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (46392435379362,46718652636484), powerIntervalFromScaled (129231/64000:ℚ) (46597105564672,46925705220329)⟩,⟨powerIntervalFromScaled (2514542751829793717/1000000000000000000:ℚ) (38237179767028,38310429911047), powerIntervalFromScaled (2577466479533305893/1000000000000000000:ℚ) (39636832989812,39714801704634)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43905408334094,44203015010051), powerIntervalFromScaled (107939944329/54821273600:ℚ) (44093078444180,44392821815229)⟩,⟨powerIntervalFromScaled (2256795322368923729/1000000000000000000:ℚ) (32671602263760,32726843835362), powerIntervalFromScaled (2315141953831650117/1000000000000000000:ℚ) (33907418568030,33966549134090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (538220486359/274106368000:ℚ) (43828843108047,44125579123096), powerIntervalFromScaled (3235807502327/1644638208000:ℚ) (44021814718605,44320746289939)⟩,⟨powerIntervalFromScaled (2249138799764223729/1000000000000000000:ℚ) (32510499895459,32565239370344), powerIntervalFromScaled (2307934401302650117/1000000000000000000:ℚ) (33753983493829,33812627660232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (46597105564672,46925705220329), powerIntervalFromScaled (258981/128000:ℚ) (46802265406240,47133257327791)⟩,⟨powerIntervalFromScaled (2525965045426723729/1000000000000000000:ℚ) (38490083479172,38564180870117), powerIntervalFromScaled (2589185505087850117/1000000000000000000:ℚ) (39899238466187,39978099767363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (44093078444180,44392821815229), powerIntervalFromScaled (405562375529/205579776000:ℚ) (44281183593730,44583072314694)⟩,⟨powerIntervalFromScaled (113323660333180491/50000000000000000:ℚ) (32875592189816,32931471153580), powerIntervalFromScaled (2325085899728420717/1000000000000000000:ℚ) (34119462849039,34179267244870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3235807502327/1644638208000:ℚ) (44021814718605,44320746289939), powerIntervalFromScaled (6484584173/3289276416:ℚ) (44215247071269,44516383361578)⟩,⟨powerIntervalFromScaled (112967341705305491/50000000000000000:ℚ) (32725344370129,32780753689279), powerIntervalFromScaled (2318417004416820717/1000000000000000000:ℚ) (33977209979504,34036562118227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (46802265406240,47133257327791), powerIntervalFromScaled (519/256:ℚ) (47007915090730,47341309159321)⟩,⟨powerIntervalFromScaled (126869595143480491/50000000000000000:ℚ) (38743608914834,38818558023462), powerIntervalFromScaled (2600909584191120717/1000000000000000000:ℚ) (40162297861957,40242056454027)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (44281183593730,44583072314694), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44469723943449,44773766680974)⟩,⟨powerIntervalFromScaled (1138075079232537151/500000000000000000:ℚ) (33079958716684,33136478066156), powerIntervalFromScaled (2335029276386634767/1000000000000000000:ℚ) (34331907572974,34392388962858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3289276416:ℚ) (44215247071269,44516383361578), powerIntervalFromScaled (1082925556891/548212736000:ℚ) (44409140341332,44712490526200)⟩,⟨powerIntervalFromScaled (1134778253109487151/500000000000000000:ℚ) (32940665100730,32996747774686), powerIntervalFromScaled (2328901660909234767/1000000000000000000:ℚ) (34200939575546,34261003388692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (47007915090730,47341309159321), powerIntervalFromScaled (260019/128000:ℚ) (47214054804505,47549860915050)⟩,⟨powerIntervalFromScaled (1274411654082537151/500000000000000000:ℚ) (38997755060752,39073560356311), powerIntervalFromScaled (2612638699794234767/1000000000000000000:ℚ) (40426010160720,40506670746961)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44469723943449,44773766680974), powerIntervalFromScaled (271425029413/137053184000:ℚ) (44658699653786,44964905086330)⟩,⟨powerIntervalFromScaled (57145653982468139/25000000000000000:ℚ) (33284700418898,33341863141943), powerIntervalFromScaled (293121508011567271/125000000000000000:ℚ) (34544751287420,34605912829968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1082925556891/548212736000:ℚ) (44409140341332,44712490526200), powerIntervalFromScaled (1627630627423/822319104000:ℚ) (44603494703799,44909067971692)⟩,⟨powerIntervalFromScaled (56994194977175639/25000000000000000:ℚ) (33156460854427,33213220390033), powerIntervalFromScaled (292423544078592271/125000000000000000:ℚ) (34425171033696,34485950219785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (47214054804505,47549860915050), powerIntervalFromScaled (130269/64000:ℚ) (47420684733625,47758912794786)⟩,⟨powerIntervalFromScaled (64006481135108139/25000000000000000:ℚ) (39252520908728,39329186858955), powerIntervalFromScaled (328046604367267271/125000000000000000:ℚ) (40690374351090,40771941633506)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (44658699653786,44964905086330), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44848110884941,45156487702755)⟩,⟨powerIntervalFromScaled (1147750595389416257/500000000000000000:ℚ) (33489815876434,33547624955232), powerIntervalFromScaled (1177457121613063441/500000000000000000:ℚ) (34757992545345,34819837393491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1627630627423/822319104000:ℚ) (44603494703799,44909067971692), powerIntervalFromScaled (3261745839019/1644638208000:ℚ) (44798310333396,45106115885642)⟩,⟨powerIntervalFromScaled (1144990347890066257/500000000000000000:ℚ) (33372730403787,33430170304187), powerIntervalFromScaled (1174938530757413441/500000000000000000:ℚ) (34649903111040,34711401365004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (47420684733625,47758912794786), powerIntervalFromScaled (261057/128000:ℚ) (47627805063851,47968464998022)⟩,⟨powerIntervalFromScaled (1285849849381366257/500000000000000000:ℚ) (39507905455583,39585436526699), powerIntervalFromScaled (1318055986376413441/500000000000000000:ℚ) (40955389426643,41037868105969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44848110884941,45156487702755), powerIntervalFromScaled (40871271271/20557977600:ℚ) (45037957796861,45348514701976)⟩,⟨powerIntervalFromScaled (576293808651883271/250000000000000000:ℚ) (33695303674651,33753762085705), powerIntervalFromScaled (18918846354088069/8000000000000000:ℚ) (34971629905067,35034161206069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3261745839019/1644638208000:ℚ) (44798310333396,45106115885642), powerIntervalFromScaled (136176267633/68526592000:ℚ) (44993587404565,45303634455338)⟩,⟨powerIntervalFromScaled (575048794863258271/250000000000000000:ℚ) (33589472526722,33647596291363), powerIntervalFromScaled (18882942156777669/8000000000000000:ℚ) (34875134569961,34937355583145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (47627805063851,47968464998022), powerIntervalFromScaled (32697/16000:ℚ) (47835415980644,48178517723930)⟩,⟨powerIntervalFromScaled (645786163124633271/250000000000000000:ℚ) (39763907703096,39842308359806), powerIntervalFromScaled (21182848771651269/8000000000000000:ℚ) (41221054385866,41304449161557)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (45037957796861,45348514701976), powerIntervalFromScaled (546000396007/274106368000:ℚ) (45228240549244,45540986255455)⟩,⟨powerIntervalFromScaled (2314848272574095883/1000000000000000000:ℚ) (33901162404248,33960273118375), powerIntervalFromScaled (2374796697763375177/1000000000000000000:ℚ) (35185661930195,35248882825635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136176267633/68526592000:ℚ) (44993587404565,45303634455338), powerIntervalFromScaled (654943001473/328927641600:ℚ) (45189326091467,45501623867771)⟩,⟨powerIntervalFromScaled (2310411233344495883/1000000000000000000:ℚ) (33806686006436,33865497131059), powerIntervalFromScaled (2370860458994975177/1000000000000000000:ℚ) (35100864178088,35163811638242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (47835415980644,48178517723930), powerIntervalFromScaled (52419/25600:ℚ) (48043517669164,48389071171368)⟩,⟨powerIntervalFromScaled (2594594090952395883/1000000000000000000:ℚ) (40020526657958,40099801363444), powerIntervalFromScaled (2659605189354675177/1000000000000000000:ℚ) (41487368232112,41571683802344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (45228240549244,45540986255455), powerIntervalFromScaled (820575762601/411159552000:ℚ) (45418959301540,45733902534391)⟩,⟨powerIntervalFromScaled (1162260143277265417/500000000000000000:ℚ) (34107390661214,34167156643552), powerIntervalFromScaled (298092116798940721/125000000000000000:ℚ) (35400087189594,35464000815373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (654943001473/328927641600:ℚ) (45189326091467,45501623867771), powerIntervalFromScaled (1640599795769/822319104000:ℚ) (45385526567985,45700084309636)⟩,⟨powerIntervalFromScaled (1160314420388415417/500000000000000000:ℚ) (34024369631373,34083871608017), powerIntervalFromScaled (297669388989503221/125000000000000000:ℚ) (35327090708243,35390768299523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (48043517669164,48389071171368), powerIntervalFromScaled (131307/64000:ℚ) (48252110314277,48600125538878)⟩,⟨powerIntervalFromScaled (1303023999273265417/500000000000000000:ℚ) (40277761331717,40357914547643), powerIntervalFromScaled (333919904355028221/125000000000000000:ℚ) (41754329973554,41839571035218)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (45418959301540,45733902534391), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45610114212948,45927263709720)⟩,⟨powerIntervalFromScaled (1167095629255393509/500000000000000000:ℚ) (34313987046784,34374411256789), powerIntervalFromScaled (2394676484894626619/1000000000000000000:ℚ) (35614904257318,35679513743661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1640599795769/822319104000:ℚ) (45385526567985,45700084309636), powerIntervalFromScaled (1095894725237/548212736000:ℚ) (45582189007723,45899015967330)⟩,⟨powerIntervalFromScaled (1165423992577643509/500000000000000000:ℚ) (34242522195169,34302718512169), powerIntervalFromScaled (2391851710655626619/1000000000000000000:ℚ) (35553812938378,35618224341344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (48252110314277,48600125538878), powerIntervalFromScaled (263133/128000:ℚ) (48461194100552,48811681024686)⟩,⟨powerIntervalFromScaled (1308753179892243509/500000000000000000:ℚ) (40535610740747,40616646927248), powerIntervalFromScaled (2683118216391226619/1000000000000000000:ℚ) (42021938623119,42108109871819)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45610114212948,45927263709720), powerIntervalFromScaled (137287683297/68526592000:ℚ) (45801705442423,46121069952113)⟩,⟨powerIntervalFromScaled (1171930585244775261/500000000000000000:ℚ) (34520950167380,34582035558827), powerIntervalFromScaled (480923066022434527/200000000000000000:ℚ) (35830111712577,35895420184025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1095894725237/548212736000:ℚ) (45582189007723,45899015967330), powerIntervalFromScaled (823542189971/411159552000:ℚ) (45779313584006,46098419026959)⟩,⟨powerIntervalFromScaled (1170534324983525261/500000000000000000:ℚ) (34461142496594,34522036638577), powerIntervalFromScaled (480470047519354527/200000000000000000:ℚ) (35781029651549,35846178543157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (48461194100552,48811681024686), powerIntervalFromScaled (65913/32000:ℚ) (48670769212261,49023737826708)⟩,⟨powerIntervalFromScaled (1314484579624975261/500000000000000000:ℚ) (40794073906182,40875997521866), powerIntervalFromScaled (538976423514334527/200000000000000000:ℚ) (42290193198468,42377299328515)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (45801705442423,46121069952113), powerIntervalFromScaled (330120507349/164463820800:ℚ) (45993733148672,46315321431983)⟩,⟨powerIntervalFromScaled (1176765002311190297/500000000000000000:ℚ) (34728278634579,34790028155563), powerIntervalFromScaled (482910690194711943/200000000000000000:ℚ) (36045708139690,36111718715105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (823542189971/411159552000:ℚ) (45779313584006,46098419026959), powerIntervalFromScaled (3300653344057/1644638208000:ℚ) (45976900469883,46298293674334)⟩,⟨powerIntervalFromScaled (1175645409390340297/500000000000000000:ℚ) (34680229339506,34741824787391), powerIntervalFromScaled (482570135041731943/200000000000000000:ℚ) (36008739635845,36074629689451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (48670769212261,49023737826708), powerIntervalFromScaled (264171/128000:ℚ) (48880835833384,49236296142544)⟩,⟨powerIntervalFromScaled (1320218190803090297/500000000000000000:ℚ) (41053149853874,41135965355820), powerIntervalFromScaled (541330184405931943/200000000000000000:ℚ) (42559092721928,42647138426337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (45993733148672,46315321431983), powerIntervalFromScaled (826876436963/411159552000:ℚ) (46186197490154,46510018319479)⟩,⟨powerIntervalFromScaled (36924964736313581/15625000000000000:ℚ) (34935971065050,34998387657984), powerIntervalFromScaled (2424490828496695369/1000000000000000000:ℚ) (36261692128030,36328407920591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3300653344057/1644638208000:ℚ) (45976900469883,46298293674334), powerIntervalFromScaled (6484584173/3224780800:ℚ) (46174949838129,46498640094972)⟩,⟨powerIntervalFromScaled (73797327351411537/31250000000000000:ℚ) (34899781532793,34962081763789), powerIntervalFromScaled (2423353006045995369/1000000000000000000:ℚ) (36236941684343,36303576569696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (48880835833384,49236296142544), powerIntervalFromScaled (26469/12800:ℚ) (49091394147606,49449356169487)⟩,⟨powerIntervalFromScaled (41436062681176081/15625000000000000:ℚ) (41312837614347,41396549458100), powerIntervalFromScaled (2718424613497495369/1000000000000000000:ℚ) (42828636220458,42917626190945)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (46186197490154,46510018319479), powerIntervalFromScaled (32488298257/16123904000:ℚ) (46379098625088,46705160784494)⟩,⟨powerIntervalFromScaled (148304023018290059/62500000000000000:ℚ) (35144026080520,35207112682139), powerIntervalFromScaled (2434427443787783797/1000000000000000000:ℚ) (36478062271988,36545486389191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3224780800:ℚ) (46174949838129,46498640094972), powerIntervalFromScaled (3313622512403/1644638208000:ℚ) (46373461861241,46699458474102)⟩,⟨powerIntervalFromScaled (148233725193133809/62500000000000000:ℚ) (35119797890342,35182806377948), powerIntervalFromScaled (2433857212748583797/1000000000000000000:ℚ) (36465634595066,36533017978304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (49091394147606,49449356169487), powerIntervalFromScaled (265209/128000:ℚ) (49302444338322,49662918104517)⟩,⟨powerIntervalFromScaled (166461502127365059/62500000000000000:ℚ) (41573136222756,41657748862327), powerIntervalFromScaled (2730203175790083797/1000000000000000000:ℚ) (43098822725591,43188761652569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (46379098625088,46705160784494), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1191264931254287231/500000000000000000:ℚ) (35352442307730,35416201849088), powerIntervalFromScaled (2444363278040600351/1000000000000000000:ℚ) (36694817170930,36762952714585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3313622512403/1644638208000:ℚ) (46373461861241,46699458474102), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1190983093061937231/500000000000000000:ℚ) (35340277230967,35403997444970), powerIntervalFromScaled (2444363278040600351/1000000000000000000:ℚ) (36694817170930,36762952714585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (49302444338322,49662918104517), powerIntervalFromScaled (519/250:ℚ) (49513986588635,49876982144308)⟩,⟨powerIntervalFromScaled (1337432216915987231/500000000000000000:ℚ) (41834044718836,41919562606697), powerIntervalFromScaled (2741986592805400351/1000000000000000000:ℚ) (43369651273411,43460543845987)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T0Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T0Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T0Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T0Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T0Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T0Pack4Fast.wy smallRowParametersB9T0Pack4Fast.wz smallRowParametersB9T0Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T1Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(6484584173/6424368000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(6484584173/6424368000:ℚ)]⟩,(4613627273129/8000000000000:ℚ),(4285059273129/8000000000000:ℚ),(27907/100000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6484584173/25697472000:ℚ) (483483666579,490187113237)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696), powerIntervalFromScaled (1066432811/3212184000:ℚ) (884082481466,893884597558)⟩,⟨powerIntervalFromScaled (109429337351340771/250000000000000000:ℚ) (3001617130419,3006768664631), powerIntervalFromScaled (348497424212697427/500000000000000000:ℚ) (5910781374237,5915211546836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800)⟩,⟨powerIntervalFromScaled (103813856020290771/250000000000000000:ℚ) (2779905732806,2784981244831), powerIntervalFromScaled (340662121040397427/500000000000000000:ℚ) (5718204797990,5722760726049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/25697472000:ℚ) (483483666579,490187113237), powerIntervalFromScaled (6484584173/17131648000:ℚ) (1179729873542,1191246800007)⟩,⟨powerIntervalFromScaled (101995282290115771/250000000000000000:ℚ) (2709256698422,2714302781875), powerIntervalFromScaled (339179405918147427/500000000000000000:ℚ) (5681988168836,5686566724415)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (884082481466,893884597558), powerIntervalFromScaled (79676453/200761500:ℚ) (1309269444601,1321425054725)⟩,⟨powerIntervalFromScaled (296337801668579513/500000000000000000:ℚ) (4667459345563,4672529730795), powerIntervalFromScaled (180314549178360317/250000000000000000:ℚ) (6212866514808,6217081527273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878)⟩,⟨powerIntervalFromScaled (284026221210929513/500000000000000000:ℚ) (4387701054993,4392854405198), powerIntervalFromScaled (174732322408110317/250000000000000000:ℚ) (5934692080153,5939106009146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/17131648000:ℚ) (1179729873542,1191246800007), powerIntervalFromScaled (45392089211/102789888000:ℚ) (1656019758187,1669610688438)⟩,⟨powerIntervalFromScaled (278928519982929513/500000000000000000:ℚ) (4273463100086,4278643110455), powerIntervalFromScaled (172923364376460317/250000000000000000:ℚ) (5845408759727,5849882638148)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1309269444601,1321425054725), powerIntervalFromScaled (2758036933/6424368000:ℚ) (1556299823320,1569515364384)⟩,⟨powerIntervalFromScaled (650879840814594803/1000000000000000000:ℚ) (5349847200193,5354617665645), powerIntervalFromScaled (716318247630542527/1000000000000000000:ℚ) (6150980885512,6155241713530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509)⟩,⟨powerIntervalFromScaled (625496221602094803/1000000000000000000:ℚ) (5048665578298,5053584711115), powerIntervalFromScaled (691800355831742527/1000000000000000000:ℚ) (5846724693440,5851197702303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/102789888000:ℚ) (1656019758187,1669610688438), powerIntervalFromScaled (6484584173/13705318400:ℚ) (1927456589296,1941934938736)⟩,⟨powerIntervalFromScaled (613637883379394803/1000000000000000000:ℚ) (4909852011371,4914831138053), powerIntervalFromScaled (681643216271942527/1000000000000000000:ℚ) (5722104706252,5726658178199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/6424368000:ℚ) (1556299823320,1569515364384), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (330685080919747831/500000000000000000:ℚ) (5475904044403,5480605036821), powerIntervalFromScaled (726632226487296209/1000000000000000000:ℚ) (6280410248630,6284574255238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (317724620855247831/500000000000000000:ℚ) (5166107664950,5170971788948), powerIntervalFromScaled (701338537807496209/1000000000000000000:ℚ) (5964513924486,5968907402001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/13705318400:ℚ) (1927456589296,1941934938736), powerIntervalFromScaled (6484584173/12848736000:ℚ) (2221507569873,2236750691062)⟩,⟨powerIntervalFromScaled (310895312188547831/500000000000000000:ℚ) (5005157665365,5010096193917), powerIntervalFromScaled (689516549889696209/1000000000000000000:ℚ) (5818630926284,5823122407519)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2121067424634,2136070538698)⟩,⟨powerIntervalFromScaled (166737017415566113/250000000000000000:ℚ) (5543304574101,5547966718730), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023)⟩,⟨powerIntervalFromScaled (160179874732441113/250000000000000000:ℚ) (5228636641285,5233469920472), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/12848736000:ℚ) (2221507569873,2236750691062), powerIntervalFromScaled (6484584173/12092928000:ℚ) (2538466653288,2554335598674)⟩,⟨powerIntervalFromScaled (156280390916166113/250000000000000000:ℚ) (5044261307456,5049182428057), powerIntervalFromScaled (13851952527447247/20000000000000000:ℚ) (5856542136265,5861008644537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2121067424634,2136070538698), powerIntervalFromScaled (845802061/1606092000:ℚ) (2439474621860,2455168600774)⟩,⟨powerIntervalFromScaled (667611967275618721/1000000000000000000:ℚ) (5551343963569,5556001396334), powerIntervalFromScaled (183157362159712687/250000000000000000:ℚ) (6356056330481,6360161985397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133)⟩,⟨powerIntervalFromScaled (641311372939718721/1000000000000000000:ℚ) (5235673647411,5240503388417), powerIntervalFromScaled (176614780664137687/250000000000000000:ℚ) (6028052265569,6032401462469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/12092928000:ℚ) (2538466653288,2554335598674), powerIntervalFromScaled (19453752519/34263296000:ℚ) (2878613427365,2894953580396)⟩,⟨powerIntervalFromScaled (623633469313418721/1000000000000000000:ℚ) (5026779999185,5031708955586), powerIntervalFromScaled (172722381443362687/250000000000000000:ℚ) (5835515220619,5839995623098)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2439474621860,2455168600774), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2782314794454,2798541110767)⟩,⟨powerIntervalFromScaled (132672674263498619/200000000000000000:ℚ) (5499959262796,5504646525288), powerIntervalFromScaled (728312428647296449/1000000000000000000:ℚ) (6301574873936,6305722684664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635)⟩,⟨powerIntervalFromScaled (127446383206138619/200000000000000000:ℚ) (5187231807906,5192085631527), powerIntervalFromScaled (702054423382096449/1000000000000000000:ℚ) (5973384232751,5977771586094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19453752519/34263296000:ℚ) (2878613427365,2894953580396), powerIntervalFromScaled (123207099287/205579776000:ℚ) (3242214604367,3258856252647)⟩,⟨powerIntervalFromScaled (123466371425898619/200000000000000000:ℚ) (4952963442556,4957924528051), powerIntervalFromScaled (684398548096796449/1000000000000000000:ℚ) (5755827184406,5760359260776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2782314794454,2798541110767), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (654206926771340109/1000000000000000000:ℚ) (5389727390899,5394476330154), powerIntervalFromScaled (89890535278665071/125000000000000000:ℚ) (6186109896280,6190344825592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566)⟩,⟨powerIntervalFromScaled (628490928061640109/1000000000000000000:ℚ) (5083912954497,5088815982337), powerIntervalFromScaled (86627538961202571/125000000000000000:ℚ) (5861749099431,5866212150414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123207099287/205579776000:ℚ) (3242214604367,3258856252647), powerIntervalFromScaled (6484584173/10278988800:ℚ) (3629525283501,3646284142119)⟩,⟨powerIntervalFromScaled (606225058206340109/1000000000000000000:ℚ) (4823696219878,4828709780666), powerIntervalFromScaled (84141787654752571/125000000000000000:ℚ) (5618357331106,5622974844686)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (527096249/803046000:ℚ) (3960307473634,3977016660419)⟩,⟨powerIntervalFromScaled (598369449502678621/1000000000000000000:ℚ) (4732917789068,4737965259223), powerIntervalFromScaled (72543285244433903/100000000000000000:ℚ) (6265316023280,6269491518474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357)⟩,⟨powerIntervalFromScaled (574242317208878621/1000000000000000000:ℚ) (4457516903143,4462651866941), powerIntervalFromScaled (69973008339073903/100000000000000000:ℚ) (5944599162306,5949006320752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/10278988800:ℚ) (3629525283501,3646284142119), powerIntervalFromScaled (71330425903/102789888000:ℚ) (4476243809659,4492628307080)⟩,⟨powerIntervalFromScaled (546808284836578621/1000000000000000000:ℚ) (4150735693597,4155939494095), powerIntervalFromScaled (67746851636653903/100000000000000000:ℚ) (5671129129576,5675714405731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (3960307473634,3977016660419), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (137629829691294511/250000000000000000:ℚ) (4191832026662,4197028429089), powerIntervalFromScaled (678244927171515623/1000000000000000000:ℚ) (5680598740911,5685178158046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201)⟩,⟨powerIntervalFromScaled (132255151296519511/250000000000000000:ℚ) (3955527091380,3960758015866), powerIntervalFromScaled (654106179208915623/1000000000000000000:ℚ) (5388518415382,5393268013399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/102789888000:ℚ) (4476243809659,4492628307080), powerIntervalFromScaled (6484584173/8565824000:ℚ) (5420615060318,5435724504365)⟩,⟨powerIntervalFromScaled (123956899592419511/250000000000000000:ℚ) (3599252318047,3604496842355), powerIntervalFromScaled (626651293569015623/1000000000000000000:ℚ) (5062251544456,5067164511048)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (320202100728662769/500000000000000000:ℚ) (5224889165996,5229724323896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (309437823905762769/500000000000000000:ℚ) (4971015603342,4975968975380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/8565824000:ℚ) (5420615060318,5435724504365), powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514)⟩,⟨powerIntervalFromScaled (26396600943173787/500000000000000000:ℚ) (137809858522,138653756455), powerIntervalFromScaled (292814246984212769/500000000000000000:ℚ) (4586840246877,4591937055456)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (239102922067/500000000000:ℚ) (3414446432216,3419678508476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (136785808547/312500000000:ℚ) (3001589541176,3006741067416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514), powerIntervalFromScaled (6484584173/5139494400:ℚ) (16638194588296,16676918890319)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5400018890319/10000000000000:ℚ) (4075691865147,4080907674992)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19925782647894,19988609435756)⟩,⟨powerIntervalFromScaled (343133026757878621/1000000000000000000:ℚ) (2105450090307,2110129561492), powerIntervalFromScaled (817756618110515623/1000000000000000000:ℚ) (7459786215286,7462901930665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047)⟩,⟨powerIntervalFromScaled (302910188641278621/1000000000000000000:ℚ) (1755783263540,1760141018584), powerIntervalFromScaled (749487706939615623/1000000000000000000:ℚ) (6570211658520,6574145217191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/5139494400:ℚ) (16638194588296,16676918890319), powerIntervalFromScaled (71330425903/51394944000:ℚ) (20500109446395,20567415602892)⟩,⟨powerIntervalFromScaled (404510574374178621/1000000000000000000:ℚ) (2675751672551,2680782885662), powerIntervalFromScaled (875637234824115623/1000000000000000000:ℚ) (8241158153411,8243430059985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19925782647894,19988609435756), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630)⟩,⟨powerIntervalFromScaled (154438347080366113/250000000000000000:ℚ) (4957890531583,4962849521080), powerIntervalFromScaled (147641121479715071/125000000000000000:ℚ) (12739715856370,12744118422405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332)⟩,⟨powerIntervalFromScaled (137500768332516113/250000000000000000:ℚ) (4186107480080,4191304947565), powerIntervalFromScaled (134984074888490071/125000000000000000:ℚ) (11182575766352,11184359435899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/51394944000:ℚ) (20500109446395,20567415602892), powerIntervalFromScaled (6484584173/4282912000:ℚ) (24803509136136,24906606411445)⟩,⟨powerIntervalFromScaled (168796517042891113/250000000000000000:ℚ) (5643319607506,5647921959612), powerIntervalFromScaled (154079550352402571/125000000000000000:ℚ) (13555752187808,13561638183686)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26653617290079,26773197986335)⟩,⟨powerIntervalFromScaled (981738806276794803/1000000000000000000:ℚ) (9735116308790,9735488707096), powerIntervalFromScaled (1304202007452796209/1000000000000000000:ℚ) (14715477131646,14723591247634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334)⟩,⟨powerIntervalFromScaled (881340779679994803/1000000000000000000:ℚ) (8319465059902,8321646415292), powerIntervalFromScaled (1184458696852696209/1000000000000000000:ℚ) (12791988697914,12796484097404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4282912000:ℚ) (24803509136136,24906606411445), powerIntervalFromScaled (6484584173/4111595520:ℚ) (27123087666071,27246946886053)⟩,⟨powerIntervalFromScaled (1032802290866594803/1000000000000000000:ℚ) (10480660273829,10481362396708), powerIntervalFromScaled (1351576897424596209/1000000000000000000:ℚ) (15499362381126,15509057241821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26653617290079,26773197986335), powerIntervalFromScaled (5234241551/3212184000:ℚ) (29133779443321,29276379055656)⟩,⟨powerIntervalFromScaled (567399918908779513/500000000000000000:ℚ) (12019393878723,12022548979042), powerIntervalFromScaled (370481087606410317/250000000000000000:ℚ) (17720428999266,17734901863051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887)⟩,⟨powerIntervalFromScaled (508060481214979513/500000000000000000:ℚ) (10235343349028,10235683096680), powerIntervalFromScaled (335586389012185317/250000000000000000:ℚ) (15345621392849,15355001665859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4111595520:ℚ) (27123087666071,27246946886053), powerIntervalFromScaled (84299594249/51394944000:ℚ) (29555760640657,29702376008370)⟩,⟨powerIntervalFromScaled (590873437708379513/500000000000000000:ℚ) (12749411174317,12753830935537), powerIntervalFromScaled (381131011424260317/250000000000000000:ℚ) (18466182896048,18482351991845)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (29133779443321,29276379055656), powerIntervalFromScaled (10676873539/6424368000:ℚ) (30418933122064,30573848902101)⟩,⟨powerIntervalFromScaled (668692530447861281/500000000000000000:ℚ) (15263206190278,15272418729107), powerIntervalFromScaled (764356034352147427/500000000000000000:ℚ) (18540015832016,18556355234647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250)⟩,⟨powerIntervalFromScaled (599551129855361281/500000000000000000:ℚ) (13022667688779,13027576390606), powerIntervalFromScaled (689352704859597427/500000000000000000:ℚ) (15953927229740,15964564903238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84299594249/51394944000:ℚ) (29555760640657,29702376008370), powerIntervalFromScaled (343682961169/205579776000:ℚ) (30814772985579,30973533192263)⟩,⟨powerIntervalFromScaled (689791590314661281/500000000000000000:ℚ) (15968703588860,15979372223687), powerIntervalFromScaled (784340248860247427/500000000000000000:ℚ) (19249250058505,19267246599217)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (30418933122064,30573848902101), powerIntervalFromScaled (1360657997/803046000:ℚ) (31734286339255,31902066913971)⟩,⟨powerIntervalFromScaled (1417820257034782697/1000000000000000000:ℚ) (16616513083508,16628558061446), powerIntervalFromScaled (161609814873588327/100000000000000000:ℚ) (20101376273931,20121413144369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250), powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174)⟩,⟨powerIntervalFromScaled (1269235220299682697/1000000000000000000:ℚ) (14145122491229,14152123813928), powerIntervalFromScaled (145532125505618327/100000000000000000:ℚ) (17259614325541,17273061378532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343682961169/205579776000:ℚ) (30814772985579,30973533192263), powerIntervalFromScaled (58361257557/34263296000:ℚ) (32102374156846,32273800286967)⟩,⟨powerIntervalFromScaled (1457404243386282697/1000000000000000000:ℚ) (17295558421287,17309084862045), powerIntervalFromScaled (165327148603548327/100000000000000000:ℚ) (20777415658076,20799108110035)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31734286339255,31902066913971), powerIntervalFromScaled (11093654413/6424368000:ℚ) (33079950217674,33261152199047)⟩,⟨powerIntervalFromScaled (7493013506274019/5000000000000000:ℚ) (18011256708478,18026385828333), powerIntervalFromScaled (1703898599383869573/1000000000000000000:ℚ) (21709281426413,21733307344947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123)⟩,⟨powerIntervalFromScaled (6696898906895519/5000000000000000:ℚ) (15296330420944,15305610299034), powerIntervalFromScaled (1532007424791469573/1000000000000000000:ℚ) (18598176138668,18614649993031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58361257557/34263296000:ℚ) (32102374156846,32273800286967), powerIntervalFromScaled (71330425903/41115955200:ℚ) (33418665873144,33603286326509)⟩,⟨powerIntervalFromScaled (7677057415069519/5000000000000000:ℚ) (18658314686136,18674927838963), powerIntervalFromScaled (1738112012130069573/1000000000000000000:ℚ) (22346217215725,22371871152009)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (33079950217674,33261152199047), powerIntervalFromScaled (22395699263/12848736000:ℚ) (33764182911479,33952306793439)⟩,⟨powerIntervalFromScaled (200847908547396023/125000000000000000:ℚ) (19933072923824,19952702643375), powerIntervalFromScaled (1722208637368165429/1000000000000000000:ℚ) (22049435405677,22074327485875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123), powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529)⟩,⟨powerIntervalFromScaled (179573157027796023/125000000000000000:ℚ) (16937358495670,16950098608630), powerIntervalFromScaled (1544630789577165429/1000000000000000000:ℚ) (18821493883972,18838486401671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/41115955200:ℚ) (33418665873144,33603286326509), powerIntervalFromScaled (239929614401/137053184000:ℚ) (34087602057231,34279020083772)⟩,⟨powerIntervalFromScaled (205081854240771023/125000000000000000:ℚ) (20547184638310,20568309682332), powerIntervalFromScaled (1754879966401465429/1000000000000000000:ℚ) (22660472900986,22686939695073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (22395699263/12848736000:ℚ) (33764182911479,33952306793439), powerIntervalFromScaled (226040897/128487360:ℚ) (34456034169897,34651222054473)⟩,⟨powerIntervalFromScaled (412036025077265771/250000000000000000:ℚ) (20683753481700,20705214659142), powerIntervalFromScaled (1765678386682026843/1000000000000000000:ℚ) (22863575430848,22890570895010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216)⟩,⟨powerIntervalFromScaled (368082902126665771/250000000000000000:ℚ) (17553827806194,17567927800625), powerIntervalFromScaled (1582327239356326843/1000000000000000000:ℚ) (19493307500369,19511883000410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239929614401/137053184000:ℚ) (34087602057231,34279020083772), powerIntervalFromScaled (45392089211/25697472000:ℚ) (34763748338490,34962098741212)⟩,⟨powerIntervalFromScaled (420121503721065771/250000000000000000:ℚ) (21276751086380,21299686645593), powerIntervalFromScaled (1796766055355926843/1000000000000000000:ℚ) (23451439423855,23479979548742)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (34456034169897,34651222054473), powerIntervalFromScaled (22812480137/12848736000:ℚ) (35155517411747,35357912371351)⟩,⟨powerIntervalFromScaled (1689587459817143383/1000000000000000000:ℚ) (21444570335367,21467927468121), powerIntervalFromScaled (226155292059809049/125000000000000000:ℚ) (23688672034442,23717841508420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141)⟩,⟨powerIntervalFromScaled (1508075613491443383/1000000000000000000:ℚ) (18177097390006,18192603745134), powerIntervalFromScaled (202503882769684049/125000000000000000:ℚ) (20172569680513,20192779386047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/25697472000:ℚ) (34763748338490,34962098741212), powerIntervalFromScaled (732758011549/411159552000:ℚ) (35447117013874,35652535485591)⟩,⟨powerIntervalFromScaled (1720358876676443383/1000000000000000000:ℚ) (22014996566291,22039800608583), powerIntervalFromScaled (229838080987809049/125000000000000000:ℚ) (24251839718046,24282516757975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (35155517411747,35357912371351), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35862645956015,36072392027535)⟩,⟨powerIntervalFromScaled (216389002753662153/125000000000000000:ℚ) (22215433704925,22240751212968), powerIntervalFromScaled (1852899031686414823/1000000000000000000:ℚ) (24524634960062,24556049010710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157)⟩,⟨powerIntervalFromScaled (192976969878174653/125000000000000000:ℚ) (18807050182610,18824009039189), powerIntervalFromScaled (1657740603548614823/1000000000000000000:ℚ) (20859161002103,20881055796732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (732758011549/411159552000:ℚ) (35447117013874,35652535485591), powerIntervalFromScaled (123207099287/68526592000:ℚ) (36137720291723,36350343409812)⟩,⟨powerIntervalFromScaled (220033997780249653/125000000000000000:ℚ) (22761818060098,22788548328645), powerIntervalFromScaled (1880694169914114823/1000000000000000000:ℚ) (25061569139743,25094446463019)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35862645956015,36072392027535), powerIntervalFromScaled (23229261011/12848736000:ℚ) (36577433023496,36794675202481)⟩,⟨powerIntervalFromScaled (221589561977294023/125000000000000000:ℚ) (22996256455115,23023598679531), powerIntervalFromScaled (1896647054504104101/1000000000000000000:ℚ) (25371376517988,25405105651238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413)⟩,⟨powerIntervalFromScaled (197443821045844023/125000000000000000:ℚ) (19443571866763,19462029026287), powerIntervalFromScaled (1695454248097304101/1000000000000000000:ℚ) (21552964714756,21576595141230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123207099287/68526592000:ℚ) (36137720291723,36350343409812), powerIntervalFromScaled (149145435979/82231910400:ℚ) (36835570293172,37055535514408)⟩,⟨powerIntervalFromScaled (225027991173644023/125000000000000000:ℚ) (23517115059133,23545829071225), powerIntervalFromScaled (1922733085696804101/1000000000000000000:ℚ) (25880525493336,25915666250651)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (36577433023496,36794675202481), powerIntervalFromScaled (2929706431/1606092000:ℚ) (37299891738392,37524775973327)⟩,⟨powerIntervalFromScaled (1814399622397741411/1000000000000000000:ℚ) (23786953947085,23816385148714), powerIntervalFromScaled (1940485022829931581/1000000000000000000:ℚ) (26228811444990,26264926104040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720)⟩,⟨powerIntervalFromScaled (1615278598746041411/1000000000000000000:ℚ) (20086550726263,20106551650288), powerIntervalFromScaled (1733170417769231581/1000000000000000000:ℚ) (22253866601625,22279282860676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149145435979/82231910400:ℚ) (36835570293172,37055535514408), powerIntervalFromScaled (188052941017/102789888000:ℚ) (37540679053536,37768124708994)⟩,⟨powerIntervalFromScaled (1840213349365341411/1000000000000000000:ℚ) (24280789433082,24311544479056), powerIntervalFromScaled (1964819896396631581/1000000000000000000:ℚ) (26708608906770,26746076029628)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (37299891738392,37524775973327), powerIntervalFromScaled (4729208377/2569747200:ℚ) (38030035129884,38262708316538)⟩,⟨powerIntervalFromScaled (1856160173996474201/1000000000000000000:ℚ) (24587443901730,24619028259906), powerIntervalFromScaled (992205794393070529/500000000000000000:ℚ) (27096856774831,27135427338432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879)⟩,⟨powerIntervalFromScaled (1650998440010174201/1000000000000000000:ℚ) (20735877511027,20757467320583), powerIntervalFromScaled (885443785210120529/500000000000000000:ℚ) (22961754851466,22989006800733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188052941017/102789888000:ℚ) (37540679053536,37768124708994), powerIntervalFromScaled (252898782747/137053184000:ℚ) (38253058523653,38488123813690)⟩,⟨powerIntervalFromScaled (1880238905510874201/1000000000000000000:ℚ) (25052745308817,25085598451066), powerIntervalFromScaled (1003476569250670529/500000000000000000:ℚ) (27545721715961,27585577915204)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (38030035129884,38262708316538), powerIntervalFromScaled (47500474207/25697472000:ℚ) (38397992625364,38634615668294)⟩,⟨powerIntervalFromScaled (382734483553859523/200000000000000000:ℚ) (25703320553318,25737968366340), powerIntervalFromScaled (497759598301622793/250000000000000000:ℚ) (27228575615620,27267522352082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564)⟩,⟨powerIntervalFromScaled (340476835700519523/200000000000000000:ℚ) (21681221415275,21705176221133), powerIntervalFromScaled (443594188108372793/250000000000000000:ℚ) (23027590235136,23055014510107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252898782747/137053184000:ℚ) (38253058523653,38488123813690), powerIntervalFromScaled (304775456131/164463820800:ℚ) (38611978486730,38850906064485)⟩,⟨powerIntervalFromScaled (387194951429239523/200000000000000000:ℚ) (26140184013084,26176050214607), powerIntervalFromScaled (503166858206397793/250000000000000000:ℚ) (27659874793249,27700059625174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (47500474207/25697472000:ℚ) (38397992625364,38634615668294), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38767876133648,39008486109514)⟩,⟨powerIntervalFromScaled (1934792702158895951/1000000000000000000:ℚ) (26116971954882,26152773154878), powerIntervalFromScaled (251610145657236717/125000000000000000:ℚ) (27664147335809,27704344480966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980)⟩,⟨powerIntervalFromScaled (1720408981066195951/1000000000000000000:ℚ) (22015929187995,22040735613386), powerIntervalFromScaled (224132490788061717/125000000000000000:ℚ) (23381112424246,23409466638442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304775456131/164463820800:ℚ) (38611978486730,38850906064485), powerIntervalFromScaled (382590466207/205579776000:ℚ) (38972720571198,39215545560500)⟩,⟨powerIntervalFromScaled (1956191288295495951/1000000000000000000:ℚ) (26538172433400,26575157702083), powerIntervalFromScaled (254198388794561717/125000000000000000:ℚ) (28079038102188,28120435415596)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38767876133648,39008486109514), powerIntervalFromScaled (47917255081/25697472000:ℚ) (39139687257331,39384321359648)⟩,⟨powerIntervalFromScaled (1955931911349019909/1000000000000000000:ℚ) (26533054374566,26570025197762), powerIntervalFromScaled (508686276920725219/250000000000000000:ℚ) (28102298144242,28143763003667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297)⟩,⟨powerIntervalFromScaled (1738431192586619909/1000000000000000000:ℚ) (22352186303547,22377855620924), powerIntervalFromScaled (452935567736950219/250000000000000000:ℚ) (23736297169916,23765593398337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (382590466207/205579776000:ℚ) (38972720571198,39215545560500), powerIntervalFromScaled (512282149667/274106368000:ℚ) (39335286247731,39582043879688)⟩,⟨powerIntervalFromScaled (1976416355104019909/1000000000000000000:ℚ) (26938204074402,26976322762203), powerIntervalFromScaled (513629339921725219/250000000000000000:ℚ) (28500379325286,28543004444741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (47917255081/25697472000:ℚ) (39139687257331,39384321359648), powerIntervalFromScaled (24062822759/12848736000:ℚ) (39513427593345,39762123132154)⟩,⟨powerIntervalFromScaled (61784059412285143/31250000000000000:ℚ) (26951558292038,26989714963993), powerIntervalFromScaled (411326013071692781/200000000000000000:ℚ) (28543018480211,28585768350879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674)⟩,⟨powerIntervalFromScaled (54889082710778893/31250000000000000:ℚ) (22689979895683,22716523334488), powerIntervalFromScaled (366084721502092781/200000000000000000:ℚ) (24093131363268,24123381637961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (512282149667/274106368000:ℚ) (39335286247731,39582043879688), powerIntervalFromScaled (45392089211/24185856000:ℚ) (39699676981967,39950402594665)⟩,⟨powerIntervalFromScaled (62395306257285143/31250000000000000:ℚ) (27340267676632,27379534106525), powerIntervalFromScaled (415091602321912781/200000000000000000:ℚ) (28923887050660,28967755272802)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (39513427593345,39762123132154), powerIntervalFromScaled (9666807191/5139494400:ℚ) (39889098733009,40141893134533)⟩,⟨powerIntervalFromScaled (1998266529232391811/1000000000000000000:ℚ) (27372474307227,27411833042770), powerIntervalFromScaled (2078535884975143821/1000000000000000000:ℚ) (28986298901470,29030351071668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296)⟩,⟨powerIntervalFromScaled (1774467179002891811/1000000000000000000:ℚ) (23029297225371,23056725972014), powerIntervalFromScaled (1849103759051443821/1000000000000000000:ℚ) (24451602020934,24482818330951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/24185856000:ℚ) (39699676981967,39950402594665), powerIntervalFromScaled (1549815617347/822319104000:ℚ) (40065894234541,40320623272745)⟩,⟨powerIntervalFromScaled (2016891468094591811/1000000000000000000:ℚ) (27744352097473,27784780563404), powerIntervalFromScaled (2096408898796343821/1000000000000000000:ℚ) (29349549981742,29394676575216)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (9666807191/5139494400:ℚ) (39889098733009,40141893134533), powerIntervalFromScaled (6067803299/3212184000:ℚ) (40266702262070,40523633068384)⟩,⟨powerIntervalFromScaled (2019461654663290937/1000000000000000000:ℚ) (27795793137330,27836370140499), powerIntervalFromScaled (131278900937717529/62500000000000000:ℚ) (29432130081350,29477501830593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409)⟩,⟨powerIntervalFromScaled (1792480626569390937/1000000000000000000:ℚ) (23370125677821,23398450875665), powerIntervalFromScaled (116736409406623779/62500000000000000:ℚ) (24811696282168,24843890573523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1549815617347/822319104000:ℚ) (40065894234541,40320623272745), powerIntervalFromScaled (6484584173/3426329600:ℚ) (40433939461126,40692707475984)⟩,⟨powerIntervalFromScaled (2037141204816490937/1000000000000000000:ℚ) (28150446308432,28192051075273), powerIntervalFromScaled (132335615985217529/62500000000000000:ℚ) (29777356934660,29823757140046)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (40266702262070,40523633068384), powerIntervalFromScaled (48750816829/25697472000:ℚ) (40646239760745,40907344629449)⟩,⟨powerIntervalFromScaled (255084392288241371/125000000000000000:ℚ) (28221505613924,28263317077910), powerIntervalFromScaled (2122409505659361673/1000000000000000000:ℚ) (29880502805927,29927211404879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361)⟩,⟨powerIntervalFromScaled (226311353546016371/125000000000000000:ℚ) (23712452759626,23741685508970), powerIntervalFromScaled (1886459808650561673/1000000000000000000:ℚ) (25173401406052,25206585581682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3426329600:ℚ) (40433939461126,40692707475984), powerIntervalFromScaled (1562784785693/822319104000:ℚ) (40803814112472,41066656761217)⟩,⟨powerIntervalFromScaled (257174857276441371/125000000000000000:ℚ) (28558539392533,28601334696040), powerIntervalFromScaled (2138340718836161673/1000000000000000000:ℚ) (30207296835664,30254985865412)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (40646239760745,40907344629449), powerIntervalFromScaled (24479603633/12848736000:ℚ) (41027712803767,41293029507652)⟩,⟨powerIntervalFromScaled (2061906842573302219/1000000000000000000:ℚ) (28649602680183,28692664787268), powerIntervalFromScaled (1072188504435016451/500000000000000000:ℚ) (30331407971287,30379470681680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637)⟩,⟨powerIntervalFromScaled (1828497625006302219/1000000000000000000:ℚ) (24056266096001,24086417454067), powerIntervalFromScaled (952567681034266451/500000000000000000:ℚ) (25536704768792,25570890688517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1562784785693/822319104000:ℚ) (40803814112472,41066656761217), powerIntervalFromScaled (784634684933/411159552000:ℚ) (41175519634437,41442472680099)⟩,⟨powerIntervalFromScaled (2077664277746002219/1000000000000000000:ℚ) (28968620541798,29012620588570), powerIntervalFromScaled (1079660663057366451/500000000000000000:ℚ) (30639358718661,30688351757024)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (41027712803767,41293029507652), powerIntervalFromScaled (49167597703/25697472000:ℚ) (41411122960425,41680689387151)⟩,⟨powerIntervalFromScaled (2083156631441481761/1000000000000000000:ℚ) (29080075388186,29124404309689), powerIntervalFromScaled (2166364778243549447/1000000000000000000:ℚ) (30784836580939,30834270655493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637), powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894)⟩,⟨powerIntervalFromScaled (1846500858743581761/1000000000000000000:ℚ) (24401553428108,24432634409028), powerIntervalFromScaled (1923809041117849447/1000000000000000000:ℚ) (25901593861123,25936793341612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784634684933/411159552000:ℚ) (41175519634437,41442472680099), powerIntervalFromScaled (525251318013/274106368000:ℚ) (41549057468031,41820156779143)⟩,⟨powerIntervalFromScaled (2097937314508481761/1000000000000000000:ℚ) (29380679054794,29425898022233), powerIntervalFromScaled (2180311517442749447/1000000000000000000:ℚ) (31073531722844,31123843925815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (41411122960425,41680689387151), powerIntervalFromScaled (2468799407/1284873600:ℚ) (41796471794609,42070325946377)⟩,⟨powerIntervalFromScaled (210442437041991549/100000000000000000:ℚ) (29512914896311,29558526792536), powerIntervalFromScaled (1094186334517844107/500000000000000000:ℚ) (31240779743238,31291602425589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999)⟩,⟨powerIntervalFromScaled (186450037346201549/100000000000000000:ℚ) (24748302610468,24780324185278), powerIntervalFromScaled (971240338948944107/500000000000000000:ℚ) (26268056285772,26304281100512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (525251318013/274106368000:ℚ) (41549057468031,41820156779143), powerIntervalFromScaled (395559634553/205579776000:ℚ) (41924429049448,42199710599756)⟩,⟨powerIntervalFromScaled (211821782118051549/100000000000000000:ℚ) (29794704334275,29841156370548), powerIntervalFromScaled (1100655567186794107/500000000000000000:ℚ) (31509805090351,31561451585602)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (41796471794609,42070325946377), powerIntervalFromScaled (49584378577/25697472000:ℚ) (42183760864847,42461940858080)⟩,⟨powerIntervalFromScaled (2125709926524117269/1000000000000000000:ℚ) (29948112466747,29995023486927), powerIntervalFromScaled (2210400538120265943/1000000000000000000:ℚ) (31699228668959,31751457193581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062)⟩,⟨powerIntervalFromScaled (1882496014637317269/1000000000000000000:ℚ) (25096501608484,25129474705112), powerIntervalFromScaled (1961150106218465943/1000000000000000000:ℚ) (26636079755034,26673341634292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (395559634553/205579776000:ℚ) (41924429049448,42199710599756), powerIntervalFromScaled (317744624477/164463820800:ℚ) (42301635810100,42581135678280)⟩,⟨powerIntervalFromScaled (2138505652008017269/1000000000000000000:ℚ) (30210685884903,30258385108909), powerIntervalFromScaled (2222320020140265943/1000000000000000000:ℚ) (31948168164049,32001164050872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (42183760864847,42461940858080), powerIntervalFromScaled (24896384507/12848736000:ℚ) (42572991724348,42855535789373)⟩,⟨powerIntervalFromScaled (2147013168246778687/1000000000000000000:ℚ) (30385659463043,30433885745290), powerIntervalFromScaled (2232448243959595739/1000000000000000000:ℚ) (32160174668928,32213826261063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062), powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476)⟩,⟨powerIntervalFromScaled (1900487629309978687/1000000000000000000:ℚ) (25446138496013,25480073999276), powerIntervalFromScaled (1979817161569895739/1000000000000000000:ℚ) (27005652088423,27043962719223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317744624477/164463820800:ℚ) (42301635810100,42581135678280), powerIntervalFromScaled (265867951093/137053184000:ℚ) (42680679176659,42964433546030)⟩,⟨powerIntervalFromScaled (2158800662772078687/1000000000000000000:ℚ) (30628613311022,30677573812352), powerIntervalFromScaled (2243338019625295739/1000000000000000000:ℚ) (32388610385375,32442970734622)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (42572991724348,42855535789373), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42964165921044,43251112401771)⟩,⟨powerIntervalFromScaled (2168333965531170353/1000000000000000000:ℚ) (30825547347767,30875105019027), powerIntervalFromScaled (1127257823287165417/500000000000000000:ℚ) (32623609151705,32678701027294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943)⟩,⟨powerIntervalFromScaled (1918475066057470353/1000000000000000000:ℚ) (25797201453038,25832110204632), powerIntervalFromScaled (999240840545765417/500000000000000000:ℚ) (27376761210361,27416132236452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265867951093/137053184000:ℚ) (42680679176659,42964433546030), powerIntervalFromScaled (1601692290731/822319104000:ℚ) (43061560571085,43349605729325)⟩,⟨powerIntervalFromScaled (2179102710762270353/1000000000000000000:ℚ) (31048476314524,31098712153432), powerIntervalFromScaled (1132182489664865417/500000000000000000:ℚ) (32831121292205,32886861146235)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42964165921044,43251112401771), powerIntervalFromScaled (784524217/401523000:ℚ) (43357284997628,43648672351237)⟩,⟨powerIntervalFromScaled (2189672189745458111/1000000000000000000:ℚ) (31267767680257,31318672856253), powerIntervalFromScaled (1138301303758188249/500000000000000000:ℚ) (33089523621399,33146072987009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517)⟩,⟨powerIntervalFromScaled (1936458174967758111/1000000000000000000:ℚ) (26149678763415,26185571561916), powerIntervalFromScaled (1008571751772188249/500000000000000000:ℚ) (27749395148008,27789838169838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1601692290731/822319104000:ℚ) (43061560571085,43349605729325), powerIntervalFromScaled (201022109363/102789888000:ℚ) (43444281410666,43736653749532)⟩,⟨powerIntervalFromScaled (2199411654749558111/1000000000000000000:ℚ) (31470264692775,31521789900144), powerIntervalFromScaled (1142700373672938249/500000000000000000:ℚ) (33275690516862,33332824889485)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (43357284997628,43648672351237), powerIntervalFromScaled (2016717613/1027898880:ℚ) (43752350491592,44048217288220)⟩,⟨powerIntervalFromScaled (2211027713656393717/1000000000000000000:ℚ) (31712312114407,31764580899599), powerIntervalFromScaled (574677247460194103/250000000000000000:ℚ) (33557909675504,33615933728262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517), powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634)⟩,⟨powerIntervalFromScaled (1954436807612293717/1000000000000000000:ℚ) (26503558812681,26540446413540), powerIntervalFromScaled (508950617320544103/250000000000000000:ℚ) (28123542029107,28165068603802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201022109363/102789888000:ℚ) (43444281410666,43736653749532), powerIntervalFromScaled (538220486359/274106368000:ℚ) (43828843108047,44125579123096)⟩,⟨powerIntervalFromScaled (2219727354960193717/1000000000000000000:ℚ) (31893968336601,31946796913914), powerIntervalFromScaled (576611293332094103/250000000000000000:ℚ) (33722307784119,33780851660544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (43752350491592,44048217288220), powerIntervalFromScaled (25313165381/12848736000:ℚ) (44149363935271,44449748857701)⟩,⟨powerIntervalFromScaled (111620020570240491/50000000000000000:ℚ) (32159172396554,32212820884090), powerIntervalFromScaled (2320834658078850117/1000000000000000000:ℚ) (34028759002824,34088274930353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143)⟩,⟨powerIntervalFromScaled (98620540851060491/50000000000000000:ℚ) (26858830085953,26896723201497), powerIntervalFromScaled (2054458420223050117/1000000000000000000:ℚ) (28499190079909,28541811721245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (538220486359/274106368000:ℚ) (43828843108047,44125579123096), powerIntervalFromScaled (6484584173/3289276416:ℚ) (44215247071269,44516383361578)⟩,⟨powerIntervalFromScaled (112002483652515491/50000000000000000:ℚ) (32319577228346,32373723147654), powerIntervalFromScaled (2327498108466550117/1000000000000000000:ℚ) (34170962909295,34230931246078)⟩⟩])

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (44149363935271,44449748857701), powerIntervalFromScaled (50834721199/25697472000:ℚ) (44548326855876,44853268699228)⟩,⟨powerIntervalFromScaled (56344753962023139/25000000000000000:ℚ) (32608340363417,32663384635090), powerIntervalFromScaled (2342979478212034767/1000000000000000000:ℚ) (34502063381465,34563088361818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344)⟩,⟨powerIntervalFromScaled (49759501441425639/25000000000000000:ℚ) (27215481165858,27254390465286), powerIntervalFromScaled (2073111199823634767/1000000000000000000:ℚ) (28876327623180,28920055801567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3289276416:ℚ) (44215247071269,44516383361578), powerIntervalFromScaled (1627630627423/822319104000:ℚ) (44603494703799,44909067971692)⟩,⟨powerIntervalFromScaled (56509461802018139/25000000000000000:ℚ) (32747081439972,32802558643866), powerIntervalFromScaled (2348559405458434767/1000000000000000000:ℚ) (34621645796412,34683053521409)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (44548326855876,44853268699228), powerIntervalFromScaled (20375566567/10278988800:ℚ) (44748539845888,45055774732892)⟩,⟨powerIntervalFromScaled (1142231955493916257/500000000000000000:ℚ) (33255851722288,33312923682772), powerIntervalFromScaled (1172421473119913441/500000000000000000:ℚ) (34541984648039,34603137337586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062)⟩,⟨powerIntervalFromScaled (1008805732339116257/500000000000000000:ℚ) (27758759477887,27799229531726), powerIntervalFromScaled (1036610134678413441/500000000000000000:ℚ) (28878537435077,28922272118007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1627630627423/822319104000:ℚ) (44603494703799,44909067971692), powerIntervalFromScaled (3261745839019/1644638208000:ℚ) (44798310333396,45106115885642)⟩,⟨powerIntervalFromScaled (1144990347890066257/500000000000000000:ℚ) (33372730403787,33430170304187), powerIntervalFromScaled (1174938530757413441/500000000000000000:ℚ) (34649903111040,34711401365004)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (20375566567/10278988800:ℚ) (44748539845888,45055774732892), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44949240775535,45258778446959)⟩,⟨powerIntervalFromScaled (573804532675558271/250000000000000000:ℚ) (33483809272680,33541599397975), powerIntervalFromScaled (18847057350074469/8000000000000000:ℚ) (34778774643785,34840686185968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062), powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019)⟩,⟨powerIntervalFromScaled (506659078871283271/250000000000000000:ℚ) (27939547963390,27980540783620), powerIntervalFromScaled (16659996033322469/8000000000000000:ℚ) (29066733439816,29111022960386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3261745839019/1644638208000:ℚ) (44798310333396,45106115885642), powerIntervalFromScaled (136176267633/68526592000:ℚ) (44993587404565,45303634455338)⟩,⟨powerIntervalFromScaled (575048794863258271/250000000000000000:ℚ) (33589472526722,33647596291363), powerIntervalFromScaled (18882942156777669/8000000000000000:ℚ) (34875134569961,34937355583145)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44949240775535,45258778446959), powerIntervalFromScaled (102294613709/51394944000:ℚ) (45150429834294,45462280044862)⟩,⟨powerIntervalFromScaled (2305976570441495883/1000000000000000000:ℚ) (33712342576419,33770854910329), powerIntervalFromScaled (2366926076704075177/1000000000000000000:ℚ) (35016170344080,35078844996760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738)⟩,⟨powerIntervalFromScaled (2035659918738295883/1000000000000000000:ℚ) (28120677695194,28162195947419), powerIntervalFromScaled (2091777832391675177/1000000000000000000:ℚ) (29255292555862,29300139733507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136176267633/68526592000:ℚ) (44993587404565,45303634455338), powerIntervalFromScaled (654943001473/328927641600:ℚ) (45189326091467,45501623867771)⟩,⟨powerIntervalFromScaled (2310411233344495883/1000000000000000000:ℚ) (33806686006436,33865497131059), powerIntervalFromScaled (2370860458994975177/1000000000000000000:ℚ) (35100864178088,35163811638242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (102294613709/51394944000:ℚ) (45150429834294,45462280044862), powerIntervalFromScaled (51251502073/25697472000:ℚ) (45352107211330,45666279729704)⟩,⟨powerIntervalFromScaled (1158369607529765417/500000000000000000:ℚ) (33941450643286,34000689228175), powerIntervalFromScaled (297246831740353221/125000000000000000:ℚ) (35254170755543,35317612775366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462)⟩,⟨powerIntervalFromScaled (1022341128348365417/500000000000000000:ℚ) (28302147278049,28344193622463), powerIntervalFromScaled (262631904387328221/125000000000000000:ℚ) (29444213361612,29489621010355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (654943001473/328927641600:ℚ) (45189326091467,45501623867771), powerIntervalFromScaled (1640599795769/822319104000:ℚ) (45385526567985,45700084309636)⟩,⟨powerIntervalFromScaled (1160314420388415417/500000000000000000:ℚ) (34024369631373,34083871608017), powerIntervalFromScaled (297669388989503221/125000000000000000:ℚ) (35327090708243,35390768299523)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (45352107211330,45666279729704), powerIntervalFromScaled (102711394583/51394944000:ℚ) (45554273095496,45870777704255)⟩,⟨powerIntervalFromScaled (1163753024744893509/500000000000000000:ℚ) (34171132488260,34231101365051), powerIntervalFromScaled (2389027884348126619/1000000000000000000:ℚ) (35492774889930,35556988532321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157)⟩,⟨powerIntervalFromScaled (1026851655851943509/500000000000000000:ℚ) (28483955322349,28526532413738), powerIntervalFromScaled (2110331693438326619/1000000000000000000:ℚ) (29633494441054,29679465369508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1640599795769/822319104000:ℚ) (45385526567985,45700084309636), powerIntervalFromScaled (1095894725237/548212736000:ℚ) (45582189007723,45899015967330)⟩,⟨powerIntervalFromScaled (1165423992577643509/500000000000000000:ℚ) (34242522195169,34302718512169), powerIntervalFromScaled (2391851710655626619/1000000000000000000:ℚ) (35553812938378,35618224341344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (102711394583/51394944000:ℚ) (45554273095496,45870777704255), powerIntervalFromScaled (5145989251/2569747200:ℚ) (45756927675334,46075774170958)⟩,⟨powerIntervalFromScaled (1169138529372175261/500000000000000000:ℚ) (34401387131463,34462090339631), powerIntervalFromScaled (480017150399334527/200000000000000000:ℚ) (35731981764100,35796971283261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513)⟩,⟨powerIntervalFromScaled (1031361533093325261/500000000000000000:ℚ) (28666100444072,28709210931816), powerIntervalFromScaled (423921437730434527/200000000000000000:ℚ) (29823134383726,29869671395091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1095894725237/548212736000:ℚ) (45582189007723,45899015967330), powerIntervalFromScaled (823542189971/411159552000:ℚ) (45779313584006,46098419026959)⟩,⟨powerIntervalFromScaled (1170534324983525261/500000000000000000:ℚ) (34461142496594,34522036638577), powerIntervalFromScaled (480470047519354527/200000000000000000:ℚ) (35781029651549,35846178543157)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (45756927675334,46075774170958), powerIntervalFromScaled (103128175457/51394944000:ℚ) (45960071139078,46281269331926)⟩,⟨powerIntervalFromScaled (1174526113956740297/500000000000000000:ℚ) (34632213598105,34693655175682), powerIntervalFromScaled (482229648193571943/200000000000000000:ℚ) (35971790399946,36037560048850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944)⟩,⟨powerIntervalFromScaled (1035870751327640297/500000000000000000:ℚ) (28848581264736,28892227792808), powerIntervalFromScaled (425776340413931943/200000000000000000:ℚ) (30013131784652,30060237676716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (823542189971/411159552000:ℚ) (45779313584006,46098419026959), powerIntervalFromScaled (3300653344057/1644638208000:ℚ) (45976900469883,46298293674334)⟩,⟨powerIntervalFromScaled (1175645409390340297/500000000000000000:ℚ) (34680229339506,34741824787391), powerIntervalFromScaled (482570135041731943/200000000000000000:ℚ) (36008739635845,36074629689451)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (45960071139078,46281269331926), powerIntervalFromScaled (51668282947/25697472000:ℚ) (46163703674651,46487263388946)⟩,⟨powerIntervalFromScaled (9218091961580739/3906250000000000:ℚ) (34863610918432,34925794901996), powerIntervalFromScaled (2422215335443395369/1000000000000000000:ℚ) (36212199824347,36278753854738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590)⟩,⟨powerIntervalFromScaled (65023706365692787/31250000000000000:ℚ) (29031396411340,29075581618305), powerIntervalFromScaled (2138155215107795369/1000000000000000000:ℚ) (30203485244296,30251162809431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3300653344057/1644638208000:ℚ) (45976900469883,46298293674334), powerIntervalFromScaled (6484584173/3224780800:ℚ) (46174949838129,46498640094972)⟩,⟨powerIntervalFromScaled (73797327351411537/31250000000000000:ℚ) (34899781532793,34962081763789), powerIntervalFromScaled (2423353006045995369/1000000000000000000:ℚ) (36236941684343,36303576569696)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (46163703674651,46487263388946), powerIntervalFromScaled (103544956331/51394944000:ℚ) (46367825469670,46693756543479)⟩,⟨powerIntervalFromScaled (148163436671396309/62500000000000000:ℚ) (35095578127671,35158508552350), powerIntervalFromScaled (2433287019686283797/1000000000000000000:ℚ) (36453209069110,36520551731497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318)⟩,⟨powerIntervalFromScaled (130610897000102559/62500000000000000:ℚ) (29214544516312,29259271035328), powerIntervalFromScaled (2147427709270183797/1000000000000000000:ℚ) (30394193368502,30442445393667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3224780800:ℚ) (46174949838129,46498640094972), powerIntervalFromScaled (3313622512403/1644638208000:ℚ) (46373461861241,46699458474102)⟩,⟨powerIntervalFromScaled (148233725193133809/62500000000000000:ℚ) (35119797890342,35182806377948), powerIntervalFromScaled (2433857212748583797/1000000000000000000:ℚ) (36465634595066,36533017978304)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (46367825469670,46693756543479), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1190701273483387231/500000000000000000:ℚ) (35328114265975,35391795165444), powerIntervalFromScaled (2444363278040600351/1000000000000000000:ℚ) (36694817170930,36762952714585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1049394365154437231/500000000000000000:ℚ) (29398024217456,29443294676277), powerIntervalFromScaled (2156699166146700351/1000000000000000000:ℚ) (30585254768449,30634084035189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3313622512403/1644638208000:ℚ) (46373461861241,46699458474102), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1190983093061937231/500000000000000000:ℚ) (35340277230967,35403997444970), powerIntervalFromScaled (2444363278040600351/1000000000000000000:ℚ) (36694817170930,36762952714585)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T1Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T1Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6484584173/25697472000:ℚ) (483483666579,490187113237)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (720124294074,728787751447), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1522408734047,1535490146334)⟩,⟨powerIntervalFromScaled (93389198631940771/250000000000000000:ℚ) (2382789619706,2387664457831), powerIntervalFromScaled (327347374543397427/500000000000000000:ℚ) (5395582484101,5400328227489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (453829364134,460254057987), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800)⟩,⟨powerIntervalFromScaled (103813856020290771/250000000000000000:ℚ) (2779905732806,2784981244831), powerIntervalFromScaled (340662121040397427/500000000000000000:ℚ) (5718204797990,5722760726049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/25697472000:ℚ) (483483666579,490187113237), powerIntervalFromScaled (6484584173/17131648000:ℚ) (1179729873542,1191246800007)⟩,⟨powerIntervalFromScaled (101995282290115771/250000000000000000:ℚ) (2709256698422,2714302781875), powerIntervalFromScaled (339179405918147427/500000000000000000:ℚ) (5681988168836,5686566724415)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1522408734047,1535490146334), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2047617691157,2062431627950)⟩,⟨powerIntervalFromScaled (259287473007329513/500000000000000000:ℚ) (3842275358088,3847515768923), powerIntervalFromScaled (164356392863835317/250000000000000000:ℚ) (5428395985502,5433123651227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1107371552276,1118503850800), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878)⟩,⟨powerIntervalFromScaled (284026221210929513/500000000000000000:ℚ) (4387701054993,4392854405198), powerIntervalFromScaled (174732322408110317/250000000000000000:ℚ) (5934692080153,5939106009146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/17131648000:ℚ) (1179729873542,1191246800007), powerIntervalFromScaled (45392089211/102789888000:ℚ) (1656019758187,1669610688438)⟩,⟨powerIntervalFromScaled (278928519982929513/500000000000000000:ℚ) (4273463100086,4278643110455), powerIntervalFromScaled (172923364376460317/250000000000000000:ℚ) (5845408759727,5849882638148)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2047617691157,2062431627950), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2342284434973,2357788835011)⟩,⟨powerIntervalFromScaled (572052493751894803/1000000000000000000:ℚ) (4432778313577,4437919971885), powerIntervalFromScaled (642483422974942527/1000000000000000000:ℚ) (5249617329142,5254440019544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1554448362589,1567656663878), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509)⟩,⟨powerIntervalFromScaled (625496221602094803/1000000000000000000:ℚ) (5048665578298,5053584711115), powerIntervalFromScaled (691800355831742527/1000000000000000000:ℚ) (5846724693440,5851197702303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/102789888000:ℚ) (1656019758187,1669610688438), powerIntervalFromScaled (6484584173/13705318400:ℚ) (1927456589296,1941934938736)⟩,⟨powerIntervalFromScaled (613637883379394803/1000000000000000000:ℚ) (4909852011371,4914831138053), powerIntervalFromScaled (681643216271942527/1000000000000000000:ℚ) (5722104706252,5726658178199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2342284434973,2357788835011), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401)⟩,⟨powerIntervalFromScaled (288995816121597831/500000000000000000:ℚ) (4499973233470,4505096252907), powerIntervalFromScaled (648033765321996209/1000000000000000000:ℚ) (5315806427171,5320594932060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1809236710118,1823351556509), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (317724620855247831/500000000000000000:ℚ) (5166107664950,5170971788948), powerIntervalFromScaled (701338537807496209/1000000000000000000:ℚ) (5964513924486,5968907402001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/13705318400:ℚ) (1927456589296,1941934938736), powerIntervalFromScaled (6484584173/12848736000:ℚ) (2221507569873,2236750691062)⟩,⟨powerIntervalFromScaled (310895312188547831/500000000000000000:ℚ) (5005157665365,5010096193917), powerIntervalFromScaled (689516549889696209/1000000000000000000:ℚ) (5818630926284,5823122407519)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401), powerIntervalFromScaled (19813615343/34263296000:ℚ) (2997064548058,3013524666224)⟩,⟨powerIntervalFromScaled (144800664227416113/250000000000000000:ℚ) (4513713512703,4518832544070), powerIntervalFromScaled (12977602143187247/20000000000000000:ℚ) (5325922066767,5330705243343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023)⟩,⟨powerIntervalFromScaled (160179874732441113/250000000000000000:ℚ) (5228636641285,5233469920472), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/12848736000:ℚ) (2221507569873,2236750691062), powerIntervalFromScaled (6484584173/12092928000:ℚ) (2538466653288,2554335598674)⟩,⟨powerIntervalFromScaled (156280390916166113/250000000000000000:ℚ) (5044261307456,5049182428057), powerIntervalFromScaled (13851952527447247/20000000000000000:ℚ) (5856542136265,5861008644537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (2997064548058,3013524666224), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3357670622468,3374368150085)⟩,⟨powerIntervalFromScaled (575692012344518721/1000000000000000000:ℚ) (4473917935541,4479048353173), powerIntervalFromScaled (161257434074112687/250000000000000000:ℚ) (5279950418318,5284757588842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2382770684457,2398356246023), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133)⟩,⟨powerIntervalFromScaled (641311372939718721/1000000000000000000:ℚ) (5235673647411,5240503388417), powerIntervalFromScaled (176614780664137687/250000000000000000:ℚ) (6028052265569,6032401462469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/12092928000:ℚ) (2538466653288,2554335598674), powerIntervalFromScaled (19453752519/34263296000:ℚ) (2878613427365,2894953580396)⟩,⟨powerIntervalFromScaled (623633469313418721/1000000000000000000:ℚ) (5026779999185,5031708955586), powerIntervalFromScaled (172722381443362687/250000000000000000:ℚ) (5835515220619,5839995623098)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3357670622468,3374368150085), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3740731802220,3757488658212)⟩,⟨powerIntervalFromScaled (113493723314598619/200000000000000000:ℚ) (4381133910857,4386288909516), powerIntervalFromScaled (636492828586496449/1000000000000000000:ℚ) (5178470569724,5183328680325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2702054674512,2718174544133), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635)⟩,⟨powerIntervalFromScaled (127446383206138619/200000000000000000:ℚ) (5187231807906,5192085631527), powerIntervalFromScaled (702054423382096449/1000000000000000000:ℚ) (5973384232751,5977771586094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19453752519/34263296000:ℚ) (2878613427365,2894953580396), powerIntervalFromScaled (123207099287/205579776000:ℚ) (3242214604367,3258856252647)⟩,⟨powerIntervalFromScaled (123466371425898619/200000000000000000:ℚ) (4952963442556,4957924528051), powerIntervalFromScaled (684398548096796449/1000000000000000000:ℚ) (5755827184406,5760359260776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3740731802220,3757488658212), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4146469782852,4163095080561)⟩,⟨powerIntervalFromScaled (554543964362140109/1000000000000000000:ℚ) (4236544514791,4241732216374), powerIntervalFromScaled (77910322681590071/125000000000000000:ℚ) (5022660735654,5027591525874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3043354499851,3059855663635), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566)⟩,⟨powerIntervalFromScaled (628490928061640109/1000000000000000000:ℚ) (5083912954497,5088815982337), powerIntervalFromScaled (86627538961202571/125000000000000000:ℚ) (5861749099431,5866212150414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123207099287/205579776000:ℚ) (3242214604367,3258856252647), powerIntervalFromScaled (6484584173/10278988800:ℚ) (3629525283501,3646284142119)⟩,⟨powerIntervalFromScaled (606225058206340109/1000000000000000000:ℚ) (4823696219878,4828709780666), powerIntervalFromScaled (84141787654752571/125000000000000000:ℚ) (5618357331106,5622974844686)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4146469782852,4163095080561), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5026821864120,5042562063836)⟩,⟨powerIntervalFromScaled (491814909160978621/1000000000000000000:ℚ) (3556901742202,3562144633990), powerIntervalFromScaled (62577406643143903/100000000000000000:ℚ) (5051932545986,5056850200783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3406909613259,3423625443566), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357)⟩,⟨powerIntervalFromScaled (574242317208878621/1000000000000000000:ℚ) (4457516903143,4462651866941), powerIntervalFromScaled (69973008339073903/100000000000000000:ℚ) (5944599162306,5949006320752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/10278988800:ℚ) (3629525283501,3646284142119), powerIntervalFromScaled (71330425903/102789888000:ℚ) (4476243809659,4492628307080)⟩,⟨powerIntervalFromScaled (546808284836578621/1000000000000000000:ℚ) (4150735693597,4155939494095), powerIntervalFromScaled (67746851636653903/100000000000000000:ℚ) (5671129129576,5675714405731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5026821864120,5042562063836), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489)⟩,⟨powerIntervalFromScaled (109492709689319511/250000000000000000:ℚ) (3004149489199,3009301753487), powerIntervalFromScaled (571593488122915623/1000000000000000000:ℚ) (4427598368790,4432741403978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4201694953260,4218287983357), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201)⟩,⟨powerIntervalFromScaled (132255151296519511/250000000000000000:ℚ) (3955527091380,3960758015866), powerIntervalFromScaled (654106179208915623/1000000000000000000:ℚ) (5388518415382,5393268013399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/102789888000:ℚ) (4476243809659,4492628307080), powerIntervalFromScaled (6484584173/8565824000:ℚ) (5420615060318,5435724504365)⟩,⟨powerIntervalFromScaled (123956899592419511/250000000000000000:ℚ) (3599252318047,3604496842355), powerIntervalFromScaled (626651293569015623/1000000000000000000:ℚ) (5062251544456,5067164511048)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263827746203062769/500000000000000000:ℚ) (3940668049093,3945900484418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5088143521887,5103794436201), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (309437823905762769/500000000000000000:ℚ) (4971015603342,4975968975380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/8565824000:ℚ) (5420615060318,5435724504365), powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514)⟩,⟨powerIntervalFromScaled (26396600943173787/500000000000000000:ℚ) (137809858522,138653756455), powerIntervalFromScaled (292814246984212769/500000000000000000:ℚ) (4586840246877,4591937055456)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17264525844400,17307628045111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6030728045111/10000000000000:ℚ) (4787204240454,4792231727537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (136785808547/312500000000:ℚ) (3001589541176,3006741067416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/6424368000:ℚ) (10206416119219,10207368364514), powerIntervalFromScaled (6484584173/5139494400:ℚ) (16638194588296,16676918890319)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5400018890319/10000000000000:ℚ) (4075691865147,4080907674992)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17264525844400,17307628045111), powerIntervalFromScaled (12041662493/8565824000:ℚ) (21083314885994,21155245432846)⟩,⟨powerIntervalFromScaled (467143699984578621/1000000000000000000:ℚ) (3300005393956,3305222661807), powerIntervalFromScaled (934420217819515623/1000000000000000000:ℚ) (9059227969020,9060503439967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15622190730967,15654045873504), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047)⟩,⟨powerIntervalFromScaled (302910188641278621/1000000000000000000:ℚ) (1755783263540,1760141018584), powerIntervalFromScaled (749487706939615623/1000000000000000000:ℚ) (6570211658520,6574145217191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/5139494400:ℚ) (16638194588296,16676918890319), powerIntervalFromScaled (71330425903/51394944000:ℚ) (20500109446395,20567415602892)⟩,⟨powerIntervalFromScaled (404510574374178621/1000000000000000000:ℚ) (2675751672551,2680782885662), powerIntervalFromScaled (875637234824115623/1000000000000000000:ℚ) (8241158153411,8243430059985)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (21083314885994,21155245432846), powerIntervalFromScaled (75400312139/51394944000:ℚ) (23148961624186,23237855266009)⟩,⟨powerIntervalFromScaled (159233794198718619/200000000000000000:ℚ) (7174673870265,7178069075009), powerIntervalFromScaled (133220161034452571/125000000000000000:ℚ) (10970657123938,10972107436119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19248279497980,19305920324047), powerIntervalFromScaled (72457755163/51394944000:ℚ) (21216327281342,21289322992248)⟩,⟨powerIntervalFromScaled (122533086438438619/200000000000000000:ℚ) (4898522441765,4903506220350), powerIntervalFromScaled (108863507612440071/125000000000000000:ℚ) (8176405210408,8178751195380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/51394944000:ℚ) (20500109446395,20567415602892), powerIntervalFromScaled (149145435979/102789888000:ℚ) (22596151067097,22680418572969)⟩,⟨powerIntervalFromScaled (147569685406738619/200000000000000000:ℚ) (6422116591904,6426170240387), powerIntervalFromScaled (126252202371452571/125000000000000000:ℚ) (10146041963926,10146251873667)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (23148961624186,23237855266009), powerIntervalFromScaled (1963766233/1284873600:ℚ) (25319921040053,25427557251698)⟩,⟨powerIntervalFromScaled (235017821487666113/250000000000000000:ℚ) (9139142297857,9140314633461), powerIntervalFromScaled (308027979068012687/250000000000000000:ℚ) (13547363224811,13553233606108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (21216327281342,21289322992248), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332)⟩,⟨powerIntervalFromScaled (186701962916566113/250000000000000000:ℚ) (6536020182687,6539981893031), powerIntervalFromScaled (256813257133862687/250000000000000000:ℚ) (10398850945640,10399431300535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149145435979/102789888000:ℚ) (22596151067097,22680418572969), powerIntervalFromScaled (6484584173/4282912000:ℚ) (24803509136136,24906606411445)⟩,⟨powerIntervalFromScaled (221197557560441113/250000000000000000:ℚ) (8366936855353,8369062804754), powerIntervalFromScaled (295004208061687687/250000000000000000:ℚ) (12722271455654,12726643109641)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (25319921040053,25427557251698), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27597015543045,27725231889757)⟩,⟨powerIntervalFromScaled (1084443481258294803/1000000000000000000:ℚ) (11251490791522,11253384109525), powerIntervalFromScaled (1399405397794996209/1000000000000000000:ℚ) (16303525220115,16314900622514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23288894024270,23378968374332), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334)⟩,⟨powerIntervalFromScaled (881340779679994803/1000000000000000000:ℚ) (8319465059902,8321646415292), powerIntervalFromScaled (1184458696852696209/1000000000000000000:ℚ) (12791988697914,12796484097404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4282912000:ℚ) (24803509136136,24906606411445), powerIntervalFromScaled (6484584173/4111595520:ℚ) (27123087666071,27246946886053)⟩,⟨powerIntervalFromScaled (1032802290866594803/1000000000000000000:ℚ) (10480660273829,10481362396708), powerIntervalFromScaled (1351576897424596209/1000000000000000000:ℚ) (15499362381126,15509057241821)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27597015543045,27725231889757), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28775613210305,28914826447580)⟩,⟨powerIntervalFromScaled (1271945928464813803/1000000000000000000:ℚ) (14189085289420,14196171233035), powerIntervalFromScaled (361442272404510317/250000000000000000:ℚ) (17095081620607,17108166649108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25466828536203,25575764880334), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26595566192358,26714620472756)⟩,⟨powerIntervalFromScaled (1058927227780613803/1000000000000000000:ℚ) (10868482113209,10869773783104), powerIntervalFromScaled (306437123033910317/250000000000000000:ℚ) (13445712088394,13451393855508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4111595520:ℚ) (27123087666071,27246946886053), powerIntervalFromScaled (6484584173/4030976000:ℚ) (28325233836583,28460218042666)⟩,⟨powerIntervalFromScaled (1224553140767413803/1000000000000000000:ℚ) (13426643917434,13432290425587), powerIntervalFromScaled (350077062281660317/250000000000000000:ℚ) (16318827113911,16330235053241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28775613210305,28914826447580), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29981041233019,30131731854379)⟩,⟨powerIntervalFromScaled (673499714920079513/500000000000000000:ℚ) (15423068268136,15432606740486), powerIntervalFromScaled (61091587468755339/40000000000000000:ℚ) (18514929562489,18531211052592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26595566192358,26714620472756), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887)⟩,⟨powerIntervalFromScaled (564497364022729513/500000000000000000:ℚ) (11930064286572,11933068911975), powerIntervalFromScaled (52087024498787339/40000000000000000:ℚ) (14682232046251,14690280419706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/4030976000:ℚ) (28325233836583,28460218042666), powerIntervalFromScaled (84299594249/51394944000:ℚ) (29555760640657,29702376008370)⟩,⟨powerIntervalFromScaled (650980746233979513/500000000000000000:ℚ) (14678720561142,14686761996876), powerIntervalFromScaled (59374164084719339/40000000000000000:ℚ) (17762705510692,17777273350517)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29981041233019,30131731854379), powerIntervalFromScaled (11523532303/6852659200:ℚ) (31213395309667,31376050658973)⟩,⟨powerIntervalFromScaled (711055619932761281/500000000000000000:ℚ) (16689711425903,16701914219475), powerIntervalFromScaled (804466122195747427/500000000000000000:ℚ) (19971861851863,19991585227984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27750951431471,27880591111887), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250)⟩,⟨powerIntervalFromScaled (599551129855361281/500000000000000000:ℚ) (13022667688779,13027576390606), powerIntervalFromScaled (689352704859597427/500000000000000000:ℚ) (15953927229740,15964564903238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84299594249/51394944000:ℚ) (29555760640657,29702376008370), powerIntervalFromScaled (343682961169/205579776000:ℚ) (30814772985579,30973533192263)⟩,⟨powerIntervalFromScaled (689791590314661281/500000000000000000:ℚ) (15968703588860,15979372223687), powerIntervalFromScaled (784340248860247427/500000000000000000:ℚ) (19249250058505,19267246599217)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (31213395309667,31376050658973), powerIntervalFromScaled (88001660863/51394944000:ℚ) (32472769710238,32647883898196)⟩,⟨powerIntervalFromScaled (1497266475795082697/1000000000000000000:ℚ) (17987901889088,18002978059061), powerIntervalFromScaled (169067984715838327/100000000000000000:ℚ) (21464740267245,21488148195023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28933082754713,29073782312250), powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174)⟩,⟨powerIntervalFromScaled (1269235220299682697/1000000000000000000:ℚ) (14145122491229,14152123813928), powerIntervalFromScaled (145532125505618327/100000000000000000:ℚ) (17259614325541,17273061378532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343682961169/205579776000:ℚ) (30814772985579,30973533192263), powerIntervalFromScaled (58361257557/34263296000:ℚ) (32102374156846,32273800286967)⟩,⟨powerIntervalFromScaled (1457404243386282697/1000000000000000000:ℚ) (17295558421287,17309084862045), powerIntervalFromScaled (165327148603548327/100000000000000000:ℚ) (20777415658076,20799108110035)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (32472769710238,32647883898196), powerIntervalFromScaled (118385660211/68526592000:ℚ) (33112618612327,33294149603543)⟩,⟨powerIntervalFromScaled (319632600329161309/200000000000000000:ℚ) (19777714581084,19796970269437), powerIntervalFromScaled (1707198339833469573/1000000000000000000:ℚ) (21770460066435,21794641210199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (30142057140498,30294297977174), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30756640383979,30914834526504)⟩,⟨powerIntervalFromScaled (273018348934361309/200000000000000000:ℚ) (15725303655476,15735464792432), powerIntervalFromScaled (1469266832129569573/1000000000000000000:ℚ) (17500704303585,17514685877020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58361257557/34263296000:ℚ) (32102374156846,32273800286967), powerIntervalFromScaled (706819674857/411159552000:ℚ) (32756927399208,32934884187275)⟩,⟨powerIntervalFromScaled (312224689261321309/200000000000000000:ℚ) (19114514317789,19132193127519), powerIntervalFromScaled (1671271798206669573/1000000000000000000:ℚ) (21107272804372,21129784544204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (33112618612327,33294149603543), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33759257323022,33947331146154)⟩,⟨powerIntervalFromScaled (8182179642810019/5000000000000000:ℚ) (20470376334231,20491312901866), powerIntervalFromScaled (1747452477255904853/1000000000000000000:ℚ) (22521101844140,22547207364679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30756640383979,30914834526504), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123)⟩,⟨powerIntervalFromScaled (7004190528636019/5000000000000000:ℚ) (16327809428973,16339236477261), powerIntervalFromScaled (1506943407952804853/1000000000000000000:ℚ) (18157251075453,18172712172095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706819674857/411159552000:ℚ) (32756927399208,32934884187275), powerIntervalFromScaled (71330425903/41115955200:ℚ) (33418665873144,33603286326509)⟩,⟨powerIntervalFromScaled (8004334036250519/5000000000000000:ℚ) (19826402890966,19845775611138), powerIntervalFromScaled (1713047995291404853/1000000000000000000:ℚ) (21879047376093,21903504637758)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33759257323022,33947331146154), powerIntervalFromScaled (72291530999/41115955200:ℚ) (34412697244761,34607440751917)⟩,⟨powerIntervalFromScaled (209339247364246023/125000000000000000:ℚ) (21170535715051,21193205431458), powerIntervalFromScaled (1787722033215965429/1000000000000000000:ℚ) (23279937371754,23308024658994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31377970096106,31542240453123), powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529)⟩,⟨powerIntervalFromScaled (179573157027796023/125000000000000000:ℚ) (16937358495670,16950098608630), powerIntervalFromScaled (1544630789577165429/1000000000000000000:ℚ) (18821493883972,18838486401671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71330425903/41115955200:ℚ) (33418665873144,33603286326509), powerIntervalFromScaled (239929614401/137053184000:ℚ) (34087602057231,34279020083772)⟩,⟨powerIntervalFromScaled (205081854240771023/125000000000000000:ℚ) (20547184638310,20568309682332), powerIntervalFromScaled (1754879966401465429/1000000000000000000:ℚ) (22660472900986,22686939695073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (34412697244761,34607440751917), powerIntervalFromScaled (7595999837/4282912000:ℚ) (35072949699062,35274490561026)⟩,⟨powerIntervalFromScaled (428248883409315771/250000000000000000:ℚ) (21878072778953,21902527558959), powerIntervalFromScaled (1828005237337326843/1000000000000000000:ℚ) (24046844126314,24076970216380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (32006057993455,32176528315529), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216)⟩,⟨powerIntervalFromScaled (368082902126665771/250000000000000000:ℚ) (17553827806194,17567927800625), powerIntervalFromScaled (1582327239356326843/1000000000000000000:ℚ) (19493307500369,19511883000410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239929614401/137053184000:ℚ) (34087602057231,34279020083772), powerIntervalFromScaled (45392089211/25697472000:ℚ) (34763748338490,34962098741212)⟩,⟨powerIntervalFromScaled (420121503721065771/250000000000000000:ℚ) (21276751086380,21299686645593), powerIntervalFromScaled (1796766055355926843/1000000000000000000:ℚ) (23451439423855,23479979548742)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (35072949699062,35274490561026), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35740025927795,35948492629318)⟩,⟨powerIntervalFromScaled (1751279012733643383/1000000000000000000:ℚ) (22592870250265,22619161653130), powerIntervalFromScaled (233537545284396549/125000000000000000:ℚ) (24821702195086,24853923768819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32640915706640,32817710581216), powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141)⟩,⟨powerIntervalFromScaled (1508075613491443383/1000000000000000000:ℚ) (18177097390006,18192603745134), powerIntervalFromScaled (202503882769684049/125000000000000000:ℚ) (20172569680513,20192779386047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/25697472000:ℚ) (34763748338490,34962098741212), powerIntervalFromScaled (732758011549/411159552000:ℚ) (35447117013874,35652535485591)⟩,⟨powerIntervalFromScaled (1720358876676443383/1000000000000000000:ℚ) (22014996566291,22039800608583), powerIntervalFromScaled (229838080987809049/125000000000000000:ℚ) (24251839718046,24282516757975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35740025927795,35948492629318), powerIntervalFromScaled (185454333269/102789888000:ℚ) (36413937094424,36629458929580)⟩,⟨powerIntervalFromScaled (223695359204262153/125000000000000000:ℚ) (23314813386998,23342992615618), powerIntervalFromScaled (1908605721890914823/1000000000000000000:ℚ) (25604394146426,25638767528023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (33282554781708,33465799628141), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157)⟩,⟨powerIntervalFromScaled (192976969878174653/125000000000000000:ℚ) (18807050182610,18824009039189), powerIntervalFromScaled (1657740603548614823/1000000000000000000:ℚ) (20859161002103,20881055796732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (732758011549/411159552000:ℚ) (35447117013874,35652535485591), powerIntervalFromScaled (123207099287/68526592000:ℚ) (36137720291723,36350343409812)⟩,⟨powerIntervalFromScaled (220033997780249653/125000000000000000:ℚ) (22761818060098,22788548328645), powerIntervalFromScaled (1880694169914114823/1000000000000000000:ℚ) (25061569139743,25094446463019)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (36413937094424,36629458929580), powerIntervalFromScaled (744967670257/411159552000:ℚ) (36753459246891,36972557385802)⟩,⟨powerIntervalFromScaled (184248553958558843/100000000000000000:ℚ) (24324409712012,24355282387640), powerIntervalFromScaled (1914435272836204101/1000000000000000000:ℚ) (25718225495980,25752914704033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33930986681499,34120807746157), powerIntervalFromScaled (721427214449/411159552000:ℚ) (34257753500380,34450910273658)⟩,⟨powerIntervalFromScaled (159419049829308843/100000000000000000:ℚ) (19706248317183,19725332533110), powerIntervalFromScaled (1662270561621804101/1000000000000000000:ℚ) (20942121479269,20964222092882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123207099287/68526592000:ℚ) (36137720291723,36350343409812), powerIntervalFromScaled (1484969775617/822319104000:ℚ) (36485738697795,36702015630598)⟩,⟨powerIntervalFromScaled (181486385931548843/100000000000000000:ℚ) (23795807102926,23825261909332), powerIntervalFromScaled (1887381097315804101/1000000000000000000:ℚ) (25191285443321,25224518756301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (36753459246891,36972557385802), powerIntervalFromScaled (7334490269/4030976000:ℚ) (37094694285217,37317401352827)⟩,⟨powerIntervalFromScaled (232724728113244023/125000000000000000:ℚ) (24696142246073,24728021883779), powerIntervalFromScaled (77376810581371907/40000000000000000:ℚ) (26109659718427,26145440447828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (34257753500380,34450910273658), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413)⟩,⟨powerIntervalFromScaled (201528406281856523/125000000000000000:ℚ) (20031382315285,20051249614109), powerIntervalFromScaled (67238193723715907/40000000000000000:ℚ) (21285385621826,21308342825509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1484969775617/822319104000:ℚ) (36485738697795,36702015630598), powerIntervalFromScaled (149145435979/82231910400:ℚ) (36835570293172,37055535514408)⟩,⟨powerIntervalFromScaled (229378221249544023/125000000000000000:ℚ) (24181292842273,24211779998287), powerIntervalFromScaled (76329347227695907/40000000000000000:ℚ) (25597134802481,25631488067469)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (37094694285217,37317401352827), powerIntervalFromScaled (751268344619/411159552000:ℚ) (37437643583317,37663992304459)⟩,⟨powerIntervalFromScaled (1881109598293936613/1000000000000000000:ℚ) (25069621725185,25102521119830), powerIntervalFromScaled (1954406655943131581/1000000000000000000:ℚ) (26502964082889,26539850006189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34586222786979,34782747138413), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34916395951334,35116319852494)⟩,⟨powerIntervalFromScaled (1630262448470136613/1000000000000000000:ℚ) (20358145705740,20378807617464), powerIntervalFromScaled (1699639410746631581/1000000000000000000:ℚ) (21630393785846,21654219911227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149145435979/82231910400:ℚ) (36835570293172,37055535514408), powerIntervalFromScaled (499312981321/274106368000:ℚ) (37187216579598,37410904672114)⟩,⟨powerIntervalFromScaled (1855197199089436613/1000000000000000000:ℚ) (24568891976519,24600426006914), powerIntervalFromScaled (1929097892708631581/1000000000000000000:ℚ) (26005233129045,26040721836512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (37437643583317,37663992304459), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37782308510429,38012331709547)⟩,⟨powerIntervalFromScaled (1900420678379841411/1000000000000000000:ℚ) (25444834617061,25478766518452), powerIntervalFromScaled (394878850425660509/200000000000000000:ℚ) (26898124809276,26936129554264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34916395951334,35116319852494), powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720)⟩,⟨powerIntervalFromScaled (1648295915181541411/1000000000000000000:ℚ) (20686524790246,20707992802021), powerIntervalFromScaled (343664814689120509/200000000000000000:ℚ) (21977132042390,22001839378467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499312981321/274106368000:ℚ) (37187216579598,37410904672114), powerIntervalFromScaled (188052941017/102789888000:ℚ) (37540679053536,37768124708994)⟩,⟨powerIntervalFromScaled (1875377978007941411/1000000000000000000:ℚ) (24958592482782,24991187883669), powerIntervalFromScaled (389994710414600509/200000000000000000:ℚ) (26415568258228,26452207871200)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37782308510429,38012331709547), powerIntervalFromScaled (252523006327/137053184000:ℚ) (38128690431149,38362421032017)⟩,⟨powerIntervalFromScaled (479932721455742983/250000000000000000:ℚ) (25821767520810,25856744633674), powerIntervalFromScaled (997191430167020529/500000000000000000:ℚ) (27295128247281,27334265396928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (35248274398529,35451629922720), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35581859528729,35788678850701)⟩,⟨powerIntervalFromScaled (416581868658242983/250000000000000000:ℚ) (21016506017987,21038791574083), powerIntervalFromScaled (868504321101220529/500000000000000000:ℚ) (22325586607779,22351187400861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188052941017/102789888000:ℚ) (37540679053536,37768124708994), powerIntervalFromScaled (1510908112309/822319104000:ℚ) (37895959206212,38127197224779)⟩,⟨powerIntervalFromScaled (473891985033417983/250000000000000000:ℚ) (25350382473389,25384053712156), powerIntervalFromScaled (985430239805120529/500000000000000000:ℚ) (26828128158524,26865934112497)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (38128690431149,38362421032017), powerIntervalFromScaled (380359678081/205579776000:ℚ) (38476790705461,38714261730916)⟩,⟨powerIntervalFromScaled (1939040043272174201/1000000000000000000:ℚ) (26200407163944,26236442147897), powerIntervalFromScaled (402874457988072233/200000000000000000:ℚ) (27693960873446,27734243965846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35581859528729,35788678850701), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879)⟩,⟨powerIntervalFromScaled (1684356953030174201/1000000000000000000:ℚ) (21348075981933,21371190483704), powerIntervalFromScaled (351138586027332233/200000000000000000:ℚ) (22675743839979,22702250293627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1510908112309/822319104000:ℚ) (37895959206212,38127197224779), powerIntervalFromScaled (252898782747/137053184000:ℚ) (38253058523653,38488123813690)⟩,⟨powerIntervalFromScaled (1915766920778474201/1000000000000000000:ℚ) (25744250192541,25779011707796), powerIntervalFromScaled (398351699643552233/200000000000000000:ℚ) (27242900928417,27281888631273)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (38476790705461,38714261730916), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38826610688780,39067855260445)⟩,⟨powerIntervalFromScaled (391669595065399523/200000000000000000:ℚ) (26580740399469,26617845868992), powerIntervalFromScaled (508590588105397793/250000000000000000:ℚ) (28094609288325,28136051816642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35917152737217,36127468132879), powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564)⟩,⟨powerIntervalFromScaled (340476835700519523/200000000000000000:ℚ) (21681221415275,21705176221133), powerIntervalFromScaled (443594188108372793/250000000000000000:ℚ) (23027590235136,23055014510107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252898782747/137053184000:ℚ) (38253058523653,38488123813690), powerIntervalFromScaled (304775456131/164463820800:ℚ) (38611978486730,38850906064485)⟩,⟨powerIntervalFromScaled (387194951429239523/200000000000000000:ℚ) (26140184013084,26176050214607), powerIntervalFromScaled (503166858206397793/250000000000000000:ℚ) (27659874793249,27700059625174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38826610688780,39067855260445), powerIntervalFromScaled (63918335877/34263296000:ℚ) (39178151731980,39423203069992)⟩,⟨powerIntervalFromScaled (1977654508500495951/1000000000000000000:ℚ) (26962754203093,27000942727506), powerIntervalFromScaled (256794107663211717/125000000000000000:ℚ) (28497060213740,28539675626155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (36254155414437,36467999260564), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980)⟩,⟨powerIntervalFromScaled (1720408981066195951/1000000000000000000:ℚ) (22015929187995,22040735613386), powerIntervalFromScaled (224132490788061717/125000000000000000:ℚ) (23381112424246,23409466638442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304775456131/164463820800:ℚ) (38611978486730,38850906064485), powerIntervalFromScaled (382590466207/205579776000:ℚ) (38972720571198,39215545560500)⟩,⟨powerIntervalFromScaled (1956191288295495951/1000000000000000000:ℚ) (26538172433400,26575157702083), powerIntervalFromScaled (254198388794561717/125000000000000000:ℚ) (28079038102188,28120435415596)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (39178151731980,39423203069992), powerIntervalFromScaled (154034073541/82231910400:ℚ) (39531415181430,39780306604174)⟩,⟨powerIntervalFromScaled (1996959471182219909/1000000000000000000:ℚ) (27346435670504,27385719773943), powerIntervalFromScaled (518585908033875219/250000000000000000:ℚ) (28901300490142,28945102189806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36592868946024,36810273719980), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297)⟩,⟨powerIntervalFromScaled (1738431192586619909/1000000000000000000:ℚ) (22352186303547,22377855620924), powerIntervalFromScaled (452935567736950219/250000000000000000:ℚ) (23736297169916,23765593398337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (382590466207/205579776000:ℚ) (38972720571198,39215545560500), powerIntervalFromScaled (512282149667/274106368000:ℚ) (39335286247731,39582043879688)⟩,⟨powerIntervalFromScaled (1976416355104019909/1000000000000000000:ℚ) (26938204074402,26976322762203), powerIntervalFromScaled (513629339921725219/250000000000000000:ℚ) (28500379325286,28543004444741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (39531415181430,39780306604174), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39886402379027,40139167302869)⟩,⟨powerIntervalFromScaled (31504104587547259/15625000000000000:ℚ) (27731772014754,27772164176156), powerIntervalFromScaled (418866896485992781/200000000000000000:ℚ) (29307317074034,29352318419020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36933294712849,37154292992297), powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674)⟩,⟨powerIntervalFromScaled (54889082710778893/31250000000000000:ℚ) (22689979895683,22716523334488), powerIntervalFromScaled (366084721502092781/200000000000000000:ℚ) (24093131363268,24123381637961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (512282149667/274106368000:ℚ) (39335286247731,39582043879688), powerIntervalFromScaled (45392089211/24185856000:ℚ) (39699676981967,39950402594665)⟩,⟨powerIntervalFromScaled (62395306257285143/31250000000000000:ℚ) (27340267676632,27379534106525), powerIntervalFromScaled (415091602321912781/200000000000000000:ℚ) (28923887050660,28967755272802)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39886402379027,40139167302869), powerIntervalFromScaled (258823680689/137053184000:ℚ) (40243114662230,40499786601247)⟩,⟨powerIntervalFromScaled (2035564007800591811/1000000000000000000:ℚ) (28118750563735,28160263216814), powerIntervalFromScaled (2114325231646543821/1000000000000000000:ℚ) (29715097035487,29761311338743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (37275434091050,37500058553674), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296)⟩,⟨powerIntervalFromScaled (1774467179002891811/1000000000000000000:ℚ) (23029297225371,23056725972014), powerIntervalFromScaled (1849103759051443821/1000000000000000000:ℚ) (24451602020934,24482818330951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45392089211/24185856000:ℚ) (39699676981967,39950402594665), powerIntervalFromScaled (1549815617347/822319104000:ℚ) (40065894234541,40320623272745)⟩,⟨powerIntervalFromScaled (2016891468094591811/1000000000000000000:ℚ) (27744352097473,27784780563404), powerIntervalFromScaled (2096408898796343821/1000000000000000000:ℚ) (29349549981742,29394676575216)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (40243114662230,40499786601247), powerIntervalFromScaled (48726336203/25697472000:ℚ) (40601553364092,40862165929814)⟩,⟨powerIntervalFromScaled (2054863247585390937/1000000000000000000:ℚ) (28507358757709,28550004290945), powerIntervalFromScaled (133394731321655029/62500000000000000:ℚ) (30124627555763,30172068085075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37619288452070,37847571875296), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409)⟩,⟨powerIntervalFromScaled (1792480626569390937/1000000000000000000:ℚ) (23370125677821,23398450875665), powerIntervalFromScaled (116736409406623779/62500000000000000:ℚ) (24811696282168,24843890573523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1549815617347/822319104000:ℚ) (40065894234541,40320623272745), powerIntervalFromScaled (6484584173/3426329600:ℚ) (40433939461126,40692707475984)⟩,⟨powerIntervalFromScaled (2037141204816490937/1000000000000000000:ℚ) (28150446308432,28192051075273), powerIntervalFromScaled (132335615985217529/62500000000000000:ℚ) (29777356934660,29823757140046)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (40601553364092,40862165929814), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40961719813291,41226306714436)⟩,⟨powerIntervalFromScaled (259270031063516371/125000000000000000:ℚ) (28897584146946,28941374903568), powerIntervalFromScaled (2154305714158061673/1000000000000000000:ℚ) (30535895924968,30584575902913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37964859162692,38196834423409), powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361)⟩,⟨powerIntervalFromScaled (226311353546016371/125000000000000000:ℚ) (23712452759626,23741685508970), powerIntervalFromScaled (1886459808650561673/1000000000000000000:ℚ) (25173401406052,25206585581682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3426329600:ℚ) (40433939461126,40692707475984), powerIntervalFromScaled (1562784785693/822319104000:ℚ) (40803814112472,41066656761217)⟩,⟨powerIntervalFromScaled (257174857276441371/125000000000000000:ℚ) (28558539392533,28601334696040), powerIntervalFromScaled (2138340718836161673/1000000000000000000:ℚ) (30207296835664,30254985865412)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061)⟩ ![
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40961719813291,41226306714436), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (41142451357165,41409038097092)⟩,⟨powerIntervalFromScaled (2101837786062674091/1000000000000000000:ℚ) (29460166244360,29505621300086), powerIntervalFromScaled (1077988933907016451/500000000000000000:ℚ) (30570377207310,30619161463959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (38312147585075,38547847659361), powerIntervalFromScaled (507204286141/274106368000:ℚ) (38486436362595,38724011240617)⟩,⟨powerIntervalFromScaled (1836880563241074091/1000000000000000000:ℚ) (24216852689680,24247435521798), powerIntervalFromScaled (943737591083266451/500000000000000000:ℚ) (25193112039925,25226350372599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1562784785693/822319104000:ℚ) (40803814112472,41066656761217), powerIntervalFromScaled (1044018051853/548212736000:ℚ) (40989437924451,41254331294675)⟩,⟨powerIntervalFromScaled (2086047215980774091/1000000000000000000:ℚ) (29138786929246,29183289339475), powerIntervalFromScaled (1070253593786166451/500000000000000000:ℚ) (30251822935187,30299645942776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (41142451357165,41409038097092), powerIntervalFromScaled (26197401787/13705318400:ℚ) (41323615334163,41592210376378)⟩,⟨powerIntervalFromScaled (2111528002215302219/1000000000000000000:ℚ) (29657932048056,29703975826500), powerIntervalFromScaled (1082964080144355943/500000000000000000:ℚ) (30775812265639,30825218953064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (38486436362595,38724011240617), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637)⟩,⟨powerIntervalFromScaled (1845926502758302219/1000000000000000000:ℚ) (24390514022130,24421565172764), powerIntervalFromScaled (948384213307305943/500000000000000000:ℚ) (25373738138037,25407473785393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1044018051853/548212736000:ℚ) (40989437924451,41254331294675), powerIntervalFromScaled (784634684933/411159552000:ℚ) (41175519634437,41442472680099)⟩,⟨powerIntervalFromScaled (2096226658943902219/1000000000000000000:ℚ) (29345839011053,29390954595558), powerIntervalFromScaled (1075477195330405943/500000000000000000:ℚ) (30466825303280,30515296564716)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941)⟩ ![
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (41323615334163,41592210376378), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41505211909153,41775823729240)⟩,⟨powerIntervalFromScaled (2121217594189295371/1000000000000000000:ℚ) (29856098043947,29902733629552), powerIntervalFromScaled (2175878212452449447/1000000000000000000:ℚ) (30981671782862,31031704155922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38661155076788,38900613039637), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38836303896637,39077653237727)⟩,⟨powerIntervalFromScaled (1854971568451795371/1000000000000000000:ℚ) (24564545785057,24596068027973), powerIntervalFromScaled (1906061163301149447/1000000000000000000:ℚ) (25554757047401,25588992936806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784634684933/411159552000:ℚ) (41175519634437,41442472680099), powerIntervalFromScaled (629004664781/328927641600:ℚ) (41362059422406,41631081110644)⟩,⟨powerIntervalFromScaled (2106408024216695371/1000000000000000000:ℚ) (29553387856634,29599120184856), powerIntervalFromScaled (2161403950592849447/1000000000000000000:ℚ) (30682351528883,30731474803174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (41505211909153,41775823729240), powerIntervalFromScaled (789072390791/411159552000:ℚ) (41687241246737,41959878332339)⟩,⟨powerIntervalFromScaled (2130906541980081761/1000000000000000000:ℚ) (30054662712035,30101893183565), powerIntervalFromScaled (2185828002967254941/1000000000000000000:ℚ) (31187954212845,31238615520753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38836303896637,39077653237727), powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894)⟩,⟨powerIntervalFromScaled (1864015740728481761/1000000000000000000:ℚ) (24738946457206,24770942560767), powerIntervalFromScaled (1915353371322754941/1000000000000000000:ℚ) (25736167221547,25770906274986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (629004664781/328927641600:ℚ) (41362059422406,41631081110644), powerIntervalFromScaled (525251318013/274106368000:ℚ) (41549057468031,41820156779143)⟩,⟨powerIntervalFromScaled (2116591293305381761/1000000000000000000:ℚ) (29761432138596,29807784776310), powerIntervalFromScaled (2171855847647654941/1000000000000000000:ℚ) (30898400270091,30948179312714)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (41687241246737,41959878332339), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41869703511249,42144374362052)⟩,⟨powerIntervalFromScaled (85623793027392829/40000000000000000:ℚ) (30253624538672,30301452969213), powerIntervalFromScaled (1097888755301594107/500000000000000000:ℚ) (31394658015750,31445951502067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (39011882990846,39255132015894), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (39187892527833,39433049554847)⟩,⟨powerIntervalFromScaled (74922360003828829/40000000000000000:ℚ) (24913714524279,24946187251438), powerIntervalFromScaled (962322514941344107/500000000000000000:ℚ) (25917967120891,25953212254967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (525251318013/274106368000:ℚ) (41549057468031,41820156779143), powerIntervalFromScaled (3157992492251/1644638208000:ℚ) (41736513950687,42009699878113)⟩,⟨powerIntervalFromScaled (85071057912568829/40000000000000000:ℚ) (29969970535930,30016947045243), powerIntervalFromScaled (1091155031104644107/500000000000000000:ℚ) (31114970191333,31165408754230)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41869703511249,42144374362052), powerIntervalFromScaled (198055681993/102789888000:ℚ) (42052598866759,42329311994477)⟩,⟨powerIntervalFromScaled (215028242550231549/100000000000000000:ℚ) (30452982016511,30501411473467), powerIntervalFromScaled (2205726714237844681/1000000000000000000:ℚ) (31601781657974,31653710560611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (39187892527833,39433049554847), powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999)⟩,⟨powerIntervalFromScaled (188210132716071549/100000000000000000:ℚ) (25088848478862,25121800587169), powerIntervalFromScaled (1933936118290044681/1000000000000000000:ℚ) (26100155212670,26135909338601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3157992492251/1644638208000:ℚ) (41736513950687,42009699878113), powerIntervalFromScaled (395559634553/205579776000:ℚ) (41924429049448,42199710599756)⟩,⟨powerIntervalFromScaled (213696346944611549/100000000000000000:ℚ) (30179001733969,30226605673320), powerIntervalFromScaled (2192766574765744681/1000000000000000000:ℚ) (31332059963303,31383161794878)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (42052598866759,42329311994477), powerIntervalFromScaled (12700766345/6578552832:ℚ) (42235927477072,42514691405432)⟩,⟨powerIntervalFromScaled (2159969321731496101/1000000000000000000:ℚ) (30652733644432,30701767189529), powerIntervalFromScaled (2215675592855465943/1000000000000000000:ℚ) (31809323612094,31861891163308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (39364332675741,39611406034999), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39541203602429,39790201636464)⟩,⟨powerIntervalFromScaled (1891142702629696101/1000000000000000000:ℚ) (25264346820355,25297781061950), powerIntervalFromScaled (1943226615958665943/1000000000000000000:ℚ) (26282729970860,26318995994478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (395559634553/205579776000:ℚ) (41924429049448,42199710599756), powerIntervalFromScaled (1056987220199/548212736000:ℚ) (42112802943092,42390189135955)⟩,⟨powerIntervalFromScaled (2147152340000396101/1000000000000000000:ℚ) (30388524424299,30436759348451), powerIntervalFromScaled (2203225365907765943/1000000000000000000:ℚ) (31549668262889,31601437108006)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (42235927477072,42514691405432), powerIntervalFromScaled (265124355051/137053184000:ℚ) (42419689505729,42700512770452)⟩,⟨powerIntervalFromScaled (2169655494770417269/1000000000000000000:ℚ) (30852877927475,30902518616759), powerIntervalFromScaled (69550753923293729/31250000000000000:ℚ) (32017282356792,32070491783185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39541203602429,39790201636464), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062)⟩,⟨powerIntervalFromScaled (1900183107306117269/1000000000000000000:ℚ) (25440208054876,25474127176494), powerIntervalFromScaled (61016140700199979/31250000000000000:ℚ) (26465689876110,26502470697857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1056987220199/548212736000:ℚ) (42112802943092,42390189135955), powerIntervalFromScaled (317744624477/164463820800:ℚ) (42301635810100,42581135678280)⟩,⟨powerIntervalFromScaled (2157343041372417269/1000000000000000000:ℚ) (30598537304691,30647406764737), powerIntervalFromScaled (69177700510256229/31250000000000000:ℚ) (31767793773111,31820233373088)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (42419689505729,42700512770452), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42603885116009,42886776264798)⟩,⟨powerIntervalFromScaled (2179340925116132833/1000000000000000000:ℚ) (31053413376798,31103664260634), powerIntervalFromScaled (2235572291502095739/1000000000000000000:ℚ) (32225656376814,32279510899330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39718505475479,39969436539062), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39896238462197,40149110922322)⟩,⟨powerIntervalFromScaled (1909222522091132833/1000000000000000000:ℚ) (25616430695219,25650837438186), powerIntervalFromScaled (1961805757254495739/1000000000000000000:ℚ) (26649033415677,26686331930604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317744624477/164463820800:ℚ) (42301635810100,42581135678280), powerIntervalFromScaled (3183930828943/1644638208000:ℚ) (42490927828659,42772550417990)⟩,⟨powerIntervalFromScaled (2167535555553232833/1000000000000000000:ℚ) (30809039079055,30858546622409), powerIntervalFromScaled (2224149706821295739/1000000000000000000:ℚ) (31986435183061,32039549275666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42603885116009,42886776264798), powerIntervalFromScaled (399261701167/205579776000:ℚ) (42788514470929,43073482063450)⟩,⟨powerIntervalFromScaled (2189025593362978687/1000000000000000000:ℚ) (31254338509598,31305202632668), powerIntervalFromScaled (2245520070022943657/1000000000000000000:ℚ) (32434444162882,32488946996806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39896238462197,40149110922322), powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476)⟩,⟨powerIntervalFromScaled (1918260927981778687/1000000000000000000:ℚ) (25793013260761,25827910360994), powerIntervalFromScaled (1971094360225543657/1000000000000000000:ℚ) (26832759083330,26870578181099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3183930828943/1644638208000:ℚ) (42490927828659,42772550417990), powerIntervalFromScaled (265867951093/137053184000:ℚ) (42680679176659,42964433546030)⟩,⟨powerIntervalFromScaled (2177729864627978687/1000000000000000000:ℚ) (31020028457353,31070177627750), powerIntervalFromScaled (2234615218280943657/1000000000000000000:ℚ) (32205591187817,32259383507269)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (42788514470929,43073482063450), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42973577733245,43260630341114)⟩,⟨powerIntervalFromScaled (274838685025265213/125000000000000000:ℚ) (31455651849056,31507132250364), powerIntervalFromScaled (1127733720254315417/500000000000000000:ℚ) (32643644211666,32698798566622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (40074402729611,40329224965476), powerIntervalFromScaled (91359778249/48371712000:ℚ) (40252998444475,40509778847466)⟩,⟨powerIntervalFromScaled (240912288258790213/125000000000000000:ℚ) (25969954277397,26005344465407), powerIntervalFromScaled (990191145571915417/500000000000000000:ℚ) (27016865379310,27055207944186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265867951093/137053184000:ℚ) (42680679176659,42964433546030), powerIntervalFromScaled (188052941017/96743424000:ℚ) (42870890031699,43156785253033)⟩,⟨powerIntervalFromScaled (273490743846890213/125000000000000000:ℚ) (31231504155537,31282298493033), powerIntervalFromScaled (1122541465850265417/500000000000000000:ℚ) (32425260488400,32479734765361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42973577733245,43260630341114), powerIntervalFromScaled (9431455759/4837171200:ℚ) (43159075065453,43448221272219)⟩,⟨powerIntervalFromScaled (2208392566420870353/1000000000000000000:ℚ) (31657351924289,31709451637155), powerIntervalFromScaled (453082876492298213/200000000000000000:ℚ) (32853255025709,32909064105659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (40252998444475,40509778847466), powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943)⟩,⟨powerIntervalFromScaled (1936334637543870353/1000000000000000000:ℚ) (26147252277480,26183138278367), powerIntervalFromScaled (397933905986778213/200000000000000000:ℚ) (27201350810246,27240219721100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188052941017/96743424000:ℚ) (42870890031699,43156785253033), powerIntervalFromScaled (1601692290731/822319104000:ℚ) (43061560571085,43349605729325)⟩,⟨powerIntervalFromScaled (2198123796266270353/1000000000000000000:ℚ) (31443464895501,31494907936469), powerIntervalFromScaled (451110565634418213/200000000000000000:ℚ) (32645441791708,32700601753281)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (43159075065453,43448221272219), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43345006629791,43636255030920)⟩,⟨powerIntervalFromScaled (1109037416450654351/500000000000000000:ℚ) (31859437270276,31912159322339), powerIntervalFromScaled (1137680437742338249/500000000000000000:ℚ) (33063275113369,33119742116611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (40432025773267,40690772746943), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40611484882193,40872206842269)⟩,⟨powerIntervalFromScaled (972684951841354351/500000000000000000:ℚ) (26324905799736,26361290333192), powerIntervalFromScaled (999478028309788249/500000000000000000:ℚ) (27386213889092,27425612019399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1601692290731/822319104000:ℚ) (43061560571085,43349605729325), powerIntervalFromScaled (213991277709/109642547200:ℚ) (43252690971833,43542895164922)⟩,⟨powerIntervalFromScaled (1104161691732254351/500000000000000000:ℚ) (31655909404999,31708004682126), powerIntervalFromScaled (1133012444442438249/500000000000000000:ℚ) (32866133810444,32921983180170)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (43345006629791,43636255030920), powerIntervalFromScaled (33534336529/17131648000:ℚ) (43531372588239,43824731791098)⟩,⟨powerIntervalFromScaled (2227756260620158111/1000000000000000000:ℚ) (32061906427817,32115253841035), powerIntervalFromScaled (1142653449640853279/500000000000000000:ℚ) (33273702988776,33330831107943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40611484882193,40872206842269), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517)⟩,⟨powerIntervalFromScaled (1954404085860358111/1000000000000000000:ℚ) (26502913389212,26539799169520), powerIntervalFromScaled (1004120925661803279/500000000000000000:ℚ) (27571453135066,27611383352901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (213991277709/109642547200:ℚ) (43252690971833,43542895164922), powerIntervalFromScaled (201022109363/102789888000:ℚ) (43444281410666,43736653749532)⟩,⟨powerIntervalFromScaled (2218524694824358111/1000000000000000000:ℚ) (31868836417598,31921587459886), powerIntervalFromScaled (1138249547562553279/500000000000000000:ℚ) (33087335263067,33143877760923)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (43531372588239,43824731791098), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43718173102518,44013651726363)⟩,⟨powerIntervalFromScaled (447487366129462247/200000000000000000:ℚ) (32264757943465,32318733734112), powerIntervalFromScaled (573813108413769103/250000000000000000:ℚ) (33484537171763,33542329593821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40791375937187,41054081311517), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40971699103911,41236396332472)⟩,⟨powerIntervalFromScaled (392687433108422247/200000000000000000:ℚ) (26681273597203,26718663333238), powerIntervalFromScaled (504381723566494103/250000000000000000:ℚ) (27757067073569,27797532241610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201022109363/102789888000:ℚ) (43444281410666,43736653749532), powerIntervalFromScaled (3222838333981/1644638208000:ℚ) (43636332064021,43930881672558)⟩,⟨powerIntervalFromScaled (445745542578002247/200000000000000000:ℚ) (32082244672603,32135655005365), powerIntervalFromScaled (571743857068644103/250000000000000000:ℚ) (33309044873724,33366284216118)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43718173102518,44013651726363), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43905408334094,44203015010051)⟩,⟨powerIntervalFromScaled (2247116524145393717/1000000000000000000:ℚ) (32467990369477,32522597548147), powerIntervalFromScaled (2305197458505505893/1000000000000000000:ℚ) (33695776187817,33754236094062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40971699103911,41236396332472), powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634)⟩,⟨powerIntervalFromScaled (1972469124284693717/1000000000000000000:ℚ) (26859984981192,26897881376418), powerIntervalFromScaled (2026811165763805893/1000000000000000000:ℚ) (27943054236141,27984057211663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3222838333981/1644638208000:ℚ) (43636332064021,43930881672558), powerIntervalFromScaled (538220486359/274106368000:ℚ) (43828843108047,44125579123096)⟩,⟨powerIntervalFromScaled (2238932420295693717/1000000000000000000:ℚ) (32296132915014,32350206059873), powerIntervalFromScaled (2297453869810005893/1000000000000000000:ℚ) (33531261372192,33589201271960)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43905408334094,44203015010051), powerIntervalFromScaled (107939944329/54821273600:ℚ) (44093078444180,44392821815229)⟩,⟨powerIntervalFromScaled (2256795322368923729/1000000000000000000:ℚ) (32671602263760,32726843835362), powerIntervalFromScaled (2315141953831650117/1000000000000000000:ℚ) (33907418568030,33966549134090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (41152454547756,41419152082634), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41333642433845,41602348739214)⟩,⟨powerIntervalFromScaled (1981499943735123729/1000000000000000000:ℚ) (27039046104779,27077451857252), powerIntervalFromScaled (2036094646230150117/1000000000000000000:ℚ) (28129413160386,28170956795261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (538220486359/274106368000:ℚ) (43828843108047,44125579123096), powerIntervalFromScaled (3235807502327/1644638208000:ℚ) (44021814718605,44320746289939)⟩,⟨powerIntervalFromScaled (2249138799764223729/1000000000000000000:ℚ) (32510499895459,32565239370344), powerIntervalFromScaled (2307934401302650117/1000000000000000000:ℚ) (33753983493829,33812627660232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (44093078444180,44392821815229), powerIntervalFromScaled (405562375529/205579776000:ℚ) (44281183593730,44583072314694)⟩,⟨powerIntervalFromScaled (113323660333180491/50000000000000000:ℚ) (32875592189816,32931471153580), powerIntervalFromScaled (2325085899728420717/1000000000000000000:ℚ) (34119462849039,34179267244870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (41333642433845,41602348739214), powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143)⟩,⟨powerIntervalFromScaled (99526480281505491/50000000000000000:ℚ) (27218455537623,27257373339990), powerIntervalFromScaled (2045377316173320717/1000000000000000000:ℚ) (28316142389913,28358229530611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3235807502327/1644638208000:ℚ) (44021814718605,44320746289939), powerIntervalFromScaled (6484584173/3289276416:ℚ) (44215247071269,44516383361578)⟩,⟨powerIntervalFromScaled (112967341705305491/50000000000000000:ℚ) (32725344370129,32780753689279), powerIntervalFromScaled (2318417004416820717/1000000000000000000:ℚ) (33977209979504,34036562118227)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (44281183593730,44583072314694), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44469723943449,44773766680974)⟩,⟨powerIntervalFromScaled (1138075079232537151/500000000000000000:ℚ) (33079958716684,33136478066156), powerIntervalFromScaled (2335029276386634767/1000000000000000000:ℚ) (34331907572974,34392388962858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (41515262927032,41785986479143), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065)⟩,⟨powerIntervalFromScaled (999779045897637151/500000000000000000:ℚ) (27398211855383,27437644394881), powerIntervalFromScaled (2054659156195734767/1000000000000000000:ℚ) (28503240474271,28545873961857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3289276416:ℚ) (44215247071269,44516383361578), powerIntervalFromScaled (1082925556891/548212736000:ℚ) (44409140341332,44712490526200)⟩,⟨powerIntervalFromScaled (1134778253109487151/500000000000000000:ℚ) (32940665100730,32996747774686), powerIntervalFromScaled (2328901660909234767/1000000000000000000:ℚ) (34200939575546,34261003388692)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (44469723943449,44773766680974), powerIntervalFromScaled (271425029413/137053184000:ℚ) (44658699653786,44964905086330)⟩,⟨powerIntervalFromScaled (57145653982468139/25000000000000000:ℚ) (33284700418898,33341863141943), powerIntervalFromScaled (293121508011567271/125000000000000000:ℚ) (34544751287420,34605912829968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41697316191904,41970065479065), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344)⟩,⟨powerIntervalFromScaled (50214634603605639/25000000000000000:ℚ) (27578313639647,27618263598106), powerIntervalFromScaled (257992518374242271/125000000000000000:ℚ) (28690705968906,28733888639038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1082925556891/548212736000:ℚ) (44409140341332,44712490526200), powerIntervalFromScaled (1627630627423/822319104000:ℚ) (44603494703799,44909067971692)⟩,⟨powerIntervalFromScaled (56994194977175639/25000000000000000:ℚ) (33156460854427,33213220390033), powerIntervalFromScaled (292423544078592271/125000000000000000:ℚ) (34425171033696,34485950219785)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (44658699653786,44964905086330), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44848110884941,45156487702755)⟩,⟨powerIntervalFromScaled (1147750595389416257/500000000000000000:ℚ) (33489815876434,33547624955232), powerIntervalFromScaled (1177457121613063441/500000000000000000:ℚ) (34757992545345,34819837393491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41879802392780,42154585915344), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062)⟩,⟨powerIntervalFromScaled (1008805732339116257/500000000000000000:ℚ) (27758759477887,27799229531726), powerIntervalFromScaled (1036610134678413441/500000000000000000:ℚ) (28878537435077,28922272118007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1627630627423/822319104000:ℚ) (44603494703799,44909067971692), powerIntervalFromScaled (3261745839019/1644638208000:ℚ) (44798310333396,45106115885642)⟩,⟨powerIntervalFromScaled (1144990347890066257/500000000000000000:ℚ) (33372730403787,33430170304187), powerIntervalFromScaled (1174938530757413441/500000000000000000:ℚ) (34649903111040,34711401365004)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44848110884941,45156487702755), powerIntervalFromScaled (40871271271/20557977600:ℚ) (45037957796861,45348514701976)⟩,⟨powerIntervalFromScaled (576293808651883271/250000000000000000:ℚ) (33695303674651,33753762085705), powerIntervalFromScaled (18918846354088069/8000000000000000:ℚ) (34971629905067,35034161206069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (42062721693717,42339547964062), powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019)⟩,⟨powerIntervalFromScaled (506659078871283271/250000000000000000:ℚ) (27939547963390,27980540783620), powerIntervalFromScaled (16659996033322469/8000000000000000:ℚ) (29066733439816,29111022960386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3261745839019/1644638208000:ℚ) (44798310333396,45106115885642), powerIntervalFromScaled (136176267633/68526592000:ℚ) (44993587404565,45303634455338)⟩,⟨powerIntervalFromScaled (575048794863258271/250000000000000000:ℚ) (33589472526722,33647596291363), powerIntervalFromScaled (18882942156777669/8000000000000000:ℚ) (34875134569961,34937355583145)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (45037957796861,45348514701976), powerIntervalFromScaled (546000396007/274106368000:ℚ) (45228240549244,45540986255455)⟩,⟨powerIntervalFromScaled (2314848272574095883/1000000000000000000:ℚ) (33901162404248,33960273118375), powerIntervalFromScaled (2374796697763375177/1000000000000000000:ℚ) (35185661930195,35248882825635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (42246074258503,42524951801019), powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738)⟩,⟨powerIntervalFromScaled (2035659918738295883/1000000000000000000:ℚ) (28120677695194,28162195947419), powerIntervalFromScaled (2091777832391675177/1000000000000000000:ℚ) (29255292555862,29300139733507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136176267633/68526592000:ℚ) (44993587404565,45303634455338), powerIntervalFromScaled (654943001473/328927641600:ℚ) (45189326091467,45501623867771)⟩,⟨powerIntervalFromScaled (2310411233344495883/1000000000000000000:ℚ) (33806686006436,33865497131059), powerIntervalFromScaled (2370860458994975177/1000000000000000000:ℚ) (35100864178088,35163811638242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (45228240549244,45540986255455), powerIntervalFromScaled (820575762601/411159552000:ℚ) (45418959301540,45733902534391)⟩,⟨powerIntervalFromScaled (1162260143277265417/500000000000000000:ℚ) (34107390661214,34167156643552), powerIntervalFromScaled (298092116798940721/125000000000000000:ℚ) (35400087189594,35464000815373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (42429860250666,42710797601738), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462)⟩,⟨powerIntervalFromScaled (1022341128348365417/500000000000000000:ℚ) (28302147278049,28344193622463), powerIntervalFromScaled (262631904387328221/125000000000000000:ℚ) (29444213361612,29489621010355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (654943001473/328927641600:ℚ) (45189326091467,45501623867771), powerIntervalFromScaled (1640599795769/822319104000:ℚ) (45385526567985,45700084309636)⟩,⟨powerIntervalFromScaled (1160314420388415417/500000000000000000:ℚ) (34024369631373,34083871608017), powerIntervalFromScaled (297669388989503221/125000000000000000:ℚ) (35327090708243,35390768299523)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (45418959301540,45733902534391), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45610114212948,45927263709720)⟩,⟨powerIntervalFromScaled (1167095629255393509/500000000000000000:ℚ) (34313987046784,34374411256789), powerIntervalFromScaled (2394676484894626619/1000000000000000000:ℚ) (35614904257318,35679513743661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42614079833471,42897085541462), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157)⟩,⟨powerIntervalFromScaled (1026851655851943509/500000000000000000:ℚ) (28483955322349,28526532413738), powerIntervalFromScaled (2110331693438326619/1000000000000000000:ℚ) (29633494441054,29679465369508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1640599795769/822319104000:ℚ) (45385526567985,45700084309636), powerIntervalFromScaled (1095894725237/548212736000:ℚ) (45582189007723,45899015967330)⟩,⟨powerIntervalFromScaled (1165423992577643509/500000000000000000:ℚ) (34242522195169,34302718512169), powerIntervalFromScaled (2391851710655626619/1000000000000000000:ℚ) (35553812938378,35618224341344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (45610114212948,45927263709720), powerIntervalFromScaled (137287683297/68526592000:ℚ) (45801705442423,46121069952113)⟩,⟨powerIntervalFromScaled (1171930585244775261/500000000000000000:ℚ) (34520950167380,34582035558827), powerIntervalFromScaled (480923066022434527/200000000000000000:ℚ) (35830111712577,35895420184025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42798733169919,43083815795157), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513)⟩,⟨powerIntervalFromScaled (1031361533093325261/500000000000000000:ℚ) (28666100444072,28709210931816), powerIntervalFromScaled (423921437730434527/200000000000000000:ℚ) (29823134383726,29869671395091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1095894725237/548212736000:ℚ) (45582189007723,45899015967330), powerIntervalFromScaled (823542189971/411159552000:ℚ) (45779313584006,46098419026959)⟩,⟨powerIntervalFromScaled (1170534324983525261/500000000000000000:ℚ) (34461142496594,34522036638577), powerIntervalFromScaled (480470047519354527/200000000000000000:ℚ) (35781029651549,35846178543157)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (45801705442423,46121069952113), powerIntervalFromScaled (330120507349/164463820800:ℚ) (45993733148672,46315321431983)⟩,⟨powerIntervalFromScaled (1176765002311190297/500000000000000000:ℚ) (34728278634579,34790028155563), powerIntervalFromScaled (482910690194711943/200000000000000000:ℚ) (36045708139690,36111718715105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42983820422752,43270988537513), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944)⟩,⟨powerIntervalFromScaled (1035870751327640297/500000000000000000:ℚ) (28848581264736,28892227792808), powerIntervalFromScaled (425776340413931943/200000000000000000:ℚ) (30013131784652,30060237676716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (823542189971/411159552000:ℚ) (45779313584006,46098419026959), powerIntervalFromScaled (3300653344057/1644638208000:ℚ) (45976900469883,46298293674334)⟩,⟨powerIntervalFromScaled (1175645409390340297/500000000000000000:ℚ) (34680229339506,34741824787391), powerIntervalFromScaled (482570135041731943/200000000000000000:ℚ) (36008739635845,36074629689451)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (45993733148672,46315321431983), powerIntervalFromScaled (826876436963/411159552000:ℚ) (46186197490154,46510018319479)⟩,⟨powerIntervalFromScaled (36924964736313581/15625000000000000:ℚ) (34935971065050,34998387657984), powerIntervalFromScaled (2424490828496695369/1000000000000000000:ℚ) (36261692128030,36328407920591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (43169341754453,43458603942944), powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590)⟩,⟨powerIntervalFromScaled (65023706365692787/31250000000000000:ℚ) (29031396411340,29075581618305), powerIntervalFromScaled (2138155215107795369/1000000000000000000:ℚ) (30203485244296,30251162809431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3300653344057/1644638208000:ℚ) (45976900469883,46298293674334), powerIntervalFromScaled (6484584173/3224780800:ℚ) (46174949838129,46498640094972)⟩,⟨powerIntervalFromScaled (73797327351411537/31250000000000000:ℚ) (34899781532793,34962081763789), powerIntervalFromScaled (2423353006045995369/1000000000000000000:ℚ) (36236941684343,36303576569696)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (46186197490154,46510018319479), powerIntervalFromScaled (32488298257/16123904000:ℚ) (46379098625088,46705160784494)⟩,⟨powerIntervalFromScaled (148304023018290059/62500000000000000:ℚ) (35144026080520,35207112682139), powerIntervalFromScaled (2434427443787783797/1000000000000000000:ℚ) (36478062271988,36545486389191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (43355297327244,43646662185590), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318)⟩,⟨powerIntervalFromScaled (130610897000102559/62500000000000000:ℚ) (29214544516312,29259271035328), powerIntervalFromScaled (2147427709270183797/1000000000000000000:ℚ) (30394193368502,30442445393667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6484584173/3224780800:ℚ) (46174949838129,46498640094972), powerIntervalFromScaled (3313622512403/1644638208000:ℚ) (46373461861241,46699458474102)⟩,⟨powerIntervalFromScaled (148233725193133809/62500000000000000:ℚ) (35119797890342,35182806377948), powerIntervalFromScaled (2433857212748583797/1000000000000000000:ℚ) (36465634595066,36533017978304)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (46379098625088,46705160784494), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1191264931254287231/500000000000000000:ℚ) (35352442307730,35416201849088), powerIntervalFromScaled (2444363278040600351/1000000000000000000:ℚ) (36694817170930,36762952714585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (43541687303091,43835163439318), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1049394365154437231/500000000000000000:ℚ) (29398024217456,29443294676277), powerIntervalFromScaled (2156699166146700351/1000000000000000000:ℚ) (30585254768449,30634084035189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3313622512403/1644638208000:ℚ) (46373461861241,46699458474102), powerIntervalFromScaled (6484584173/3212184000:ℚ) (46572436711445,46900748996660)⟩,⟨powerIntervalFromScaled (1190983093061937231/500000000000000000:ℚ) (35340277230967,35403997444970), powerIntervalFromScaled (2444363278040600351/1000000000000000000:ℚ) (36694817170930,36762952714585)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T1Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T1Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T1Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T1Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T1Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T1Pack4Fast.wy smallRowParametersB9T1Pack4Fast.wz smallRowParametersB9T1Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(3150337181/3212184000:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4557910273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4020246273129/8000000000000:ℚ)):ℝ)*|v|^p+(((161/500:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(6484584173/6424368000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(6484584173/6424368000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4613627273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4285059273129/8000000000000:ℚ)):ℝ)*|v|^p+(((27907/100000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T0Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T1Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
