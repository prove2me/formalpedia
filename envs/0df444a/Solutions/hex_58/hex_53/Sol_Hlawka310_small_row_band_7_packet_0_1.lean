-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_0_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:30:17.529349+00:00
-- url     : https://prove2.me/submissions/a0f340d4-4062-4f97-9006-606717c958bd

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

def smallRowParametersB7T0Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4493764273129/8000000000000:ℚ),(4158460273129/8000000000000:ℚ),(311591/1000000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19589068013,20157456410), powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527391294123858421/1000000000000000000:ℚ) (3927205502527,3932520632067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (466769703841,473377589280)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (528225605438,535399641366)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026), powerIntervalFromScaled (1066432811/3212184000:ℚ) (903795392962,913816072651)⟩,⟨powerIntervalFromScaled (27016168482641203/62500000000000000:ℚ) (2936863152956,2942074803107), powerIntervalFromScaled (692242700302755381/1000000000000000000:ℚ) (5843119081846,5847664052881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (466769703841,473377589280), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1129748061232,1141105308624)⟩,⟨powerIntervalFromScaled (25595610757809953/62500000000000000:ℚ) (2714033436982,2719160121348), powerIntervalFromScaled (676243169147655381/1000000000000000000:ℚ) (5646889543321,5651561236664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (528225605438,535399641366), powerIntervalFromScaled (1557/4000:ℚ) (1278493117111,1290613216243)⟩,⟨powerIntervalFromScaled (24661186335191203/62500000000000000:ℚ) (2570517465060,2575575528891), powerIntervalFromScaled (670097578987955381/1000000000000000000:ℚ) (5572079884091,5576797310356)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (903795392962,913816072651), powerIntervalFromScaled (79676453/200761500:ℚ) (1333693520800,1346075890624)⟩,⟨powerIntervalFromScaled (586405639670118643/1000000000000000000:ℚ) (4585397649797,4590574175927), powerIntervalFromScaled (44725386349789623/62500000000000000:ℚ) (6133432851635,6137772951855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1129748061232,1141105308624), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1580977197402,1594410916821)⟩,⟨powerIntervalFromScaled (561572137050418643/1000000000000000000:ℚ) (4304515134680,4309768771394), powerIntervalFromScaled (43313182173102123/62500000000000000:ℚ) (5852594085279,5857132693690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1278493117111,1290613216243), powerIntervalFromScaled (3633/8000:ℚ) (1789132050365,1803311040463)⟩,⟨powerIntervalFromScaled (540682124686218643/1000000000000000000:ℚ) (4072619293973,4077916674200), powerIntervalFromScaled (42383525573858373/62500000000000000:ℚ) (5669999095651,5674656370927)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1333693520800,1346075890624), powerIntervalFromScaled (2758036933/6424368000:ℚ) (1582843127088,1596284064387)⟩,⟨powerIntervalFromScaled (161125252060005219/250000000000000000:ℚ) (5263907025486,5268797308286), powerIntervalFromScaled (177576387848435657/250000000000000000:ℚ) (6067178604894,6071567244605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1580977197402,1594410916821), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1837576520541,1851912461313)⟩,⟨powerIntervalFromScaled (154734542136855219/250000000000000000:ℚ) (4961719177096,4966753616100), powerIntervalFromScaled (171394295933385657/250000000000000000:ℚ) (5761111613547,5765710721747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1789132050365,1803311040463), powerIntervalFromScaled (1557/3200:ℚ) (2079515791436,2094550502774)⟩,⟨powerIntervalFromScaled (148668591100330219/250000000000000000:ℚ) (4680157010454,4685301828616), powerIntervalFromScaled (166190424609310657/250000000000000000:ℚ) (5507382576126,5512138382799)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/6424368000:ℚ) (1582843127088,1596284064387), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (81863744999457621/125000000000000000:ℚ) (5388559132720,5393382556368), powerIntervalFromScaled (28822074072785299/40000000000000000:ℚ) (6195454655586,6199748379056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1837576520541,1851912461313), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119)⟩,⟨powerIntervalFromScaled (78605220137745121/125000000000000000:ℚ) (5078123975657,5083105951009), powerIntervalFromScaled (27803140498973299/40000000000000000:ℚ) (5878119463687,5882640821109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2079515791436,2094550502774), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (75116298340895121/125000000000000000:ℚ) (4752255886543,4757374717013), powerIntervalFromScaled (26835383415393299/40000000000000000:ℚ) (5581642452642,5586354113643)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2151179775470,2166395885608)⟩,⟨powerIntervalFromScaled (330232830328920029/500000000000000000:ℚ) (5455466847826,5460252658208), powerIntervalFromScaled (725973331651937229/1000000000000000000:ℚ) (6263669135267,6267910815024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2414043751815,2429833868657)⟩,⟨powerIntervalFromScaled (317060931176470029/500000000000000000:ℚ) (5140532204105,5145484457078), powerIntervalFromScaled (699978603345937229/1000000000000000000:ℚ) (5938752901552,5943232639351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (8823/16000:ℚ) (2731881936345,2748191319823)⟩,⟨powerIntervalFromScaled (301143058618170029/500000000000000000:ℚ) (4767926072789,4773039044861), powerIntervalFromScaled (672129643115737229/1000000000000000000:ℚ) (5596781161129,5601483646588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2151179775470,2166395885608), powerIntervalFromScaled (845802061/1606092000:ℚ) (2470963544444,2486860102422)⟩,⟨powerIntervalFromScaled (661166658162951899/1000000000000000000:ℚ) (5463927500268,5468708469529), powerIntervalFromScaled (11352627957233993/15625000000000000:ℚ) (6271168123424,6275404016139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2414043751815,2429833868657), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2734390581379,2750703359977)⟩,⟨powerIntervalFromScaled (634782332407451899/1000000000000000000:ℚ) (5148355544223,5153303993701), powerIntervalFromScaled (21883805988389861/31250000000000000:ℚ) (5942510979379,5946988108026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2731881936345,2748191319823), powerIntervalFromScaled (4671/8000:ℚ) (3094406317435,3111101213465)⟩,⟨powerIntervalFromScaled (598742547058651899/1000000000000000000:ℚ) (4727002131784,4732130246135), powerIntervalFromScaled (20890561661733611/31250000000000000:ℚ) (5552659726741,5557388788318)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2470963544444,2486860102422), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2814862058113,2831278188388)⟩,⟨powerIntervalFromScaled (657014320859136277/1000000000000000000:ℚ) (5413871457647,5418680792048), powerIntervalFromScaled (722337973500225311/1000000000000000000:ℚ) (6217902073086,6222178789776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2734390581379,2750703359977), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3076446297243,3093126885794)⟩,⟨powerIntervalFromScaled (630829451118536277/1000000000000000000:ℚ) (5101589275949,5106560205186), powerIntervalFromScaled (695995269806725311/1000000000000000000:ℚ) (5889448432899,5893962082389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3094406317435,3111101213465), powerIntervalFromScaled (9861/16000:ℚ) (3481497823415,3498389156682)⟩,⟨powerIntervalFromScaled (590303224029736277/1000000000000000000:ℚ) (4629987675789,4635149630729), powerIntervalFromScaled (659993696201125311/1000000000000000000:ℚ) (5449772827968,5454561885742)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2814862058113,2831278188388), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148)⟩,⟨powerIntervalFromScaled (162003212785981503/250000000000000000:ℚ) (5305860081922,5310728334190), powerIntervalFromScaled (356643800711514671/500000000000000000:ℚ) (6104424259929,6108785740580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3076446297243,3093126885794), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3440423289246,3457303552715)⟩,⟨powerIntervalFromScaled (155567996746806503/250000000000000000:ℚ) (5000809074818,5005826331966), powerIntervalFromScaled (343564588755014671/500000000000000000:ℚ) (5780173497332,5784760171560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3481497823415,3498389156682), powerIntervalFromScaled (519/800:ℚ) (3893396807827,3910280343082)⟩,⟨powerIntervalFromScaled (144243576987631503/250000000000000000:ℚ) (4478064393360,4483273409917), powerIntervalFromScaled (323312012446414671/500000000000000000:ℚ) (5289256376571,5294133405410)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148), powerIntervalFromScaled (527096249/803046000:ℚ) (3993796345998,4010646827829)⟩,⟨powerIntervalFromScaled (18512469661072509/31250000000000000:ℚ) (4654020788008,4659174631351), powerIntervalFromScaled (720053477900779289/1000000000000000000:ℚ) (6189195819868,6193494264255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3440423289246,3457303552715), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4234946541442,4251670886308)⟩,⟨powerIntervalFromScaled (8879634739162817/15625000000000000:ℚ) (4380019379492,4385254824314), powerIntervalFromScaled (694324778914679289/1000000000000000000:ℚ) (5868810241860,5873337909402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3893396807827,3910280343082), powerIntervalFromScaled (5709/8000:ℚ) (4792528697648,4808725886660)⟩,⟨powerIntervalFromScaled (8009236301112817/15625000000000000:ℚ) (3767255152066,3772580794131), powerIntervalFromScaled (649027427056579289/1000000000000000000:ℚ) (5317999918807,5322861706495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (3993796345998,4010646827829), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (545235810866078597/1000000000000000000:ℚ) (4122822924609,4128112418585), powerIntervalFromScaled (336697179424035033/500000000000000000:ℚ) (5612172128390,5616865224708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4234946541442,4251670886308), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5119493492060,5135240837556)⟩,⟨powerIntervalFromScaled (523797998308878597/1000000000000000000:ℚ) (3888178966903,3893497545799), powerIntervalFromScaled (324639669651835033/500000000000000000:ℚ) (5321015513168,5325875688804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4792528697648,4808725886660), powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536)⟩,⟨powerIntervalFromScaled (456515942310878597/1000000000000000000:ℚ) (3180703639212,3185980260839), powerIntervalFromScaled (296760561841535033/500000000000000000:ℚ) (4666904244403,4672053665380)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (318604559051662769/500000000000000000:ℚ) (5177133290974,5182067601739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5119493492060,5135240837556), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (307870325397112769/500000000000000000:ℚ) (4924318483665,4929368945095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (274168150032562769/500000000000000000:ℚ) (4157116135157,4162399733075)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2356527034761/5000000000000:ℚ) (3332349489245,3337652729069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15558674784499,15590400411940)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (215675020597/500000000000:ℚ) (2927848940051,2933057641050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (519/400:ℚ) (17597176309977,17643066010604)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1591541502651/2500000000000:ℚ) (5170102330361,5175040116895)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19800720869682,19863153332767)⟩,⟨powerIntervalFromScaled (5213125426706567/15625000000000000:ℚ) (2011827122028,2016500803900), powerIntervalFromScaled (401854663362285033/500000000000000000:ℚ) (7267178575867,7270536233065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15558674784499,15590400411940), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19133513618971,19190810767564)⟩,⟨powerIntervalFromScaled (9185974699597509/31250000000000000:ℚ) (1672017289384,1676350294979), powerIntervalFromScaled (368237535102135033/500000000000000000:ℚ) (6396472870425,6400610157714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17597176309977,17643066010604), powerIntervalFromScaled (5709/4000:ℚ) (21640391437311,21717514125541)⟩,⟨powerIntervalFromScaled (15556291966716259/31250000000000000:ℚ) (3609529232378,3614855617003), powerIntervalFromScaled (494572703000985033/500000000000000000:ℚ) (9841830252063,9842057314878)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19800720869682,19863153332767), powerIntervalFromScaled (28806689/20076150:ℚ) (21891928407620,21971117584418)⟩,⟨powerIntervalFromScaled (664834226666136277/1000000000000000000:ℚ) (5508260378550,5513015671810), powerIntervalFromScaled (468252782838064671/500000000000000000:ℚ) (9086183380443,9087443460076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19133513618971,19190810767564), powerIntervalFromScaled (72457755163/51394944000:ℚ) (21071085852939,21143581854297)⟩,⟨powerIntervalFromScaled (598113501595036277/1000000000000000000:ℚ) (4719749058328,4724879803053), powerIntervalFromScaled (426875996332014671/500000000000000000:ℚ) (7937566310913,7940219789046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21640391437311,21717514125541), powerIntervalFromScaled (11937/8000:ℚ) (23831824877930,23927391247134)⟩,⟨powerIntervalFromScaled (848801283429036277/1000000000000000000:ℚ) (7870417037238,7873144857077), powerIntervalFromScaled (566066465973864671/500000000000000000:ℚ) (11984530149106,11987674604561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (28806689/20076150:ℚ) (21891928407620,21971117584418), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24096754193924,24194615525689)⟩,⟨powerIntervalFromScaled (405459044990320029/500000000000000000:ℚ) (7362594815195,7365857519915), powerIntervalFromScaled (34555241230589861/31250000000000000:ℚ) (11579591073213,11582052355542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (21071085852939,21143581854297), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133)⟩,⟨powerIntervalFromScaled (364416917256270029/500000000000000000:ℚ) (6299755562748,6303969275461), powerIntervalFromScaled (31444463688227361/31250000000000000:ℚ) (10090902920736,10091035250450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23831824877930,23927391247134), powerIntervalFromScaled (1557/1000:ℚ) (26137635019558,26253618821727)⟩,⟨powerIntervalFromScaled (502453868505820029/500000000000000000:ℚ) (10071670437599,10071774670612), powerIntervalFromScaled (40989626530708611/31250000000000000:ℚ) (14854964504451,14863486261719)⟩⟩])))

private theorem firstRLChecked : firstRL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24096754193924,24194615525689), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26416055809575,26534570693002)⟩,⟨powerIntervalFromScaled (239606208517780219/250000000000000000:ℚ) (9398519951982,9399363646188), powerIntervalFromScaled (51076529353145299/40000000000000000:ℚ) (14284310185527,14291693264838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25250345868345,25358356190990)⟩,⟨powerIntervalFromScaled (214931981190780219/250000000000000000:ℚ) (8018860558000,8021422936242), powerIntervalFromScaled (46371671345097299/40000000000000000:ℚ) (12406205682369,12410082651321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (26137635019558,26253618821727), powerIntervalFromScaled (519/320:ℚ) (28558652602975,28697091824235)⟩,⟨powerIntervalFromScaled (290628229158630219/250000000000000000:ℚ) (12456521211433,12460486989531), powerIntervalFromScaled (59726613878077299/40000000000000000:ℚ) (17946258232689,17961473370601)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26416055809575,26534570693002), powerIntervalFromScaled (2052018533/1284873600:ℚ) (27618894705725,27748499464995)⟩,⟨powerIntervalFromScaled (1150076295266992849/1000000000000000000:ℚ) (12262609953591,12266235102925), powerIntervalFromScaled (82840979212020873/62500000000000000:ℚ) (15083288400693,15092274739402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25250345868345,25358356190990), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26359046970959,26477042479925)⟩,⟨powerIntervalFromScaled (1033505301143992849/1000000000000000000:ℚ) (10492480511737,10493211507048), powerIntervalFromScaled (74894373055333373/62500000000000000:ℚ) (13019972801401,13024952978222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28558652602975,28697091824235), powerIntervalFromScaled (26469/16000:ℚ) (29812616005899,29963066752354)⟩,⟨powerIntervalFromScaled (1364335974606992849/1000000000000000000:ℚ) (15733011110674,15743346683211), powerIntervalFromScaled (96682024758014623/62500000000000000:ℚ) (18896292386691,18913726785505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (2052018533/1284873600:ℚ) (27618894705725,27748499464995), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28850660561380,28991874406281)⟩,⟨powerIntervalFromScaled (1227522699305018643/1000000000000000000:ℚ) (13485553199004,13491398359233), powerIntervalFromScaled (704774951422697303/500000000000000000:ℚ) (16499317743070,16511294624219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26359046970959,26477042479925), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27493477670573,27621914552009)⟩,⟨powerIntervalFromScaled (1101537925828418643/1000000000000000000:ℚ) (11515034918031,11517389169024), powerIntervalFromScaled (636276958709097303/500000000000000000:ℚ) (14213230335860,14220473875042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29812616005899,29963066752354), powerIntervalFromScaled (6747/4000:ℚ) (31095680104163,31258675140064)⟩,⟨powerIntervalFromScaled (1446894829322418643/1000000000000000000:ℚ) (17140832165391,17154222930293), powerIntervalFromScaled (818114988111847303/500000000000000000:ℚ) (20508697575256,20530055613211)⟩⟩]))

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28850660561380,28991874406281), powerIntervalFromScaled (10676873539/6424368000:ℚ) (30111452430415,30264802290601)⟩,⟨powerIntervalFromScaled (1305280596068808547/1000000000000000000:ℚ) (14749559737738,14757868737518), powerIntervalFromScaled (1494020368591855381/1000000000000000000:ℚ) (17961250619264,17976500221693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27493477670573,27621914552009), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28653723047294,28793064098115)⟩,⟨powerIntervalFromScaled (1169562306988108547/1000000000000000000:ℚ) (12566858958859,12571020519261), powerIntervalFromScaled (1346846549343255381/1000000000000000000:ℚ) (15439682152512,15449403665977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (31095680104163,31258675140064), powerIntervalFromScaled (27507/16000:ℚ) (32407941125092,32584020750458)⟩,⟨powerIntervalFromScaled (1529782550347108547/1000000000000000000:ℚ) (18591833740102,18608549203370), powerIntervalFromScaled (1725942214577555381/1000000000000000000:ℚ) (22169397448399,22194989219763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (30111452430415,30264802290601), powerIntervalFromScaled (1360657997/803046000:ℚ) (31401367743200,31567388162582)⟩,⟨powerIntervalFromScaled (138333838544659933/100000000000000000:ℚ) (16053676086862,16064692026000), powerIntervalFromScaled (394713409552674547/250000000000000000:ℚ) (19468136490083,19486940388919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28653723047294,28793064098115), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29839866833736,29990581374283)⟩,⟨powerIntervalFromScaled (123756544713449933/100000000000000000:ℚ) (13646794164289,13652944370100), powerIntervalFromScaled (355293239845199547/250000000000000000:ℚ) (16698154139263,16710565441944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (32407941125092,32584020750458), powerIntervalFromScaled (14013/8000:ℚ) (33749493771966,33939205722877)⟩,⟨powerIntervalFromScaled (161298725491429933/100000000000000000:ℚ) (20085122476222,20105431333178), powerIntervalFromScaled (454008848560049547/250000000000000000:ℚ) (23877489916829,23907624847575)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31401367743200,31567388162582), powerIntervalFromScaled (21978918389/12848736000:ℚ) (32057276708288,32229835212653)⟩,⟨powerIntervalFromScaled (297467342361178869/200000000000000000:ℚ) (17844160938758,17859141859840), powerIntervalFromScaled (399261765614153077/250000000000000000:ℚ) (19796240479222,19815841212319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29839866833736,29990581374283), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30442676440001,30599255735902)⟩,⟨powerIntervalFromScaled (266237324171898869/200000000000000000:ℚ) (15178515043457,15187696631841), powerIntervalFromScaled (358497278695378077/250000000000000000:ℚ) (16918267200408,16931163418960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33749493771966,33939205722877), powerIntervalFromScaled (56571/32000:ℚ) (34431283646085,34628019458077)⟩,⟨powerIntervalFromScaled (344429862936498869/200000000000000000:ℚ) (22098366010782,22123772896839), powerIntervalFromScaled (459216371749753077/250000000000000000:ℚ) (24278047415395,24309273930740)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (21978918389/12848736000:ℚ) (32057276708288,32229835212653), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32720502364143,32899735398683)⟩,⟨powerIntervalFromScaled (763638017945644659/500000000000000000:ℚ) (18547414607001,18564025783419), powerIntervalFromScaled (102438735607120201/62500000000000000:ℚ) (20559725295754,20581210590618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30442676440001,30599255735902), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31051991461190,31214555250619)⟩,⟨powerIntervalFromScaled (682908004531294659/500000000000000000:ℚ) (15757913498491,15768301569881), powerIntervalFromScaled (91906359681720201/62500000000000000:ℚ) (17550302460065,17564614006169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (34431283646085,34628019458077), powerIntervalFromScaled (5709/3200:ℚ) (35120431276247,35324330628259)⟩,⟨powerIntervalFromScaled (882338364835494659/500000000000000000:ℚ) (22898883848908,22926393325292), powerIntervalFromScaled (117592455791970201/62500000000000000:ℚ) (25142972393519,25176588523261)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32720502364143,32899735398683), powerIntervalFromScaled (22395699263/12848736000:ℚ) (33391056458066,33577101391542)⟩,⟨powerIntervalFromScaled (783643098424641761/500000000000000000:ℚ) (19260425690242,19278729285878), powerIntervalFromScaled (13448594789942059/8000000000000000:ℚ) (21333747987835,21357185903906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31051991461190,31214555250619), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31667822005066,31836490818254)⟩,⟨powerIntervalFromScaled (700217553276991761/500000000000000000:ℚ) (16343915324128,16355555099834), powerIntervalFromScaled (12056106331311659/8000000000000000:ℚ) (18189558858372,18205335533233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (35120431276247,35324330628259), powerIntervalFromScaled (57609/32000:ℚ) (35816948094533,36028151568337)⟩,⟨powerIntervalFromScaled (903639544029841761/500000000000000000:ℚ) (23709735114182,23739415777285), powerIntervalFromScaled (15409434931378059/8000000000000000:ℚ) (26019057142002,26055137798740)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (22395699263/12848736000:ℚ) (33391056458066,33577101391542), powerIntervalFromScaled (226040897/128487360:ℚ) (34068950646131,34261945764883)⟩,⟨powerIntervalFromScaled (100460371799622453/62500000000000000:ℚ) (19983098107990,20003156183122), powerIntervalFromScaled (1723209421801812161/1000000000000000000:ℚ) (22118211921901,22143670430854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31667822005066,31836490818254), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32290178103407,32465073257670)⟩,⟨powerIntervalFromScaled (89690156468372453/62500000000000000:ℚ) (16936399065006,16949335414776), powerIntervalFromScaled (1543522171080512161/1000000000000000000:ℚ) (18835912597780,18853203848243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (35816948094533,36028151568337), powerIntervalFromScaled (3633/2000:ℚ) (36520845447089,36739494521610)⟩,⟨powerIntervalFromScaled (115622194527541203/62500000000000000:ℚ) (24530827338762,24562747673252), powerIntervalFromScaled (1970964297474512161/1000000000000000000:ℚ) (26906208258200,26944828259853)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (34068950646131,34261945764883), powerIntervalFromScaled (22812480137/12848736000:ℚ) (34754196494734,34954280996783)⟩,⟨powerIntervalFromScaled (329502815819779519/200000000000000000:ℚ) (20715338790985,20737213301095), powerIntervalFromScaled (1765423648161158421/1000000000000000000:ℚ) (22913023384573,22940570368685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32290178103407,32465073257670), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32919069713254,33100313308101)⟩,⟨powerIntervalFromScaled (293927364965299519/200000000000000000:ℚ) (17535246374043,17549523815604), powerIntervalFromScaled (1580026879292958421/1000000000000000000:ℚ) (19489242901588,19508097819201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (36520845447089,36739494521610), powerIntervalFromScaled (58647/32000:ℚ) (37232134595531,37458371641260)⟩,⟨powerIntervalFromScaled (378540711838939519/200000000000000000:ℚ) (25362070670178,25396299047974), powerIntervalFromScaled (2015832712608858421/1000000000000000000:ℚ) (27804334898383,27845568966671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (34754196494734,34954280996783), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35446805482101,35654119471339)⟩,⟨powerIntervalFromScaled (1687729406949292673/1000000000000000000:ℚ) (21457057504816,21480810299517), powerIntervalFromScaled (451928930618528379/250000000000000000:ℚ) (23718091416261,23747794666900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32919069713254,33100313308101), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33554506718130,33742221630434)⟩,⟨powerIntervalFromScaled (1504216728801292673/1000000000000000000:ℚ) (18140341838629,18156004537343), powerIntervalFromScaled (404131484595903379/250000000000000000:ℚ) (20149431849856,20169899170070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (37232134595531,37458371641260), powerIntervalFromScaled (29583/16000:ℚ) (37950826718323,38184794991812)⟩,⟨powerIntervalFromScaled (1935523217028992673/1000000000000000000:ℚ) (26203377731579,26239982410914), powerIntervalFromScaled (515195818630353379/250000000000000000:ℚ) (28713348644195,28757271403228)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35446805482101,35654119471339), powerIntervalFromScaled (23229261011/12848736000:ℚ) (36146788999753,36361473480225)⟩,⟨powerIntervalFromScaled (345602156396509831/200000000000000000:ℚ) (22208166687914,22233859509970), powerIntervalFromScaled (1850084373248172461/1000000000000000000:ℚ) (24533327657961,24565254874186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33554506718130,33742221630434), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34196498929227,34390808808475)⟩,⟨powerIntervalFromScaled (307756181117089831/200000000000000000:ℚ) (18751572820864,18768664589492), powerIntervalFromScaled (1653017906073172461/1000000000000000000:ℚ) (20816364228226,20838492329711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (37950826718323,38184794991812), powerIntervalFromScaled (11937/6400:ℚ) (38676932912119,38918776550556)⟩,⟨powerIntervalFromScaled (395682581120949831/200000000000000000:ℚ) (27054663492433,27093712617000), powerIntervalFromScaled (2105814680281272461/1000000000000000000:ℚ) (29633163378844,29679849353806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (36146788999753,36361473480225), powerIntervalFromScaled (2929706431/1606092000:ℚ) (36854158353943,37076355224211)⟩,⟨powerIntervalFromScaled (353671416601695993/200000000000000000:ℚ) (22968581302402,22996275786845), powerIntervalFromScaled (1892528361409345943/1000000000000000000:ℚ) (25358646209944,25392864997210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34196498929227,34390808808475), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34845056086556,35046085350168)⟩,⟨powerIntervalFromScaled (314665615191175993/200000000000000000:ℚ) (19368829310368,19387393608932), powerIntervalFromScaled (1689501374005045943/1000000000000000000:ℚ) (21489927388349,21513764292413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (38676932912119,38918776550556), powerIntervalFromScaled (15051/8000:ℚ) (39410464193074,39660328208937)⟩,⟨powerIntervalFromScaled (404274294849015993/200000000000000000:ℚ) (27915845148673,27957406746835), powerIntervalFromScaled (2150925659881945943/1000000000000000000:ℚ) (30563695172174,30613218788094)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (36854158353943,37076355224211), powerIntervalFromScaled (47083693333/25697472000:ℚ) (37210616229970,37436622785114)⟩,⟨powerIntervalFromScaled (1824015099077150807/1000000000000000000:ℚ) (24030689975902,24061241257579), powerIntervalFromScaled (379766215199621847/200000000000000000:ℚ) (25481932089738,25516496573685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34845056086556,35046085350168), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35171799544629,35376235395669)⟩,⟨powerIntervalFromScaled (1623104872338450807/1000000000000000000:ℚ) (20269164110405,20289927253785), powerIntervalFromScaled (338558467410721847/200000000000000000:ℚ) (21551016519274,21575009935688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (39410464193074,39660328208937), powerIntervalFromScaled (120927/64000:ℚ) (39780017662085,40033946518427)⟩,⟨powerIntervalFromScaled (2079645682990250807/1000000000000000000:ℚ) (29097523170649,29142594897647), powerIntervalFromScaled (431712689865881847/200000000000000000:ℚ) (30722137823567,30772148745701)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (47083693333/25697472000:ℚ) (37210616229970,37436622785114), powerIntervalFromScaled (4729208377/2569747200:ℚ) (37568924767044,37798776814639)⟩,⟨powerIntervalFromScaled (1844413004408680573/1000000000000000000:ℚ) (24423700584809,24455326418106), powerIntervalFromScaled (1919928767083901883/1000000000000000000:ℚ) (25895983920573,25931715736410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35171799544629,35376235395669), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35500187860086,35708061688796)⟩,⟨powerIntervalFromScaled (1640531335874580573/1000000000000000000:ℚ) (20587389790375,20608944154056), powerIntervalFromScaled (1710857254499601883/1000000000000000000:ℚ) (21887319210818,21912178731542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (39780017662085,40033946518427), powerIntervalFromScaled (60723/32000:ℚ) (40151431498114,40409461773904)⟩,⟨powerIntervalFromScaled (2101353147620180573/1000000000000000000:ℚ) (29541625383155,29588034487823), powerIntervalFromScaled (2180997263010401883/1000000000000000000:ℚ) (31189004005783,31240457705096)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (37568924767044,37798776814639), powerIntervalFromScaled (47500474207/25697472000:ℚ) (37929085355078,38162818812967)⟩,⟨powerIntervalFromScaled (372965348087345191/200000000000000000:ℚ) (24819017399322,24851733360614), powerIntervalFromScaled (1941044401469134173/1000000000000000000:ℚ) (26312482988091,26349398741807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35500187860086,35708061688796), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35830222230908,36041565522232)⟩,⟨powerIntervalFromScaled (331590609948185191/200000000000000000:ℚ) (20907082521408,20929438948644), powerIntervalFromScaled (1728919072395634173/1000000000000000000:ℚ) (22225196661181,22250933902373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (40151431498114,40409461773904), powerIntervalFromScaled (24393/12800:ℚ) (40524707056101,40786875438251)⟩,⟨powerIntervalFromScaled (424615482708745191/200000000000000000:ℚ) (29988183234332,30035946896460), powerIntervalFromScaled (2203450063997534173/1000000000000000000:ℚ) (31658476210152,31711390984238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (47500474207/25697472000:ℚ) (37929085355078,38162818812967), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38291099378913,38528750274868)⟩,⟨powerIntervalFromScaled (1885256175790488219/1000000000000000000:ℚ) (25216630607422,25250452259228), powerIntervalFromScaled (1962177836872368387/1000000000000000000:ℚ) (26731419419124,26769535704671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35830222230908,36041565522232), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36161903850836,36376748184144)⟩,⟨powerIntervalFromScaled (1675369863373488219/1000000000000000000:ℚ) (21228229395510,21251398685144), powerIntervalFromScaled (1746977627799968387/1000000000000000000:ℚ) (22564635709505,22591262242803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (40524707056101,40786875438251), powerIntervalFromScaled (30621/16000:ℚ) (40899845686189,41166188969235)⟩,⟨powerIntervalFromScaled (2144818345892788219/1000000000000000000:ℚ) (30437187091043,30486322475647), powerIntervalFromScaled (2225921706309068387/1000000000000000000:ℚ) (32130544730228,32184938863839)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38291099378913,38528750274868), powerIntervalFromScaled (47917255081/25697472000:ℚ) (38654968218355,38896572689746)⟩,⟨powerIntervalFromScaled (1905701180681352663/1000000000000000000:ℚ) (25616530525226,25651473416170), powerIntervalFromScaled (1983328932724180667/1000000000000000000:ℚ) (27152783466926,27192116866150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36161903850836,36376748184144), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36495233909401,36713610958206)⟩,⟨powerIntervalFromScaled (1692781627873652663/1000000000000000000:ℚ) (21550817639651,21574810546120), powerIntervalFromScaled (1765032759570180667/1000000000000000000:ℚ) (22905623328279,22933150680795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (40899845686189,41166188969235), powerIntervalFromScaled (123003/64000:ℚ) (41276848733764,41547403819544)⟩,⟨powerIntervalFromScaled (2166575811408952663/1000000000000000000:ℚ) (30888627435359,30939151692647), powerIntervalFromScaled (2248412045703980667/1000000000000000000:ℚ) (32605199973545,32661091738534)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (47917255081/25697472000:ℚ) (38654968218355,38896572689746), powerIntervalFromScaled (24062822759/12848736000:ℚ) (39020693248216,39266287541678)⟩,⟨powerIntervalFromScaled (77046465074829123/40000000000000000:ℚ) (26018707593719,26054787258491), powerIntervalFromScaled (2004497550132494017/1000000000000000000:ℚ) (27576565507988,27617132590575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36495233909401,36713610958206), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36830213591957,37052155123643)⟩,⟨powerIntervalFromScaled (68407527839013123/40000000000000000:ℚ) (21874834612532,21899661845883), powerIntervalFromScaled (1783084308328994017/1000000000000000000:ℚ) (23248146620219,23276586274517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (41276848733764,41547403819544), powerIntervalFromScaled (61761/32000:ℚ) (41655717539485,41930521436828)⟩,⟨powerIntervalFromScaled (87533987136465123/40000000000000000:ℚ) (31342494861867,31394425127202), powerIntervalFromScaled (2270920939647494017/1000000000000000000:ℚ) (33082432458977,33139840114237)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (39020693248216,39266287541678), powerIntervalFromScaled (9666807191/5139494400:ℚ) (39388275838357,39637896309459)⟩,⟨powerIntervalFromScaled (97331869382032717/50000000000000000:ℚ) (26423152375644,26460384334970), powerIntervalFromScaled (1012841775925214189/500000000000000000:ℚ) (28002756039004,28044573362420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36830213591957,37052155123643), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37166844079716,37392381955261)⟩,⟨powerIntervalFromScaled (86379471100737717/50000000000000000:ℚ) (22200267801502,22225940027400), powerIntervalFromScaled (900566058215314189/500000000000000000:ℚ) (23592192815232,23621556209325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (41655717539485,41930521436828), powerIntervalFromScaled (124041/64000:ℚ) (42036453439325,42315543263735)⟩,⟨powerIntervalFromScaled (110506990838377717/50000000000000000:ℚ) (31798780075067,31852133468936), powerIntervalFromScaled (1146724123639014189/500000000000000000:ℚ) (33562232814192,33621174605603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (9666807191/5139494400:ℚ) (39388275838357,39637896309459), powerIntervalFromScaled (6067803299/3212184000:ℚ) (39757717353721,40011400466643)⟩,⟨powerIntervalFromScaled (1967128337763933433/1000000000000000000:ℚ) (26829855552484,26868255313086), powerIntervalFromScaled (2046886802243976241/1000000000000000000:ℚ) (28431345673915,28474429783351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37166844079716,37392381955261), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37505126549775,37734292723481)⟩,⟨powerIntervalFromScaled (1744985161899833433/1000000000000000000:ℚ) (22527104819555,22553632659298), powerIntervalFromScaled (1819176027927776241/1000000000000000000:ℚ) (23937749267497,23968047794831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (42036453439325,42315543263735), powerIntervalFromScaled (1557/800:ℚ) (42419057764607,42702470737953)⟩,⟨powerIntervalFromScaled (2231946097860733433/1000000000000000000:ℚ) (32257473886854,32312267514836), powerIntervalFromScaled (2315993829374976241/1000000000000000000:ℚ) (34044591773191,34105085933567)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (39757717353721,40011400466643), powerIntervalFromScaled (48750816829/25697472000:ℚ) (40129019154379,40386801481581)⟩,⟨powerIntervalFromScaled (496908588368766179/250000000000000000:ℚ) (27238807921536,27278390976103), powerIntervalFromScaled (64628348976897859/31250000000000000:ℚ) (28862325141064,28906692569383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37505126549775,37734292723481), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37845062175153,38077888694373)⟩,⟨powerIntervalFromScaled (440593818270116179/250000000000000000:ℚ) (22855333402438,22882727432972), powerIntervalFromScaled (57412996516872859/31250000000000000:ℚ) (24284803452641,24316048462091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (42419057764607,42702470737953), powerIntervalFromScaled (125079/64000:ℚ) (42803531842038,43091305292245)⟩,⟨powerIntervalFromScaled (563442098640916179/250000000000000000:ℚ) (32718567214089,32774818166826), powerIntervalFromScaled (73079923385222859/31250000000000000:ℚ) (34529500173916,34591564922949)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (40129019154379,40386801481581), powerIntervalFromScaled (24479603633/12848736000:ℚ) (40502182595562,40764100817468)⟩,⟨powerIntervalFromScaled (1004077656221409271/500000000000000000:ℚ) (27650000393116,27690782220269), powerIntervalFromScaled (104467225719992827/50000000000000000:ℚ) (29295685280456,29341352548141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37845062175153,38077888694373), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38186652124818,38423171129687)⟩,⟨powerIntervalFromScaled (889879807260109271/500000000000000000:ℚ) (23184941405866,23213212159804), powerIntervalFromScaled (92762577281087827/50000000000000000:ℚ) (24633342965003,24665545760869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (42803531842038,43091305292245), powerIntervalFromScaled (62799/32000:ℚ) (43189876993745,43482048354487)⟩,⟨powerIntervalFromScaled (1137803290604359271/500000000000000000:ℚ) (33182051076240,33239776429407), powerIntervalFromScaled (118056963405087827/50000000000000000:ℚ) (35016948955935,35080602500148)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (40502182595562,40764100817468), powerIntervalFromScaled (49167597703/25697472000:ℚ) (40877209027701,41143299932375)⟩,⟨powerIntervalFromScaled (1014345546871550697/500000000000000000:ℚ) (28063423987842,28105420052112), powerIntervalFromScaled (1055299356341233289/500000000000000000:ℚ) (29731417041103,29778400656204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38186652124818,38423171129687), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38529897563719,38770141286889)⟩,⟨powerIntervalFromScaled (898569023334350697/500000000000000000:ℚ) (23515916802835,23545074768474), powerIntervalFromScaled (936641424066933289/500000000000000000:ℚ) (24983355515020,25016527357019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (43189876993745,43482048354487), powerIntervalFromScaled (126117/64000:ℚ) (43578094537308,43874701347706)⟩,⟨powerIntervalFromScaled (1148730266780700697/500000000000000000:ℚ) (33647916593110,33707133407389), powerIntervalFromScaled (1191869427107783289/500000000000000000:ℚ) (35506929158219,35572189690916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (40877209027701,41143299932375), powerIntervalFromScaled (2468799407/1284873600:ℚ) (41254099796465,41524400279296)⟩,⟨powerIntervalFromScaled (256155197228964859/125000000000000000:ℚ) (28479069834006,28522295585795), powerIntervalFromScaled (2131869632623175457/1000000000000000000:ℚ) (30169511478468,30217827936556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38529897563719,38770141286889), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38874799652816,39118800419191)⟩,⟨powerIntervalFromScaled (226813803929189859/125000000000000000:ℚ) (23848247680995,23878303302337), powerIntervalFromScaled (1891309646612675457/1000000000000000000:ℚ) (25334828926665,25368981029932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (43578094537308,43874701347706), powerIntervalFromScaled (31659/16000:ℚ) (43968185785797,44269265690113)⟩,⟨powerIntervalFromScaled (289916266099052359/125000000000000000:ℚ) (34116154982616,34176880303668), powerIntervalFromScaled (2406356173704875457/1000000000000000000:ℚ) (35999431916962,36066317618179)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (233/256:ℚ) (8144656701574,8152327609301)⟩ ![
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (41254099796465,41524400279296), powerIntervalFromScaled (98960366717/51394944000:ℚ) (41443244726310,41715663867442)⟩,⟨powerIntervalFromScaled (2078390147473235531/1000000000000000000:ℚ) (29071901576019,29116896444833), powerIntervalFromScaled (4167935942046279/1953125000000000:ℚ) (30213152364668,30261602102917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38874799652816,39118800419191), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39047872302905,39293763741477)⟩,⟨powerIntervalFromScaled (1840460133108335531/1000000000000000000:ℚ) (24347383287873,24378799734280), powerIntervalFromScaled (59118537179099839/31250000000000000:ℚ) (25344277943798,25378456498678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (43968185785797,44269265690113), powerIntervalFromScaled (253791/128000:ℚ) (44163934458498,44467265059147)⟩,⟨powerIntervalFromScaled (2349798746406435531/1000000000000000000:ℚ) (34771883973024,34834737508327), powerIntervalFromScaled (75285728796818589/31250000000000000:ℚ) (36060270864854,36127358005967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8144656701574,8152327609301), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (98960366717/51394944000:ℚ) (41443244726310,41715663867442), powerIntervalFromScaled (49584378577/25697472000:ℚ) (41632856242799,41907403306182)⟩,⟨powerIntervalFromScaled (2088721139504032367/1000000000000000000:ℚ) (29282936054524,29328564947913), powerIntervalFromScaled (1072292769519200797/500000000000000000:ℚ) (30432367950689,30481488561281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39047872302905,39293763741477), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39221359549111,39469149775582)⟩,⟨powerIntervalFromScaled (1849183897163532367/1000000000000000000:ℚ) (24515911223696,24547790511622), powerIntervalFromScaled (950380092989200797/500000000000000000:ℚ) (25519704509243,25554375081662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (44163934458498,44467265059147), powerIntervalFromScaled (25431/12800:ℚ) (44360152047805,44665742795144)⟩,⟨powerIntervalFromScaled (2360790112722832367/1000000000000000000:ℚ) (35009395749889,35073024599505), powerIntervalFromScaled (1210209743967300797/500000000000000000:ℚ) (36306740847600,36374645583856)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (235/256:ℚ) (8297835393808,8304940711657)⟩ ![
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (41632856242799,41907403306182), powerIntervalFromScaled (99377147591/51394944000:ℚ) (41822934512816,42099618775729)⟩,⟨powerIntervalFromScaled (2099055765167051767/1000000000000000000:ℚ) (29494524361048,29540791162230), powerIntervalFromScaled (215519195881096107/100000000000000000:ℚ) (30652165945439,30701961515253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39221359549111,39469149775582), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39395261535446,39644958676974)⟩,⟨powerIntervalFromScaled (1857906095798251767/1000000000000000000:ℚ) (24684773918957,24717118656262), powerIntervalFromScaled (190972594893546107/100000000000000000:ℚ) (25695486909162,25730652254922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (44360152047805,44665742795144), powerIntervalFromScaled (254829/128000:ℚ) (44556838716598,44864699074043)⟩,⟨powerIntervalFromScaled (2371785345667651767/1000000000000000000:ℚ) (35247499142854,35311907589471), powerIntervalFromScaled (243169998864236107/100000000000000000:ℚ) (36553833153962,36622559991703)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8297835393808,8304940711657), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (99377147591/51394944000:ℚ) (41822934512816,42099618775729), powerIntervalFromScaled (24896384507/12848736000:ℚ) (42013479702956,42292310455983)⟩,⟨powerIntervalFromScaled (2109394009948639121/1000000000000000000:ℚ) (29706665422914,29753574013324), powerIntervalFromScaled (135362652879622853/62500000000000000:ℚ) (30872545271277,30923019885619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39395261535446,39644958676974), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39569578405678,39821190600863)⟩,⟨powerIntervalFromScaled (1866626712211639121/1000000000000000000:ℚ) (24853969922640,24886782711633), powerIntervalFromScaled (119918153785122853/62500000000000000:ℚ) (25871623665577,25907286534926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (44556838716598,44864699074043), powerIntervalFromScaled (63837/32000:ℚ) (44753994627480,45064134071490)⟩,⟨powerIntervalFromScaled (2382784430326839121/1000000000000000000:ℚ) (35486193086868,35551385411279), powerIntervalFromScaled (152686550476541603/62500000000000000:ℚ) (36801546713476,36871100157375)⟩⟩]))

private theorem firstRRRRLRLChecked : firstRRRRLRL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (237/256:ℚ) (8452560149075,8459081049577)⟩ ![
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (42013479702956,42292310455983), powerIntervalFromScaled (19958785693/10278988800:ℚ) (42204491979525,42485478526540)⟩,⟨powerIntervalFromScaled (2119735859415851287/1000000000000000000:ℚ) (29919358173598,29966912432888), powerIntervalFromScaled (68013030791951137/31250000000000000:ℚ) (31093504856663,31144662599265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39569578405678,39821190600863), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39744310303330,39997845702199)⟩,⟨powerIntervalFromScaled (1875345729688051287/1000000000000000000:ℚ) (25023497790320,25056781227762), powerIntervalFromScaled (7529897276985689/3906250000000000:ℚ) (26048113307045,26084276444682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (44753994627480,45064134071490), powerIntervalFromScaled (255867/128000:ℚ) (44951619942782,45264047962835)⟩,⟨powerIntervalFromScaled (2393787351868251287/1000000000000000000:ℚ) (35725476522521,35791457003624), powerIntervalFromScaled (19174015070093253/7812500000000000:ℚ) (37049880461264,37120265014324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8452560149075,8459081049577), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (19958785693/10278988800:ℚ) (42204491979525,42485478526540), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42395971508539,42679123166684)⟩,⟨powerIntervalFromScaled (2130081299216231053/1000000000000000000:ℚ) (30132601552666,30180805358702), powerIntervalFromScaled (87481422448694453/40000000000000000:ℚ) (31315043636095,31366888589113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39744310303330,39997845702199), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39919457371687,40174924135674)⟩,⟨powerIntervalFromScaled (1884063131596731053/1000000000000000000:ℚ) (25193356084094,25227112761203), powerIntervalFromScaled (77464626324654453/40000000000000000:ℚ) (26224954368620,26261620513688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (44951619942782,45264047962835), powerIntervalFromScaled (128193/64000:ℚ) (45149714824560,45464440923137)⟩,⟨powerIntervalFromScaled (2404794095541931053/1000000000000000000:ℚ) (35965348396005,36032121310803), powerIntervalFromScaled (98622693474506453/40000000000000000:ℚ) (37298833338013,37370053501561)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (239/256:ℚ) (8608833327614,8614750824938)⟩ ![
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42395971508539,42679123166684), powerIntervalFromScaled (100210709339/51394944000:ℚ) (42587918455727,42873244555394)⟩,⟨powerIntervalFromScaled (1070215157538233339/500000000000000000:ℚ) (30346394505697,30395251734559), powerIntervalFromScaled (13735363489900171/6250000000000000:ℚ) (31537160550026,31589696794036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39919457371687,40174924135674), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40095019753791,40352426055723)⟩,⟨powerIntervalFromScaled (946389450695633339/500000000000000000:ℚ) (25363543372525,25397775874972), powerIntervalFromScaled (3039962981901449/1562500000000000:ℚ) (26402145391749,26439317277840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (45149714824560,45464440923137), powerIntervalFromScaled (51381/25600:ℚ) (45348279434597,45665313127166)⟩,⟨powerIntervalFromScaled (1207902323339283339/500000000000000000:ℚ) (36205807659036,36273377282633), powerIntervalFromScaled (15480406347257671/6250000000000000:ℚ) (37548404289885,37620464563569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8608833327614,8614750824938), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (100210709339/51394944000:ℚ) (42587918455727,42873244555394), powerIntervalFromScaled (784524217/401523000:ℚ) (42780332986531,43067842871343)⟩,⟨powerIntervalFromScaled (430156578560470717/200000000000000000:ℚ) (30560735984226,30610250510206), powerIntervalFromScaled (1104142380806298417/500000000000000000:ℚ) (31759854544822,31813086158818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40095019753791,40352426055723), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40270997592443,40530351616525)⟩,⟨powerIntervalFromScaled (380298604521750717/200000000000000000:ℚ) (25534058230566,25568769138480), powerIntervalFromScaled (977267818065398417/500000000000000000:ℚ) (26579684924243,26617365279397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (45348279434597,45665313127166), powerIntervalFromScaled (16089/8000:ℚ) (45547313934405,45866664749399)⟩,⟨powerIntervalFromScaled (485363798137870717/200000000000000000:ℚ) (36446853268813,36515223874414), powerIntervalFromScaled (1244083474709098417/500000000000000000:ℚ) (37798592268482,37871497150272)⟩⟩]))

private theorem firstRRRRLRRChecked : firstRRRRLRR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split firstRRRRLRL firstRRRRLRR

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRRLRLChecked firstRRRRLRRChecked

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (241/256:ℚ) (8766657273385,8771952224245)⟩ ![
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (42780332986531,43067842871343), powerIntervalFromScaled (100627490213/51394944000:ℚ) (42973215266108,43262918292900)⟩,⟨powerIntervalFromScaled (432227803655443119/200000000000000000:ℚ) (30775624945663,30825800641262), powerIntervalFromScaled (2218915355756164937/1000000000000000000:ℚ) (31983124572675,32037055634065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40270997592443,40530351616525), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40447391030206,40708700972004)⟩,⟨powerIntervalFromScaled (382041095773683119/200000000000000000:ℚ) (25704899239485,25740091127456), powerIntervalFromScaled (1963493623666564937/1000000000000000000:ℚ) (26757571520180,26795763066888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (45547313934405,45866664749399), powerIntervalFromScaled (257943/128000:ℚ) (45746818485225,46068495964026)⟩,⟨powerIntervalFromScaled (487567422612923119/200000000000000000:ℚ) (36688484187943,36757660046853), powerIntervalFromScaled (2499473122868764937/1000000000000000000:ℚ) (38049396230773,38123150216957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8766657273385,8771952224245), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (100627490213/51394944000:ℚ) (42973215266108,43262918292900), powerIntervalFromScaled (2016717613/1027898880:ℚ) (43166565459333,43458470998129)⟩,⟨powerIntervalFromScaled (2171498677462104927/1000000000000000000:ℚ) (30991060353240,31041901089171), powerIntervalFromScaled (445909985150109387/200000000000000000:ℚ) (32206969591543,32261604176151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40447391030206,40708700972004), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40624200209404,40887474275830)⟩,⟨powerIntervalFromScaled (1918916253871904927/1000000000000000000:ℚ) (25876064986819,25911740423894), powerIntervalFromScaled (394490050704129387/200000000000000000:ℚ) (26935803739862,26974509195062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (45746818485225,46068495964026), powerIntervalFromScaled (129231/64000:ℚ) (45946793248029,46270806944950)⟩,⟨powerIntervalFromScaled (2448858999373804927/1000000000000000000:ℚ) (36930699384402,37000684766024), powerIntervalFromScaled (502156704086529387/200000000000000000:ℚ) (38300815139055,38375422724236)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (243/256:ℚ) (8926034314321,8930687418870)⟩ ![
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (43166565459333,43458470998129), powerIntervalFromScaled (101044271087/51394944000:ℚ) (43360383730793,43654501164795)⟩,⟨powerIntervalFromScaled (218186185639474897/100000000000000000:ℚ) (31207041175948,31258550821129), powerIntervalFromScaled (2240188456613637711/1000000000000000000:ℚ) (32431388565095,32486730747155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40624200209404,40887474275830), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40801425272125,41066671681420)⟩,⟨powerIntervalFromScaled (192762533140184897/100000000000000000:ℚ) (26047554066291,26083715615983), powerIntervalFromScaled (1981405508276137711/1000000000000000000:ℚ) (27114380149739,27153602224820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (45946793248029,46270806944950), powerIntervalFromScaled (258981/128000:ℚ) (46147238383520,46473597865786)⟩,⟨powerIntervalFromScaled (245988463526434897/100000000000000000:ℚ) (37173497831469,37244297003303), powerIntervalFromScaled (2522098126712737711/1000000000000000000:ℚ) (38552847960882,38628313637975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8926034314321,8930687418870), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (101044271087/51394944000:ℚ) (43360383730793,43654501164795), powerIntervalFromScaled (25313165381/12848736000:ℚ) (43554670244799,43851008970360)⟩,⟨powerIntervalFromScaled (1096114270594193219/500000000000000000:ℚ) (31423566388453,31475748810010), powerIntervalFromScaled (2250830933444335151/1000000000000000000:ℚ) (32656380462640,32712434314791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40801425272125,41066671681420), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40979066360217,41246293341935)⟩,⟨powerIntervalFromScaled (968166347660793219/500000000000000000:ℚ) (26219365077762,26256015298045), powerIntervalFromScaled (1990359370601835151/1000000000000000000:ℚ) (27293299322345,27333040723146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (46147238383520,46473597865786), powerIntervalFromScaled (519/256:ℚ) (46348154052134,46676868899863)⟩,⟨powerIntervalFromScaled (1235457003230543219/500000000000000000:ℚ) (37416878507676,37488495735318), powerIntervalFromScaled (2533416926394635151/1000000000000000000:ℚ) (38805493669019,38881821929250)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (245/256:ℚ) (9086966762566,9090958565279)⟩ ![
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (43554670244799,43851008970360), powerIntervalFromScaled (101461051961/51394944000:ℚ) (43749425165375,44047994591986)⟩,⟨powerIntervalFromScaled (2202598718031952449/1000000000000000000:ℚ) (31640634971059,31693494034324), powerIntervalFromScaled (2261477341422050761/1000000000000000000:ℚ) (32881944259065,32938713852355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40979066360217,41246293341935), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41157123615297,41426339410290)⟩,⟨powerIntervalFromScaled (1945038329573752449/1000000000000000000:ℚ) (26391496627147,26428638070464), powerIntervalFromScaled (1999311823252450761/1000000000000000000:ℚ) (27472559836253,27512823263064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (46348154052134,46676868899863), powerIntervalFromScaled (260019/128000:ℚ) (46549540414038,46880620220227)⟩,⟨powerIntervalFromScaled (2481947098765452449/1000000000000000000:ℚ) (37660840396748,37733279943889), powerIntervalFromScaled (2544739904246150761/1000000000000000000:ℚ) (39058751241394,39135946574297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9086966762566,9090958565279), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (101461051961/51394944000:ℚ) (43749425165375,44047994591986), powerIntervalFromScaled (50834721199/25697472000:ℚ) (43944648656269,44245458206536)⟩,⟨powerIntervalFromScaled (1106486186594320109/500000000000000000:ℚ) (31858245909630,31911785478138), powerIntervalFromScaled (1136063832902897373/500000000000000000:ℚ) (33108078934776,33165568338655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41157123615297,41426339410290), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41335597178743,41606810039146)⟩,⟨powerIntervalFromScaled (976871109090420109/500000000000000000:ℚ) (26563947326386,26601582539645), powerIntervalFromScaled (1004131424533397373/500000000000000000:ℚ) (27652160275994,27692948423557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (46549540414038,46880620220227), powerIntervalFromScaled (130269/64000:ℚ) (46751397629137,47084851999639)⟩,⟨powerIntervalFromScaled (1246491949027470109/500000000000000000:ℚ) (37905382487557,37978648615982), powerIntervalFromScaled (1278033522558047373/500000000000000000:ℚ) (39312619661034,39390686554450)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (247/256:ℚ) (9249456914710,9252767805257)⟩ ![
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (43944648656269,44245458206536), powerIntervalFromScaled (20375566567/10278988800:ℚ) (44140340880949,44443399990578)⟩,⟨powerIntervalFromScaled (2223349492995873367/1000000000000000000:ℚ) (32076398195538,32130622131026), powerIntervalFromScaled (1141390945967062467/500000000000000000:ℚ) (33334783475648,33392996757969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41335597178743,41606810039146), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41514487191700,41787705380915)⟩,⟨powerIntervalFromScaled (1962444345243273367/1000000000000000000:ℚ) (26736715793352,26774847317934), powerIntervalFromScaled (1008606215483912467/500000000000000000:ℚ) (27832099232012,27873414789521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (46751397629137,47084851999639), powerIntervalFromScaled (261057/128000:ℚ) (46953725857068,47289564410579)⟩,⟨powerIntervalFromScaled (2504024390282673367/1000000000000000000:ℚ) (38150503774072,38224600743659), powerIntervalFromScaled (1283699166967112467/500000000000000000:ℚ) (39567097916029,39646040856100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9249456914710,9252767805257), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (20375566567/10278988800:ℚ) (44140340880949,44443399990578), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44336502002605,44641820120379)⟩,⟨powerIntervalFromScaled (2233730063864229311/1000000000000000000:ℚ) (32295090825598,32350002988006), powerIntervalFromScaled (229344000522296801/100000000000000000:ℚ) (33562056872939,33620998099951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41514487191700,41787705380915), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41693793795082,41969025587760)⟩,⟨powerIntervalFromScaled (1971144694939329311/1000000000000000000:ℚ) (26909800651809,26948431023563), powerIntervalFromScaled (202616055196106801/100000000000000000:ℚ) (28012375300591,28054220951692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (46953725857068,47289564410579), powerIntervalFromScaled (32697/16000:ℚ) (47156525257207,47494757625242)⟩,⟨powerIntervalFromScaled (2515068561476129311/1000000000000000000:ℚ) (38396203255298,38471135324014), powerIntervalFromScaled (257873375570926801/100000000000000000:ℚ) (39822184999452,39902008470624)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (249/256:ℚ) (9413507052021,9416117266125)⟩ ![
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44336502002605,44641820120379), powerIntervalFromScaled (102294613709/51394944000:ℚ) (44533132184149,44840718771916)⟩,⟨powerIntervalFromScaled (17952912578214799/8000000000000000:ℚ) (32514322802009,32569927049479), powerIntervalFromScaled (2304101991167057823/1000000000000000000:ℚ) (33789898123271,33849571359622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41693793795082,41969025587760), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41873517129568,42150770811596)⟩,⟨powerIntervalFromScaled (15838746012196399/8000000000000000:ℚ) (27083200531348,27122332280598), powerIntervalFromScaled (2035107195135057823/1000000000000000000:ℚ) (28192987083814,28235365506609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (47156525257207,47494757625242), powerIntervalFromScaled (52419/25600:ℚ) (47359795988666,47700431815548)⟩,⟨powerIntervalFromScaled (20208931181896399/8000000000000000:ℚ) (38642479935233,38718251359136), powerIntervalFromScaled (2590073295530257823/1000000000000000000:ℚ) (40077879909354,40158588394371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9413507052021,9416117266125), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (102294613709/51394944000:ℚ) (44533132184149,44840718771916), powerIntervalFromScaled (51251502073/25697472000:ℚ) (44730231588221,45040096120866)⟩,⟨powerIntervalFromScaled (2254501504788877449/1000000000000000000:ℚ) (32734093132300,32790393321171), powerIntervalFromScaled (2314767835337243851/1000000000000000000:ℚ) (34018306228535,34078715537266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41873517129568,42150770811596), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42053657335607,42332941204094)⟩,⟨powerIntervalFromScaled (1988539999330777449/1000000000000000000:ℚ) (27256914067329,27296549718876), powerIntervalFromScaled (2044052343660043851/1000000000000000000:ℚ) (28373933189500,28416847056543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (47359795988666,47700431815548), powerIntervalFromScaled (131307/64000:ℚ) (47563538210294,47906587153133)⟩,⟨powerIntervalFromScaled (2537167885240577449/1000000000000000000:ℚ) (38889332822815,38965947856055), powerIntervalFromScaled (2601416938563943851/1000000000000000000:ℚ) (40334181648674,40415779628577)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (251/256:ℚ) (9579119440673,9581009060955)⟩ ![
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (44730231588221,45040096120866), powerIntervalFromScaled (102711394583/51394944000:ℚ) (44927800377181,45239952342618)⟩,⟨powerIntervalFromScaled (452978469605453121/200000000000000000:ℚ) (32954400829279,33011400814091), powerIntervalFromScaled (1162718761690450909/500000000000000000:ℚ) (34247280195857,34308429638402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42053657335607,42332941204094), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42234214553417,42515536916674)⟩,⟨powerIntervalFromScaled (399446984553173121/200000000000000000:ℚ) (27430939900832,27471081973952), powerIntervalFromScaled (1026497990393250909/500000000000000000:ℚ) (28555212231128,28598664209430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (47563538210294,47906587153133), powerIntervalFromScaled (263133/128000:ℚ) (47767752080680,48113223809356)⟩,⟨powerIntervalFromScaled (509644602046913121/200000000000000000:ℚ) (39136760931873,39214223826686), powerIntervalFromScaled (1306382335027350909/500000000000000000:ℚ) (40591089225202,40673581179326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9579119440673,9581009060955), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (102711394583/51394944000:ℚ) (44927800377181,45239952342618), powerIntervalFromScaled (5145989251/2569747200:ℚ) (45125838713120,45440287612264)⟩,⟨powerIntervalFromScaled (142205411793060261/62500000000000000:ℚ) (33175244910955,33232948544442), powerIntervalFromScaled (2336111041021146463/1000000000000000000:ℚ) (34476819037538,34538712673721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42234214553417,42515536916674), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42415188922985,42698558100514)⟩,⟨powerIntervalFromScaled (125370500394535261/62500000000000000:ℚ) (27605276678583,27645927687033), powerIntervalFromScaled (2061938089846146463/1000000000000000000:ℚ) (28736822827818,28780815578846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (47767752080680,48113223809356), powerIntervalFromScaled (65913/32000:ℚ) (47972437758155,48320341955299)⟩,⟨powerIntervalFromScaled (159955109939929011/62500000000000000:ℚ) (39384763281076,39463078287785), powerIntervalFromScaled (2624116475324646463/1000000000000000000:ℚ) (40848601651549,40931992057523)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (253/256:ℚ) (9746296331958,9747445288778)⟩ ![
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (45125838713120,45440287612264), powerIntervalFromScaled (103128175457/51394944000:ℚ) (45324346757853,45641102104610)⟩,⟨powerIntervalFromScaled (1142842106770896859/500000000000000000:ℚ) (33396624400510,33455035533606), powerIntervalFromScaled (469357674811248001/200000000000000000:ℚ) (34706921771002,34769563659036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42415188922985,42698558100514), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42596580584071,42882004906547)⟩,⟨powerIntervalFromScaled (1007309617264146859/500000000000000000:ℚ) (27779923052918,27821085504935), powerIntervalFromScaled (414175730849988001/200000000000000000:ℚ) (28918763604248,28963299783925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (47972437758155,48320341955299), powerIntervalFromScaled (264171/128000:ℚ) (48177595400789,48527941761767)⟩,⟨powerIntervalFromScaled (1285172059022646859/500000000000000000:ℚ) (39633338893898,39712510260912), powerIntervalFromScaled (527094467954388001/200000000000000000:ℚ) (41106717945076,41191011278820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9746296331958,9747445288778), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (45324346757853,45641102104610), powerIntervalFromScaled (51668282947/25697472000:ℚ) (45523324672925,45842395994168)⟩,⟨powerIntervalFromScaled (114804260471130891/50000000000000000:ℚ) (33618538326225,33677660808056), powerIntervalFromScaled (1178734754179114149/500000000000000000:ℚ) (34937587418729,35000981615212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42596580584071,42882004906547), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42778389676205,43065877485462)⟩,⟨powerIntervalFromScaled (101165429602220891/50000000000000000:ℚ) (27954877681718,27996554080023), powerIntervalFromScaled (1039908828743814149/500000000000000000:ℚ) (29101033190607,29146115449315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (48177595400789,48527941761767), powerIntervalFromScaled (26469/12800:ℚ) (48383225166393,48736023399289)⟩,⟨powerIntervalFromScaled (129070503685810891/50000000000000000:ℚ) (39882486798550,39962518772367), powerIntervalFromScaled (1323416124435164149/500000000000000000:ℚ) (41365437127852,41450637863573)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (255/256:ℚ) (9915039962508,9915428034788)⟩ ![
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (45523324672925,45842395994168), powerIntervalFromScaled (103544956331/51394944000:ℚ) (45722772619609,46044169455162)⟩,⟨powerIntervalFromScaled (576622390809373007/250000000000000000:ℚ) (33840985721435,33900823399324), powerIntervalFromScaled (1184077214936714031/500000000000000000:ℚ) (35168815008221,35232965568135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42778389676205,43065877485462), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42960616338692,43250175987708)⟩,⟨powerIntervalFromScaled (507999015891373007/250000000000000000:ℚ) (28130139228356,28172332070156), powerIntervalFromScaled (1044377541564014031/500000000000000000:ℚ) (29283630222556,29329261205136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (48383225166393,48736023399289), powerIntervalFromScaled (265209/128000:ℚ) (48589327212524,48944587038122)⟩,⟨powerIntervalFromScaled (648119903146073007/250000000000000000:ℚ) (40132206027949,40213102853146), powerIntervalFromScaled (1329098094084714031/500000000000000000:ℚ) (41624758226631,41710870836823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915039962508,9915428034788), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (45722772619609,46044169455162), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45922690758910,46246422661530)⟩,⟨powerIntervalFromScaled (1158448630980337231/500000000000000000:ℚ) (34063965624475,34124522343937), powerIntervalFromScaled (594710781155233837/250000000000000000:ℚ) (35400603571938,35465514548648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42960616338692,43250175987708), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43143260710609,43434900563487)⟩,⟨powerIntervalFromScaled (1020340816934487231/500000000000000000:ℚ) (28305706361653,28348418138642), powerIntervalFromScaled (524422728704158837/250000000000000000:ℚ) (29466553341149,29512735686901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (48589327212524,48944587038122), powerIntervalFromScaled (519/250:ℚ) (48795901696479,49153632848245)⟩,⟨powerIntervalFromScaled (1301776360626087231/500000000000000000:ℚ) (40382495619670,40464261538912), powerIntervalFromScaled (667391035823108837/250000000000000000:ℚ) (41884680272766,41971709228209)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T0Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T0Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19589068013,20157456410), powerIntervalFromScaled (51813019/171316480:ℚ) (737555434563,746428597321)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (523416641681558421/1000000000000000000:ℚ) (3884044301524,3889363212756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (466769703841,473377589280)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (528225605438,535399641366)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (737555434563,746428597321), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1548683961640,1561991145809)⟩,⟨powerIntervalFromScaled (22965074275403703/62500000000000000:ℚ) (2316400064720,2321307723608), powerIntervalFromScaled (649164596075455381/1000000000000000000:ℚ) (5319641876583,5324502786833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (466769703841,473377589280), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1129748061232,1141105308624)⟩,⟨powerIntervalFromScaled (25595610757809953/62500000000000000:ℚ) (2714033436982,2719160121348), powerIntervalFromScaled (676243169147655381/1000000000000000000:ℚ) (5646889543321,5651561236664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (528225605438,535399641366), powerIntervalFromScaled (1557/4000:ℚ) (1278493117111,1290613216243)⟩,⟨powerIntervalFromScaled (24661186335191203/62500000000000000:ℚ) (2570517465060,2575575528891), powerIntervalFromScaled (670097578987955381/1000000000000000000:ℚ) (5572079884091,5576797310356)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1548683961640,1561991145809), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2077352739394,2092381800880)⟩,⟨powerIntervalFromScaled (511775048644518643/1000000000000000000:ℚ) (3758496768332,3763822705977), powerIntervalFromScaled (40694832795552123/62500000000000000:ℚ) (5343034005077,5347882335428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1129748061232,1141105308624), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1580977197402,1594410916821)⟩,⟨powerIntervalFromScaled (561572137050418643/1000000000000000000:ℚ) (4304515134680,4309768771394), powerIntervalFromScaled (43313182173102123/62500000000000000:ℚ) (5852594085279,5857132693690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1278493117111,1290613216243), powerIntervalFromScaled (3633/8000:ℚ) (1789132050365,1803311040463)⟩,⟨powerIntervalFromScaled (540682124686218643/1000000000000000000:ℚ) (4072619293973,4077916674200), powerIntervalFromScaled (42383525573858373/62500000000000000:ℚ) (5669999095651,5674656370927)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2077352739394,2092381800880), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2373395864091,2389106201561)⟩,⟨powerIntervalFromScaled (141304698630655219/250000000000000000:ℚ) (4345409338150,4350653357590), powerIntervalFromScaled (158984907383585657/250000000000000000:ℚ) (5162072901297,5167014640278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1580977197402,1594410916821), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1837576520541,1851912461313)⟩,⟨powerIntervalFromScaled (154734542136855219/250000000000000000:ℚ) (4961719177096,4966753616100), powerIntervalFromScaled (171394295933385657/250000000000000000:ℚ) (5761111613547,5765710721747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1789132050365,1803311040463), powerIntervalFromScaled (1557/3200:ℚ) (2079515791436,2094550502774)⟩,⟨powerIntervalFromScaled (148668591100330219/250000000000000000:ℚ) (4680157010454,4685301828616), powerIntervalFromScaled (166190424609310657/250000000000000000:ℚ) (5507382576126,5512138382799)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2373395864091,2389106201561), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458)⟩,⟨powerIntervalFromScaled (71394745596007621/125000000000000000:ℚ) (4412272613108,4417499710996), powerIntervalFromScaled (25659863124773299/40000000000000000:ℚ) (5228099103244,5233007807240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1837576520541,1851912461313), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119)⟩,⟨powerIntervalFromScaled (78605220137745121/125000000000000000:ℚ) (5078123975657,5083105951009), powerIntervalFromScaled (27803140498973299/40000000000000000:ℚ) (5878119463687,5882640821109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2079515791436,2094550502774), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (75116298340895121/125000000000000000:ℚ) (4752255886543,4757374717013), powerIntervalFromScaled (26835383415393299/40000000000000000:ℚ) (5581642452642,5586354113643)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3030075184669,3046716599890)⟩,⟨powerIntervalFromScaled (286216794614820029/500000000000000000:ℚ) (4426675575007,4431898835185), powerIntervalFromScaled (642407408734337229/1000000000000000000:ℚ) (5238946577737,5243849738648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2414043751815,2429833868657)⟩,⟨powerIntervalFromScaled (317060931176470029/500000000000000000:ℚ) (5140532204105,5145484457078), powerIntervalFromScaled (699978603345937229/1000000000000000000:ℚ) (5938752901552,5943232639351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (8823/16000:ℚ) (2731881936345,2748191319823)⟩,⟨powerIntervalFromScaled (301143058618170029/500000000000000000:ℚ) (4767926072789,4773039044861), powerIntervalFromScaled (672129643115737229/1000000000000000000:ℚ) (5596781161129,5601483646588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3030075184669,3046716599890), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3391148713663,3408012726148)⟩,⟨powerIntervalFromScaled (569051395790351899/1000000000000000000:ℚ) (4388519975860,4393753254023), powerIntervalFromScaled (19958707760721111/31250000000000000:ℚ) (5194584119053,5199509743331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2414043751815,2429833868657), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2734390581379,2750703359977)⟩,⟨powerIntervalFromScaled (634782332407451899/1000000000000000000:ℚ) (5148355544223,5153303993701), powerIntervalFromScaled (21883805988389861/31250000000000000:ℚ) (5942510979379,5946988108026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2731881936345,2748191319823), powerIntervalFromScaled (4671/8000:ℚ) (3094406317435,3111101213465)⟩,⟨powerIntervalFromScaled (598742547058651899/1000000000000000000:ℚ) (4727002131784,4732130246135), powerIntervalFromScaled (20890561661733611/31250000000000000:ℚ) (5552659726741,5557388788318)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3391148713663,3408012726148), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3774320577645,3791227896782)⟩,⟨powerIntervalFromScaled (561019350019736277/1000000000000000000:ℚ) (4298326746756,4303581789989), powerIntervalFromScaled (630319456578325311/1000000000000000000:ℚ) (5095565377164,5100539157028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2734390581379,2750703359977), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3076446297243,3093126885794)⟩,⟨powerIntervalFromScaled (630829451118536277/1000000000000000000:ℚ) (5101589275949,5106560205186), powerIntervalFromScaled (695995269806725311/1000000000000000000:ℚ) (5889448432899,5893962082389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3094406317435,3111101213465), powerIntervalFromScaled (9861/16000:ℚ) (3481497823415,3498389156682)⟩,⟨powerIntervalFromScaled (590303224029736277/1000000000000000000:ℚ) (4629987675789,4635149630729), powerIntervalFromScaled (659993696201125311/1000000000000000000:ℚ) (5449772827968,5454561885742)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3774320577645,3791227896782), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4179787037504,4196545920964)⟩,⟨powerIntervalFromScaled (137086937540581503/250000000000000000:ℚ) (4157242945872,4162526521226), powerIntervalFromScaled (308670874734914671/500000000000000000:ℚ) (4943035039705,4948077534143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3076446297243,3093126885794), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3440423289246,3457303552715)⟩,⟨powerIntervalFromScaled (155567996746806503/250000000000000000:ℚ) (5000809074818,5005826331966), powerIntervalFromScaled (343564588755014671/500000000000000000:ℚ) (5780173497332,5784760171560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3481497823415,3498389156682), powerIntervalFromScaled (519/800:ℚ) (3893396807827,3910280343082)⟩,⟨powerIntervalFromScaled (144243576987631503/250000000000000000:ℚ) (4478064393360,4483273409917), powerIntervalFromScaled (323312012446414671/500000000000000000:ℚ) (5289256376571,5294133405410)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4179787037504,4196545920964), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5058351549933,5074190476751)⟩,⟨powerIntervalFromScaled (15188895758191259/31250000000000000:ℚ) (3485678459800,3490998457032), powerIntervalFromScaled (620388404088879289/1000000000000000000:ℚ) (4978711677740,4983738702263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3440423289246,3457303552715), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4234946541442,4251670886308)⟩,⟨powerIntervalFromScaled (8879634739162817/15625000000000000:ℚ) (4380019379492,4385254824314), powerIntervalFromScaled (694324778914679289/1000000000000000000:ℚ) (5868810241860,5873337909402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3893396807827,3910280343082), powerIntervalFromScaled (5709/8000:ℚ) (4792528697648,4808725886660)⟩,⟨powerIntervalFromScaled (8009236301112817/15625000000000000:ℚ) (3767255152066,3772580794131), powerIntervalFromScaled (649027427056579289/1000000000000000000:ℚ) (5317999918807,5322861706495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5058351549933,5074190476751), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083)⟩,⟨powerIntervalFromScaled (433093734156178597/1000000000000000000:ℚ) (2945154768679,2950369096208), powerIntervalFromScaled (283469419227285033/500000000000000000:ℚ) (4364740475871,4369979754996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4234946541442,4251670886308), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5119493492060,5135240837556)⟩,⟨powerIntervalFromScaled (523797998308878597/1000000000000000000:ℚ) (3888178966903,3893497545799), powerIntervalFromScaled (324639669651835033/500000000000000000:ℚ) (5321015513168,5325875688804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4792528697648,4808725886660), powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536)⟩,⟨powerIntervalFromScaled (456515942310878597/1000000000000000000:ℚ) (3180703639212,3185980260839), powerIntervalFromScaled (296760561841535033/500000000000000000:ℚ) (4666904244403,4672053665380)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (262431422846062769/500000000000000000:ℚ) (3899731377550,3905048994189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5119493492060,5135240837556), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (307870325397112769/500000000000000000:ℚ) (4924318483665,4929368945095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (274168150032562769/500000000000000000:ℚ) (4157116135157,4162399733075)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17178643195481,17221530983632)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371539436477/625000000000:ℚ) (4677728304888,4682873970629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15558674784499,15590400411940)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (215675020597/500000000000:ℚ) (2927848940051,2933057641050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (519/400:ℚ) (17597176309977,17643066010604)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1591541502651/2500000000000:ℚ) (5170102330361,5175040116895)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17178643195481,17221530983632), powerIntervalFromScaled (12041662493/8565824000:ℚ) (20940186679960,21011628912229)⟩,⟨powerIntervalFromScaled (14248375983916259/31250000000000000:ℚ) (3174925042292,3180200445730), powerIntervalFromScaled (459278442335385033/500000000000000000:ℚ) (8832918826893,8834505172369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15558674784499,15590400411940), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19133513618971,19190810767564)⟩,⟨powerIntervalFromScaled (9185974699597509/31250000000000000:ℚ) (1672017289384,1676350294979), powerIntervalFromScaled (368237535102135033/500000000000000000:ℚ) (6396472870425,6400610157714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17597176309977,17643066010604), powerIntervalFromScaled (5709/4000:ℚ) (21640391437311,21717514125541)⟩,⟨powerIntervalFromScaled (15556291966716259/31250000000000000:ℚ) (3609529232378,3614855617003), powerIntervalFromScaled (494572703000985033/500000000000000000:ℚ) (9841830252063,9842057314878)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (20940186679960,21011628912229), powerIntervalFromScaled (75400312139/51394944000:ℚ) (22972193195771,23060408034387)⟩,⟨powerIntervalFromScaled (778780807693936277/1000000000000000000:ℚ) (6940267029023,6943936126844), powerIntervalFromScaled (522717305336514671/500000000000000000:ℚ) (10669612599572,10670614802045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19133513618971,19190810767564), powerIntervalFromScaled (72457755163/51394944000:ℚ) (21071085852939,21143581854297)⟩,⟨powerIntervalFromScaled (598113501595036277/1000000000000000000:ℚ) (4719749058328,4724879803053), powerIntervalFromScaled (426875996332014671/500000000000000000:ℚ) (7937566310913,7940219789046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21640391437311,21717514125541), powerIntervalFromScaled (11937/8000:ℚ) (23831824877930,23927391247134)⟩,⟨powerIntervalFromScaled (848801283429036277/1000000000000000000:ℚ) (7870417037238,7873144857077), powerIntervalFromScaled (566066465973864671/500000000000000000:ℚ) (11984530149106,11987674604561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (22972193195771,23060408034387), powerIntervalFromScaled (1963766233/1284873600:ℚ) (25106013577609,25212740458263)⟩,⟨powerIntervalFromScaled (459472284397870029/500000000000000000:ℚ) (8838365332537,8839944770956), powerIntervalFromScaled (37736881644883611/31250000000000000:ℚ) (13167160500081,13172411558488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (21071085852939,21143581854297), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133)⟩,⟨powerIntervalFromScaled (364416917256270029/500000000000000000:ℚ) (6299755562748,6303969275461), powerIntervalFromScaled (31444463688227361/31250000000000000:ℚ) (10090902920736,10091035250450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23831824877930,23927391247134), powerIntervalFromScaled (1557/1000:ℚ) (26137635019558,26253618821727)⟩,⟨powerIntervalFromScaled (502453868505820029/500000000000000000:ℚ) (10071670437599,10071774670612), powerIntervalFromScaled (40989626530708611/31250000000000000:ℚ) (14854964504451,14863486261719)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (25106013577609,25212740458263), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27342358931073,27469392137514)⟩,⟨powerIntervalFromScaled (264837693109905219/250000000000000000:ℚ) (10877420771888,10878746585573), powerIntervalFromScaled (54815815131193299/40000000000000000:ℚ) (15835042275151,15845593310524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25250345868345,25358356190990)⟩,⟨powerIntervalFromScaled (214931981190780219/250000000000000000:ℚ) (8018860558000,8021422936242), powerIntervalFromScaled (46371671345097299/40000000000000000:ℚ) (12406205682369,12410082651321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (26137635019558,26253618821727), powerIntervalFromScaled (519/320:ℚ) (28558652602975,28697091824235)⟩,⟨powerIntervalFromScaled (290628229158630219/250000000000000000:ℚ) (12456521211433,12460486989531), powerIntervalFromScaled (59726613878077299/40000000000000000:ℚ) (17946258232689,17961473370601)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27342358931073,27469392137514), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28499194275661,28637070228672)⟩,⟨powerIntervalFromScaled (1242706607416792849/1000000000000000000:ℚ) (13729570753952,13735878638183), powerIntervalFromScaled (88394546485002123/62500000000000000:ℚ) (16580705386455,16592859666538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25250345868345,25358356190990), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26359046970959,26477042479925)⟩,⟨powerIntervalFromScaled (1033505301143992849/1000000000000000000:ℚ) (10492480511737,10493211507048), powerIntervalFromScaled (74894373055333373/62500000000000000:ℚ) (13019972801401,13024952978222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28558652602975,28697091824235), powerIntervalFromScaled (26469/16000:ℚ) (29812616005899,29963066752354)⟩,⟨powerIntervalFromScaled (1364335974606992849/1000000000000000000:ℚ) (15733011110674,15743346683211), powerIntervalFromScaled (96682024758014623/62500000000000000:ℚ) (18896292386691,18913726785505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28499194275661,28637070228672), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29681917060294,29831104224616)⟩,⟨powerIntervalFromScaled (1315552656298618643/1000000000000000000:ℚ) (14919183006445,14927834920411), powerIntervalFromScaled (746736442339447303/500000000000000000:ℚ) (17951650303058,17966877834174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26359046970959,26477042479925), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27493477670573,27621914552009)⟩,⟨powerIntervalFromScaled (1101537925828418643/1000000000000000000:ℚ) (11515034918031,11517389169024), powerIntervalFromScaled (636276958709097303/500000000000000000:ℚ) (14213230335860,14220473875042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29812616005899,29963066752354), powerIntervalFromScaled (6747/4000:ℚ) (31095680104163,31258675140064)⟩,⟨powerIntervalFromScaled (1446894829322418643/1000000000000000000:ℚ) (17140832165391,17154222930293), powerIntervalFromScaled (818114988111847303/500000000000000000:ℚ) (20508697575256,20530055613211)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29681917060294,29831104224616), powerIntervalFromScaled (11523532303/6852659200:ℚ) (30890609885365,31051583175561)⟩,⟨powerIntervalFromScaled (1388406245960208547/1000000000000000000:ℚ) (16139539049686,16150738753999), powerIntervalFromScaled (1572698457087855381/1000000000000000000:ℚ) (19357523737504,19376060805726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27493477670573,27621914552009), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28653723047294,28793064098115)⟩,⟨powerIntervalFromScaled (1169562306988108547/1000000000000000000:ℚ) (12566858958859,12571020519261), powerIntervalFromScaled (1346846549343255381/1000000000000000000:ℚ) (15439682152512,15449403665977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (31095680104163,31258675140064), powerIntervalFromScaled (27507/16000:ℚ) (32407941125092,32584020750458)⟩,⟨powerIntervalFromScaled (1529782550347108547/1000000000000000000:ℚ) (18591833740102,18608549203370), powerIntervalFromScaled (1725942214577555381/1000000000000000000:ℚ) (22169397448399,22194989219763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (30890609885365,31051583175561), powerIntervalFromScaled (88001660863/51394944000:ℚ) (32125354088082,32298594786187)⟩,⟨powerIntervalFromScaled (146125413094159933/100000000000000000:ℚ) (17389537178541,17403485537059), powerIntervalFromScaled (412993575142799547/250000000000000000:ℚ) (20797196466213,20819276398432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28653723047294,28793064098115), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29839866833736,29990581374283)⟩,⟨powerIntervalFromScaled (123756544713449933/100000000000000000:ℚ) (13646794164289,13652944370100), powerIntervalFromScaled (355293239845199547/250000000000000000:ℚ) (16698154139263,16710565441944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (32407941125092,32584020750458), powerIntervalFromScaled (14013/8000:ℚ) (33749493771966,33939205722877)⟩,⟨powerIntervalFromScaled (161298725491429933/100000000000000000:ℚ) (20085122476222,20105431333178), powerIntervalFromScaled (454008848560049547/250000000000000000:ℚ) (23877489916829,23907624847575)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (32125354088082,32298594786187), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32752520538869,32932077389624)⟩,⟨powerIntervalFromScaled (311947069258818869/200000000000000000:ℚ) (19125217345431,19143197017397), powerIntervalFromScaled (416817820038428077/250000000000000000:ℚ) (21078708957553,21101498907831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29839866833736,29990581374283), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30442676440001,30599255735902)⟩,⟨powerIntervalFromScaled (266237324171898869/200000000000000000:ℚ) (15178515043457,15187696631841), powerIntervalFromScaled (358497278695378077/250000000000000000:ℚ) (16918267200408,16931163418960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33749493771966,33939205722877), powerIntervalFromScaled (56571/32000:ℚ) (34431283646085,34628019458077)⟩,⟨powerIntervalFromScaled (344429862936498869/200000000000000000:ℚ) (22098366010782,22123772896839), powerIntervalFromScaled (459216371749753077/250000000000000000:ℚ) (24278047415395,24309273930740)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32752520538869,32932077389624), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33386229784290,33572225459948)⟩,⟨powerIntervalFromScaled (798400209474694659/500000000000000000:ℚ) (19791780940530,19811370789925), powerIntervalFromScaled (106641798490026451/62500000000000000:ℚ) (21801743448116,21826381862731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30442676440001,30599255735902), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31051991461190,31214555250619)⟩,⟨powerIntervalFromScaled (682908004531294659/500000000000000000:ℚ) (15757913498491,15768301569881), powerIntervalFromScaled (91906359681720201/62500000000000000:ℚ) (17550302460065,17564614006169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (34431283646085,34628019458077), powerIntervalFromScaled (5709/3200:ℚ) (35120431276247,35324330628259)⟩,⟨powerIntervalFromScaled (882338364835494659/500000000000000000:ℚ) (22898883848908,22926393325292), powerIntervalFromScaled (117592455791970201/62500000000000000:ℚ) (25142972393519,25176588523261)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33386229784290,33572225459948), powerIntervalFromScaled (72291530999/41115955200:ℚ) (34026491654505,34219049601180)⟩,⟨powerIntervalFromScaled (816929469431991761/500000000000000000:ℚ) (20465360623943,20486610729653), powerIntervalFromScaled (13962153357652459/8000000000000000:ℚ) (22532453304246,22558995203148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31051991461190,31214555250619), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31667822005066,31836490818254)⟩,⟨powerIntervalFromScaled (700217553276991761/500000000000000000:ℚ) (16343915324128,16355555099834), powerIntervalFromScaled (12056106331311659/8000000000000000:ℚ) (18189558858372,18205335533233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (35120431276247,35324330628259), powerIntervalFromScaled (57609/32000:ℚ) (35816948094533,36028151568337)⟩,⟨powerIntervalFromScaled (903639544029841761/500000000000000000:ℚ) (23709735114182,23739415777285), powerIntervalFromScaled (15409434931378059/8000000000000000:ℚ) (26019057142002,26055137798740)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (34026491654505,34219049601180), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34673315908194,34872560341162)⟩,⟨powerIntervalFromScaled (104431841777366203/62500000000000000:ℚ) (21145838046675,21168798116195), powerIntervalFromScaled (1784270879429712161/1000000000000000000:ℚ) (23270717429114,23299217458875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31667822005066,31836490818254), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32290178103407,32465073257670)⟩,⟨powerIntervalFromScaled (89690156468372453/62500000000000000:ℚ) (16936399065006,16949335414776), powerIntervalFromScaled (1543522171080512161/1000000000000000000:ℚ) (18835912597780,18853203848243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (35816948094533,36028151568337), powerIntervalFromScaled (3633/2000:ℚ) (36520845447089,36739494521610)⟩,⟨powerIntervalFromScaled (115622194527541203/62500000000000000:ℚ) (24530827338762,24562747673252), powerIntervalFromScaled (1970964297474512161/1000000000000000000:ℚ) (26906208258200,26944828259853)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34673315908194,34872560341162), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35326712233696,35532768132757)⟩,⟨powerIntervalFromScaled (341590121061039519/200000000000000000:ℚ) (21833097561039,21857816930199), powerIntervalFromScaled (1823272361758558421/1000000000000000000:ℚ) (24016417375137,24046929808158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32290178103407,32465073257670), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32919069713254,33100313308101)⟩,⟨powerIntervalFromScaled (293927364965299519/200000000000000000:ℚ) (17535246374043,17549523815604), powerIntervalFromScaled (1580026879292958421/1000000000000000000:ℚ) (19489242901588,19508097819201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (36520845447089,36739494521610), powerIntervalFromScaled (58647/32000:ℚ) (37232134595531,37458371641260)⟩,⟨powerIntervalFromScaled (378540711838939519/200000000000000000:ℚ) (25362070670178,25396299047974), powerIntervalFromScaled (2015832712608858421/1000000000000000000:ℚ) (27804334898383,27845568966671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35326712233696,35532768132757), powerIntervalFromScaled (185454333269/102789888000:ℚ) (35986690250115,36199683355030)⟩,⟨powerIntervalFromScaled (1744980980845492673/1000000000000000000:ℚ) (22527026084191,22553553716981), powerIntervalFromScaled (465568027710803379/250000000000000000:ℚ) (24769437213382,24802015947215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32919069713254,33100313308101), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33554506718130,33742221630434)⟩,⟨powerIntervalFromScaled (1504216728801292673/1000000000000000000:ℚ) (18140341838629,18156004537343), powerIntervalFromScaled (404131484595903379/250000000000000000:ℚ) (20149431849856,20169899170070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (37232134595531,37458371641260), powerIntervalFromScaled (29583/16000:ℚ) (37950826718323,38184794991812)⟩,⟨powerIntervalFromScaled (1935523217028992673/1000000000000000000:ℚ) (26203377731579,26239982410914), powerIntervalFromScaled (515195818630353379/250000000000000000:ℚ) (28713348644195,28757271403228)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (35986690250115,36199683355030), powerIntervalFromScaled (744967670257/411159552000:ℚ) (36319150379725,36535659476231)⟩,⟨powerIntervalFromScaled (1796572946114586591/1000000000000000000:ℚ) (23505131172989,23534260119485), powerIntervalFromScaled (1867502972848772461/1000000000000000000:ℚ) (24870991075611,24903851043551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33554506718130,33742221630434), powerIntervalFromScaled (721427214449/411159552000:ℚ) (33874682812495,34065679703981)⟩,⟨powerIntervalFromScaled (1553354592916086591/1000000000000000000:ℚ) (19011194974833,19028902557975), powerIntervalFromScaled (1620504995623772461/1000000000000000000:ℚ) (20221821411753,20242467462111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (37950826718323,38184794991812), powerIntervalFromScaled (118851/64000:ℚ) (38312952365964,38550840249949)⟩,⟨powerIntervalFromScaled (1992986592935386591/1000000000000000000:ℚ) (27345867560757,27385761869133), powerIntervalFromScaled (2069021050220572461/1000000000000000000:ℚ) (28880931589847,28925354633855)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (36319150379725,36535659476231), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36653259508404,36873316314392)⟩,⟨powerIntervalFromScaled (363049054348989831/200000000000000000:ℚ) (23862337354775,23892431182961), powerIntervalFromScaled (75473255807142803/40000000000000000:ℚ) (25247371152694,25281278669677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (33874682812495,34065679703981), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34196498929227,34390808808475)⟩,⟨powerIntervalFromScaled (314159703004389831/200000000000000000:ℚ) (19323420552075,19341875538281), powerIntervalFromScaled (65543225783474803/40000000000000000:ℚ) (20551690675759,20573155921046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118851/64000:ℚ) (38312952365964,38550840249949), powerIntervalFromScaled (11937/6400:ℚ) (38676932912119,38918776550556)⟩,⟨powerIntervalFromScaled (402925094073769831/200000000000000000:ℚ) (27780048483662,27821211303572), powerIntervalFromScaled (83655096751798803/40000000000000000:ℚ) (29337274241930,29383066745579)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36653259508404,36873316314392), powerIntervalFromScaled (751268344619/411159552000:ℚ) (36989018819547,37212655146644)⟩,⟨powerIntervalFromScaled (916957182476604003/500000000000000000:ℚ) (24221170754810,24252241683280), powerIntervalFromScaled (1906158353652645943/1000000000000000000:ℚ) (25625495324563,25660463455506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34196498929227,34390808808475), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34519956283610,34717610255049)⟩,⟨powerIntervalFromScaled (794119153517754003/500000000000000000:ℚ) (19637166230546,19656379640764), powerIntervalFromScaled (1656653864493145943/1000000000000000000:ℚ) (20883188742541,20905484976770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (38676932912119,38918776550556), powerIntervalFromScaled (119889/64000:ℚ) (39042769731302,39288605377393)⟩,⟨powerIntervalFromScaled (1018140852662354003/500000000000000000:ℚ) (28216724786982,28259173356924), powerIntervalFromScaled (2113753376727545943/1000000000000000000:ℚ) (29796262937735,29843443249352)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (36989018819547,37212655146644), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37326429492419,37553677245718)⟩,⟨powerIntervalFromScaled (370516012997575993/200000000000000000:ℚ) (24581618058453,24613678258997), powerIntervalFromScaled (385096734877994961/200000000000000000:ℚ) (26005350012872,26041391775944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34519956283610,34717610255049), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34845056086556,35046085350168)⟩,⟨powerIntervalFromScaled (321134762278835993/200000000000000000:ℚ) (19952418527781,19972401338532), powerIntervalFromScaled (334944896966994961/200000000000000000:ℚ) (21216301884027,21239440856783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119889/64000:ℚ) (39042769731302,39288605377393), powerIntervalFromScaled (15051/8000:ℚ) (39410464193074,39660328208937)⟩,⟨powerIntervalFromScaled (411591031232675993/200000000000000000:ℚ) (28655886347926,28699637891783), powerIntervalFromScaled (427229754142374961/200000000000000000:ℚ) (30257887486656,30306473941986)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37326429492419,37553677245718), powerIntervalFromScaled (252523006327/137053184000:ℚ) (37665492702185,37896383879976)⟩,⟨powerIntervalFromScaled (1871242212924750807/1000000000000000000:ℚ) (24943666084182,24976727681792), powerIntervalFromScaled (388961437096861847/200000000000000000:ℚ) (26386921771065,26424050137663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34845056086556,35046085350168), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35171799544629,35376235395669)⟩,⟨powerIntervalFromScaled (1623104872338450807/1000000000000000000:ℚ) (20269164110405,20289927253785), powerIntervalFromScaled (338558467410721847/200000000000000000:ℚ) (21551016519274,21575009935688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (39410464193074,39660328208937), powerIntervalFromScaled (120927/64000:ℚ) (39780017662085,40033946518427)⟩,⟨powerIntervalFromScaled (2079645682990250807/1000000000000000000:ℚ) (29097523170649,29142594897647), powerIntervalFromScaled (431712689865881847/200000000000000000:ℚ) (30722137823567,30772148745701)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (37665492702185,37896383879976), powerIntervalFromScaled (380359678081/205579776000:ℚ) (38006209619947,38240776313443)⟩,⟨powerIntervalFromScaled (1889900651630180573/1000000000000000000:ℚ) (25307301780554,25341376853429), powerIntervalFromScaled (1964128716964301883/1000000000000000000:ℚ) (26770197281383,26808425176117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35171799544629,35376235395669), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35500187860086,35708061688796)⟩,⟨powerIntervalFromScaled (1640531335874580573/1000000000000000000:ℚ) (20587389790375,20608944154056), powerIntervalFromScaled (1710857254499601883/1000000000000000000:ℚ) (21887319210818,21912178731542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (39780017662085,40033946518427), powerIntervalFromScaled (60723/32000:ℚ) (40151431498114,40409461773904)⟩,⟨powerIntervalFromScaled (2101353147620180573/1000000000000000000:ℚ) (29541625383155,29588034487823), powerIntervalFromScaled (2180997263010401883/1000000000000000000:ℚ) (31189004005783,31240457705096)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (38006209619947,38240776313443), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38348581412771,38586855805843)⟩,⟨powerIntervalFromScaled (381711045145405191/200000000000000000:ℚ) (25672512223282,25707612802842), powerIntervalFromScaled (1983448100756734173/1000000000000000000:ℚ) (27155163352023,27194503652694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35500187860086,35708061688796), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35830222230908,36041565522232)⟩,⟨powerIntervalFromScaled (331590609948185191/200000000000000000:ℚ) (20907082521408,20929438948644), powerIntervalFromScaled (1728919072395634173/1000000000000000000:ℚ) (22225196661181,22250933902373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (40151431498114,40409461773904), powerIntervalFromScaled (24393/12800:ℚ) (40524707056101,40786875438251)⟩,⟨powerIntervalFromScaled (424615482708745191/200000000000000000:ℚ) (29988183234332,30035946896460), powerIntervalFromScaled (2203450063997534173/1000000000000000000:ℚ) (31658476210152,31711390984238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38348581412771,38586855805843), powerIntervalFromScaled (63918335877/34263296000:ℚ) (38692609243719,38934623612626)⟩,⟨powerIntervalFromScaled (1927205781559788219/1000000000000000000:ℚ) (26039284612395,26075422683286), powerIntervalFromScaled (2002765170648168387/1000000000000000000:ℚ) (27541806914325,27582272451916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35830222230908,36041565522232), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36161903850836,36376748184144)⟩,⟨powerIntervalFromScaled (1675369863373488219/1000000000000000000:ℚ) (21228229395510,21251398685144), powerIntervalFromScaled (1746977627799968387/1000000000000000000:ℚ) (22564635709505,22591262242803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (40524707056101,40786875438251), powerIntervalFromScaled (30621/16000:ℚ) (40899845686189,41166188969235)⟩,⟨powerIntervalFromScaled (2144818345892788219/1000000000000000000:ℚ) (30437187091043,30486322475647), powerIntervalFromScaled (2225921706309068387/1000000000000000000:ℚ) (32130544730228,32184938863839)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (38692609243719,38934623612626), powerIntervalFromScaled (154034073541/82231910400:ℚ) (39038294271877,39284080985008)⟩,⟨powerIntervalFromScaled (1945852167161952663/1000000000000000000:ℚ) (26407606269500,26444793769614), powerIntervalFromScaled (2022079762250380667/1000000000000000000:ℚ) (27930115020124,27971718578783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36161903850836,36376748184144), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36495233909401,36713610958206)⟩,⟨powerIntervalFromScaled (1692781627873652663/1000000000000000000:ℚ) (21550817639651,21574810546120), powerIntervalFromScaled (1765032759570180667/1000000000000000000:ℚ) (22905623328279,22933150680795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (40899845686189,41166188969235), powerIntervalFromScaled (123003/64000:ℚ) (41276848733764,41547403819544)⟩,⟨powerIntervalFromScaled (2166575811408952663/1000000000000000000:ℚ) (30888627435359,30939151692647), powerIntervalFromScaled (2248412045703980667/1000000000000000000:ℚ) (32605199973545,32661091738534)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (39038294271877,39284080985008), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39385637652387,39635229169993)⟩,⟨powerIntervalFromScaled (78579769288917123/40000000000000000:ℚ) (26777464635121,26815713455604), powerIntervalFromScaled (2041391712963994017/1000000000000000000:ℚ) (28320074839116,28362829156148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36495233909401,36713610958206), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36830213591957,37052155123643)⟩,⟨powerIntervalFromScaled (68407527839013123/40000000000000000:ℚ) (21874834612532,21899661845883), powerIntervalFromScaled (1783084308328994017/1000000000000000000:ℚ) (23248146620219,23276586274517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (41276848733764,41547403819544), powerIntervalFromScaled (61761/32000:ℚ) (41655717539485,41930521436828)⟩,⟨powerIntervalFromScaled (87533987136465123/40000000000000000:ℚ) (31342494861867,31394425127202), powerIntervalFromScaled (2270920939647494017/1000000000000000000:ℚ) (33082432458977,33139840114237)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39385637652387,39635229169993), powerIntervalFromScaled (258823680689/137053184000:ℚ) (39734640536475,39988069410414)⟩,⟨powerIntervalFromScaled (99156591402887717/50000000000000000:ℚ) (27148847266155,27188169251425), powerIntervalFromScaled (1030350430972964189/500000000000000000:ℚ) (28711673656377,28755591422235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36830213591957,37052155123643), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37166844079716,37392381955261)⟩,⟨powerIntervalFromScaled (86379471100737717/50000000000000000:ℚ) (22200267801502,22225940027400), powerIntervalFromScaled (900566058215314189/500000000000000000:ℚ) (23592192815232,23621556209325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (41655717539485,41930521436828), powerIntervalFromScaled (124041/64000:ℚ) (42036453439325,42315543263735)⟩,⟨powerIntervalFromScaled (110506990838377717/50000000000000000:ℚ) (31798780075067,31852133468936), powerIntervalFromScaled (1146724123639014189/500000000000000000:ℚ) (33562232814192,33621174605603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (39734640536475,39988069410414), powerIntervalFromScaled (48726336203/25697472000:ℚ) (40085304071484,40342602944957)⟩,⟨powerIntervalFromScaled (2001764807575733433/1000000000000000000:ℚ) (27521741833373,27562148781140), powerIntervalFromScaled (2080007050075376241/1000000000000000000:ℚ) (29104898869909,29149992728185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37166844079716,37392381955261), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37505126549775,37734292723481)⟩,⟨powerIntervalFromScaled (1744985161899833433/1000000000000000000:ℚ) (22527104819555,22553632659298), powerIntervalFromScaled (1819176027927776241/1000000000000000000:ℚ) (23937749267497,23968047794831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (42036453439325,42315543263735), powerIntervalFromScaled (1557/800:ℚ) (42419057764607,42702470737953)⟩,⟨powerIntervalFromScaled (2231946097860733433/1000000000000000000:ℚ) (32257473886854,32312267514836), powerIntervalFromScaled (2315993829374976241/1000000000000000000:ℚ) (34044591773191,34105085933567)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (40085304071484,40342602944957), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40437629400897,40698831008193)⟩,⟨powerIntervalFromScaled (505098256312841179/250000000000000000:ℚ) (27896136119036,27937639780315), powerIntervalFromScaled (65603441247560359/31250000000000000:ℚ) (29499737988290,29546020535712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37505126549775,37734292723481), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37845062175153,38077888694373)⟩,⟨powerIntervalFromScaled (440593818270116179/250000000000000000:ℚ) (22855333402438,22882727432972), powerIntervalFromScaled (57412996516872859/31250000000000000:ℚ) (24284803452641,24316048462091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (42419057764607,42702470737953), powerIntervalFromScaled (125079/64000:ℚ) (42803531842038,43091305292245)⟩,⟨powerIntervalFromScaled (563442098640916179/250000000000000000:ℚ) (32718567214089,32774818166826), powerIntervalFromScaled (73079923385222859/31250000000000000:ℚ) (34529500173916,34591564922949)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (227/256:ℚ) (7694373151181,7703629461244)⟩ ![
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40437629400897,40698831008193), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40614415594796,40877580872758)⟩,⟨powerIntervalFromScaled (511835587343668841/250000000000000000:ℚ) (28440576268968,28483687765163), powerIntervalFromScaled (105034625996442827/50000000000000000:ℚ) (29528078748327,29574446914171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37845062175153,38077888694373), powerIntervalFromScaled (507204286141/274106368000:ℚ) (38015650286547,38250319025285)⟩,⟨powerIntervalFromScaled (447021406700068841/250000000000000000:ℚ) (23343327727580,23372022200831), powerIntervalFromScaled (91898316759077827/50000000000000000:ℚ) (24299274685348,24330559317817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (42803531842038,43091305292245), powerIntervalFromScaled (250677/128000:ℚ) (42996470451152,43286438170820)⟩,⟨powerIntervalFromScaled (570983148372193841/250000000000000000:ℚ) (33359297620564,33417589312283), powerIntervalFromScaled (117078912486752827/50000000000000000:ℚ) (34594580432469,34656856729089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7694373151181,7703629461244), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40614415594796,40877580872758), powerIntervalFromScaled (26197401787/13705318400:ℚ) (40791617664368,41056754830611)⟩,⟨powerIntervalFromScaled (1028347478242259271/500000000000000000:ℚ) (28630293010472,28673968350079), powerIntervalFromScaled (2110298717175569811/1000000000000000000:ℚ) (29725252778132,29772217705918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (38015650286547,38250319025285), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38186652124818,38423171129687)⟩,⟨powerIntervalFromScaled (898409212829809271/500000000000000000:ℚ) (23509816256855,23538957807863), powerIntervalFromScaled (1846940347083169811/1000000000000000000:ℚ) (24472534830545,24504294829123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250677/128000:ℚ) (42996470451152,43286438170820), powerIntervalFromScaled (62799/32000:ℚ) (43189876993745,43482048354487)⟩,⟨powerIntervalFromScaled (1147450221060059271/500000000000000000:ℚ) (33593237010443,33652278280667), powerIntervalFromScaled (2352828069563169811/1000000000000000000:ℚ) (34837293671990,34900360490785)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (229/256:ℚ) (7842927982345,7851674225489)⟩ ![
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (40791617664368,41056754830611), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (40969235751478,41236353034930)⟩,⟨powerIntervalFromScaled (2066046315702630959/1000000000000000000:ℚ) (28820380515306,28864622632822), powerIntervalFromScaled (1059952011468983289/500000000000000000:ℚ) (29922820602381,29970385390747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38186652124818,38423171129687), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38358067835461,38596445164627)⟩,⟨powerIntervalFromScaled (1805549761747630959/1000000000000000000:ℚ) (23676648394268,23706239664216), powerIntervalFromScaled (927956617953833289/500000000000000000:ℚ) (24646159819655,24678397973462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (43189876993745,43482048354487), powerIntervalFromScaled (50343/25600:ℚ) (43383751634372,43678136020974)⟩,⟨powerIntervalFromScaled (2305872248640330959/1000000000000000000:ℚ) (33827774528891,33887569671637), powerIntervalFromScaled (1182041160771183289/500000000000000000:ℚ) (35080635779103,35144497636377)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7842927982345,7851674225489), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (40969235751478,41236353034930), powerIntervalFromScaled (789072390791/411159552000:ℚ) (41147269997753,41416375638643)⟩,⟨powerIntervalFromScaled (1037698204667350697/500000000000000000:ℚ) (29010837292988,29055649117065), powerIntervalFromScaled (425901683644647339/200000000000000000:ℚ) (30120780702909,30168948444654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38358067835461,38596445164627), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38529897563719,38770141286889)⟩,⟨powerIntervalFromScaled (907139808866500697/500000000000000000:ℚ) (23843822647694,23873866272207), powerIntervalFromScaled (372976996609567339/200000000000000000:ℚ) (24820148133890,24852867226497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50343/25600:ℚ) (43383751634372,43678136020974), powerIntervalFromScaled (126117/64000:ℚ) (43578094537308,43874701347706)⟩,⟨powerIntervalFromScaled (1158423998812050697/500000000000000000:ℚ) (34062909075637,34123462383040), powerIntervalFromScaled (475068197825907339/200000000000000000:ℚ) (35324605648414,35389267058815)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (231/256:ℚ) (7993021695606,8001239525025)⟩ ![
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (41147269997753,41416375638643), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41325720544585,41596822794424)⟩,⟨powerIntervalFromScaled (83389808791110231/40000000000000000:ℚ) (29201661859471,29247046312912), powerIntervalFromScaled (2139111884135975457/1000000000000000000:ℚ) (30319131567937,30367905350019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38529897563719,38770141286889), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38702141454588,38944259652992)⟩,⟨powerIntervalFromScaled (72920319054974231/40000000000000000:ℚ) (24011337532039,24041836141187), powerIntervalFromScaled (1873855569992775457/1000000000000000000:ℚ) (24994498261449,25027701070869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (43578094537308,43874701347706), powerIntervalFromScaled (252753/128000:ℚ) (43772905866545,44071744511810)⟩,⟨powerIntervalFromScaled (93113106949330231/40000000000000000:ℚ) (34298639556441,34359955318747), powerIntervalFromScaled (2386604055874575457/1000000000000000000:ℚ) (35569202180503,35634667657027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7993021695606,8001239525025), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41325720544585,41596822794424), powerIntervalFromScaled (198055681993/102789888000:ℚ) (41504587533132,41777694654700)⟩,⟨powerIntervalFromScaled (261761591190014859/125000000000000000:ℚ) (29392852737096,29438812736859), powerIntervalFromScaled (1074357200939103493/500000000000000000:ℚ) (30517871692030,30567254595568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38702141454588,38944259652992), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38874799652816,39118800419191)⟩,⟨powerIntervalFromScaled (228966852565052359/125000000000000000:ℚ) (24179191569179,24210147787476), powerIntervalFromScaled (941412489163653493/500000000000000000:ℚ) (25169208697437,25202897996132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252753/128000:ℚ) (43772905866545,44071744511810), powerIntervalFromScaled (31659/16000:ℚ) (43968185785797,44269265690113)⟩,⟨powerIntervalFromScaled (292351407714514859/125000000000000000:ℚ) (34534964883029,34597047388598), powerIntervalFromScaled (1198935752709753493/500000000000000000:ℚ) (35814424281865,35880698335847)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (233/256:ℚ) (8144656701574,8152327609301)⟩ ![
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (41504587533132,41777694654700), powerIntervalFromScaled (12700766345/6578552832:ℚ) (41683871104320,41958991371647)⟩,⟨powerIntervalFromScaled (2103438921139935531/1000000000000000000:ℚ) (29584408454511,29630946911709), powerIntervalFromScaled (67447373523381089/31250000000000000:ℚ) (30716999576022,30766994676294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38874799652816,39118800419191), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39047872302905,39293763741477)⟩,⟨powerIntervalFromScaled (1840460133108335531/1000000000000000000:ℚ) (24347383287873,24378799734280), powerIntervalFromScaled (59118537179099839/31250000000000000:ℚ) (25344277943798,25378456498678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (43968185785797,44269265690113), powerIntervalFromScaled (253791/128000:ℚ) (44163934458498,44467265059147)⟩,⟨powerIntervalFromScaled (2349798746406435531/1000000000000000000:ℚ) (34771883973024,34834737508327), powerIntervalFromScaled (75285728796818589/31250000000000000:ℚ) (36060270864854,36127358005967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8144656701574,8152327609301), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (41683871104320,41958991371647), powerIntervalFromScaled (265124355051/137053184000:ℚ) (41863571398842,42140713097194)⟩,⟨powerIntervalFromScaled (2112783777305032367/1000000000000000000:ℚ) (29776327546624,29823447366527), powerIntervalFromScaled (1083958259069800797/500000000000000000:ℚ) (30916513726958,30967124093403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39047872302905,39293763741477), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39221359549111,39469149775582)⟩,⟨powerIntervalFromScaled (1849183897163532367/1000000000000000000:ℚ) (24515911223696,24547790511622), powerIntervalFromScaled (950380092989200797/500000000000000000:ℚ) (25519704509243,25554375081662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (44163934458498,44467265059147), powerIntervalFromScaled (25431/12800:ℚ) (44360152047805,44665742795144)⟩,⟨powerIntervalFromScaled (2360790112722832367/1000000000000000000:ℚ) (35009395749889,35073024599505), powerIntervalFromScaled (1210209743967300797/500000000000000000:ℚ) (36306740847600,36374645583856)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (235/256:ℚ) (8297835393808,8304940711657)⟩ ![
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (41863571398842,42140713097194), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42043688557159,42322859983025)⟩,⟨powerIntervalFromScaled (2122127280771351767/1000000000000000000:ℚ) (29968608554523,30016312636563), powerIntervalFromScaled (217751607954056107/100000000000000000:ℚ) (31116412658028,31167641354248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39221359549111,39469149775582), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39395261535446,39644958676974)⟩,⟨powerIntervalFromScaled (1857906095798251767/1000000000000000000:ℚ) (24684773918957,24717118656262), powerIntervalFromScaled (190972594893546107/100000000000000000:ℚ) (25695486909162,25730652254922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (44360152047805,44665742795144), powerIntervalFromScaled (254829/128000:ℚ) (44556838716598,44864699074043)⟩,⟨powerIntervalFromScaled (2371785345667651767/1000000000000000000:ℚ) (35247499142854,35311907589471), powerIntervalFromScaled (243169998864236107/100000000000000000:ℚ) (36553833153962,36622559991703)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8297835393808,8304940711657), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42043688557159,42322859983025), powerIntervalFromScaled (399261701167/205579776000:ℚ) (42224222719501,42505432180574)⟩,⟨powerIntervalFromScaled (2131469414382939121/1000000000000000000:ℚ) (30161250025434,30209541263201), powerIntervalFromScaled (136694663658316603/62500000000000000:ℚ) (31316694888517,31368544972273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39395261535446,39644958676974), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39569578405678,39821190600863)⟩,⟨powerIntervalFromScaled (1866626712211639121/1000000000000000000:ℚ) (24853969922640,24886782711633), powerIntervalFromScaled (119918153785122853/62500000000000000:ℚ) (25871623665577,25907286534926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (44556838716598,44864699074043), powerIntervalFromScaled (63837/32000:ℚ) (44753994627480,45064134071490)⟩,⟨powerIntervalFromScaled (2382784430326839121/1000000000000000000:ℚ) (35486193086868,35551385411279), powerIntervalFromScaled (152686550476541603/62500000000000000:ℚ) (36801546713476,36871100157375)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (237/256:ℚ) (8452560149075,8459081049577)⟩ ![
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (42224222719501,42505432180574), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42405174025870,42688429841032)⟩,⟨powerIntervalFromScaled (2140810161070351287/1000000000000000000:ℚ) (30354250512643,30403131793890), powerIntervalFromScaled (68647253649738637/31250000000000000:ℚ) (31517358943731,31569833466945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39569578405678,39821190600863), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39744310303330,39997845702199)⟩,⟨powerIntervalFromScaled (1875345729688051287/1000000000000000000:ℚ) (25023497790320,25056781227762), powerIntervalFromScaled (7529897276985689/3906250000000000:ℚ) (26048113307045,26084276444682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (44753994627480,45064134071490), powerIntervalFromScaled (255867/128000:ℚ) (44951619942782,45264047962835)⟩,⟨powerIntervalFromScaled (2393787351868251287/1000000000000000000:ℚ) (35725476522521,35791457003624), powerIntervalFromScaled (19174015070093253/7812500000000000:ℚ) (37049880461264,37120265014324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8452560149075,8459081049577), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42405174025870,42688429841032), powerIntervalFromScaled (9431455759/4837171200:ℚ) (42586542616037,42871853115347)⟩,⟨powerIntervalFromScaled (2150149503850731053/1000000000000000000:ℚ) (30547608575453,30597082782097), powerIntervalFromScaled (88252342243346453/40000000000000000:ℚ) (31718403354960,31771505363718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39744310303330,39997845702199), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39919457371687,40174924135674)⟩,⟨powerIntervalFromScaled (1884063131596731053/1000000000000000000:ℚ) (25193356084094,25227112761203), powerIntervalFromScaled (77464626324654453/40000000000000000:ℚ) (26224954368620,26261620513688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (44951619942782,45264047962835), powerIntervalFromScaled (128193/64000:ℚ) (45149714824560,45464440923137)⟩,⟨powerIntervalFromScaled (2404794095541931053/1000000000000000000:ℚ) (35965348396005,36032121310803), powerIntervalFromScaled (98622693474506453/40000000000000000:ℚ) (37298833338013,37370053501561)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (239/256:ℚ) (8608833327614,8614750824938)⟩ ![
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (42586542616037,42871853115347), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42768328629545,43055702154221)⟩,⟨powerIntervalFromScaled (1079743712913133339/500000000000000000:ℚ) (30741322779110,30791392787234), powerIntervalFromScaled (6924699744583523/3125000000000000:ℚ) (31919826659389,31973559193938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39919457371687,40174924135674), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40095019753791,40352426055723)⟩,⟨powerIntervalFromScaled (946389450695633339/500000000000000000:ℚ) (25363543372525,25397775874972), powerIntervalFromScaled (3039962981901449/1562500000000000:ℚ) (26402145391749,26439317277840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (45149714824560,45464440923137), powerIntervalFromScaled (51381/25600:ℚ) (45348279434597,45665313127166)⟩,⟨powerIntervalFromScaled (1207902323339283339/500000000000000000:ℚ) (36205807659036,36273377282633), powerIntervalFromScaled (15480406347257671/6250000000000000:ℚ) (37548404289885,37620464563569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8608833327614,8614750824938), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42768328629545,43055702154221), powerIntervalFromScaled (33534336529/17131648000:ℚ) (42950532205711,43239977108114)⟩,⟨powerIntervalFromScaled (433764782036830717/200000000000000000:ℚ) (30935391694761,30986060374615), powerIntervalFromScaled (1112749092644848417/500000000000000000:ℚ) (32121627400075,32175993494824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40095019753791,40352426055723), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40270997592443,40530351616525)⟩,⟨powerIntervalFromScaled (380298604521750717/200000000000000000:ℚ) (25534058230566,25568769138480), powerIntervalFromScaled (977267818065398417/500000000000000000:ℚ) (26579684924243,26617365279397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (45348279434597,45665313127166), powerIntervalFromScaled (16089/8000:ℚ) (45547313934405,45866664749399)⟩,⟨powerIntervalFromScaled (485363798137870717/200000000000000000:ℚ) (36446853268813,36515223874414), powerIntervalFromScaled (1244083474709098417/500000000000000000:ℚ) (37798592268482,37871497150272)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (241/256:ℚ) (8766657273385,8771952224245)⟩ ![
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (42950532205711,43239977108114), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43133153483625,43424678127245)⟩,⟨powerIntervalFromScaled (435631788039043119/200000000000000000:ℚ) (31129813899384,31181084115387), powerIntervalFromScaled (2235091339190664937/1000000000000000000:ℚ) (32323804125865,32378806809388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40270997592443,40530351616525), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40447391030206,40708700972004)⟩,⟨powerIntervalFromScaled (382041095773683119/200000000000000000:ℚ) (25704899239485,25740091127456), powerIntervalFromScaled (1963493623666564937/1000000000000000000:ℚ) (26757571520180,26795763066888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (45547313934405,45866664749399), powerIntervalFromScaled (257943/128000:ℚ) (45746818485225,46068495964026)⟩,⟨powerIntervalFromScaled (487567422612923119/200000000000000000:ℚ) (36688484187943,36757660046853), powerIntervalFromScaled (2499473122868764937/1000000000000000000:ℚ) (38049396230773,38123150216957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8766657273385,8771952224245), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43133153483625,43424678127245), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43316192602149,43609805361592)⟩,⟨powerIntervalFromScaled (2187492499213804927/1000000000000000000:ℚ) (31324587975745,31376462586487), powerIntervalFromScaled (448936672419369387/200000000000000000:ℚ) (32526355391357,32581997686390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40447391030206,40708700972004), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40624200209404,40887474275830)⟩,⟨powerIntervalFromScaled (1918916253871904927/1000000000000000000:ℚ) (25876064986819,25911740423894), powerIntervalFromScaled (394490050704129387/200000000000000000:ℚ) (26935803739862,26974509195062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (45746818485225,46068495964026), powerIntervalFromScaled (129231/64000:ℚ) (45946793248029,46270806944950)⟩,⟨powerIntervalFromScaled (2448858999373804927/1000000000000000000:ℚ) (36930699384402,37000684766024), powerIntervalFromScaled (502156704086529387/200000000000000000:ℚ) (38300815139055,38375422724236)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (243/256:ℚ) (8926034314321,8930687418870)⟩ ![
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43316192602149,43609805361592), powerIntervalFromScaled (107939944329/54821273600:ℚ) (43499649699924,43795358960891)⟩,⟨powerIntervalFromScaled (219682457067634897/100000000000000000:ℚ) (31519712512326,31572194370570), powerIntervalFromScaled (2254274236223237711/1000000000000000000:ℚ) (32729279756834,32785564680277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40624200209404,40887474275830), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40801425272125,41066671681420)⟩,⟨powerIntervalFromScaled (192762533140184897/100000000000000000:ℚ) (26047554066291,26083715615983), powerIntervalFromScaled (1981405508276137711/1000000000000000000:ℚ) (27114380149739,27153602224820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (45946793248029,46270806944950), powerIntervalFromScaled (258981/128000:ℚ) (46147238383520,46473597865786)⟩,⟨powerIntervalFromScaled (245988463526434897/100000000000000000:ℚ) (37173497831469,37244297003303), powerIntervalFromScaled (2522098126712737711/1000000000000000000:ℚ) (38552847960882,38628313637975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8926034314321,8930687418870), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (43499649699924,43795358960891), powerIntervalFromScaled (405562375529/205579776000:ℚ) (43683524915363,43981339074643)⟩,⟨powerIntervalFromScaled (1103077569050743219/500000000000000000:ℚ) (31715186103292,31768278055977), powerIntervalFromScaled (2263863943872635151/1000000000000000000:ℚ) (32932575788222,32989506351142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40801425272125,41066671681420), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40979066360217,41246293341935)⟩,⟨powerIntervalFromScaled (968166347660793219/500000000000000000:ℚ) (26219365077762,26256015298045), powerIntervalFromScaled (1990359370601835151/1000000000000000000:ℚ) (27293299322345,27333040723146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (46147238383520,46473597865786), powerIntervalFromScaled (519/256:ℚ) (46348154052134,46676868899863)⟩,⟨powerIntervalFromScaled (1235457003230543219/500000000000000000:ℚ) (37416878507676,37488495735318), powerIntervalFromScaled (2533416926394635151/1000000000000000000:ℚ) (38805493669019,38881821929250)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (245/256:ℚ) (9086966762566,9090958565279)⟩ ![
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (43683524915363,43981339074643), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43867818386658,44167745852107)⟩,⟨powerIntervalFromScaled (2215484185088352449/1000000000000000000:ℚ) (31911007348415,31964712236654), powerIntervalFromScaled (2273452467434150761/1000000000000000000:ℚ) (33136242057028,33193821264656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40979066360217,41246293341935), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41157123615297,41426339410290)⟩,⟨powerIntervalFromScaled (1945038329573752449/1000000000000000000:ℚ) (26391496627147,26428638070464), powerIntervalFromScaled (1999311823252450761/1000000000000000000:ℚ) (27472559836253,27512823263064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (46348154052134,46676868899863), powerIntervalFromScaled (260019/128000:ℚ) (46549540414038,46880620220227)⟩,⟨powerIntervalFromScaled (2481947098765452449/1000000000000000000:ℚ) (37660840396748,37733279943889), powerIntervalFromScaled (2544739904246150761/1000000000000000000:ℚ) (39058751241394,39135946574297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9086966762566,9090958565279), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43867818386658,44167745852107), powerIntervalFromScaled (271425029413/137053184000:ℚ) (44052530251778,44354579442305)⟩,⟨powerIntervalFromScaled (1112405847658470109/500000000000000000:ℚ) (32107174853041,32161495512127), powerIntervalFromScaled (1141519894691347373/500000000000000000:ℚ) (33340277140290,33398507992022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41157123615297,41426339410290), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41335597178743,41606810039146)⟩,⟨powerIntervalFromScaled (976871109090420109/500000000000000000:ℚ) (26563947326386,26601582539645), powerIntervalFromScaled (1004131424533397373/500000000000000000:ℚ) (27652160275994,27692948423557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (46549540414038,46880620220227), powerIntervalFromScaled (130269/64000:ℚ) (46751397629137,47084851999639)⟩,⟨powerIntervalFromScaled (1246491949027470109/500000000000000000:ℚ) (37905382487557,37978648615982), powerIntervalFromScaled (1278033522558047373/500000000000000000:ℚ) (39312619661034,39390686554450)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (247/256:ℚ) (9249456914710,9252767805257)⟩ ![
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (44052530251778,44354579442305), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44237660648470,44541839994024)⟩,⟨powerIntervalFromScaled (2234137652546773367/1000000000000000000:ℚ) (32303687228030,32358626487436), powerIntervalFromScaled (1146312946139362467/500000000000000000:ℚ) (33544679620534,33603565109935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41335597178743,41606810039146), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41514487191700,41787705380915)⟩,⟨powerIntervalFromScaled (1962444345243273367/1000000000000000000:ℚ) (26736715793352,26774847317934), powerIntervalFromScaled (1008606215483912467/500000000000000000:ℚ) (27832099232012,27873414789521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (46751397629137,47084851999639), powerIntervalFromScaled (261057/128000:ℚ) (46953725857068,47289564410579)⟩,⟨powerIntervalFromScaled (2504024390282673367/1000000000000000000:ℚ) (38150503774072,38224600743659), powerIntervalFromScaled (1283699166967112467/500000000000000000:ℚ) (39567097916029,39646040856100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9249456914710,9252767805257), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44237660648470,44541839994024), powerIntervalFromScaled (40871271271/20557977600:ℚ) (44423209714260,44729527655814)⟩,⟨powerIntervalFromScaled (2243462040616329311/1000000000000000000:ℚ) (32500543089700,32556103773082), powerIntervalFromScaled (230221075876646801/100000000000000000:ℚ) (33749448085705,33808991200506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41514487191700,41787705380915), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41693793795082,41969025587760)⟩,⟨powerIntervalFromScaled (1971144694939329311/1000000000000000000:ℚ) (26909800651809,26948431023563), powerIntervalFromScaled (202616055196106801/100000000000000000:ℚ) (28012375300591,28054220951692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (46953725857068,47289564410579), powerIntervalFromScaled (32697/16000:ℚ) (47156525257207,47494757625242)⟩,⟨powerIntervalFromScaled (2515068561476129311/1000000000000000000:ℚ) (38396203255298,38471135324014), powerIntervalFromScaled (257873375570926801/100000000000000000:ℚ) (39822184999452,39902008470624)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (249/256:ℚ) (9413507052021,9416117266125)⟩ ![
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (44423209714260,44729527655814), powerIntervalFromScaled (546000396007/274106368000:ℚ) (44609177586453,44917642575989)⟩,⟨powerIntervalFromScaled (18022278747538799/8000000000000000:ℚ) (32697741059784,32753925984980), powerIntervalFromScaled (2311794371574357823/1000000000000000000:ℚ) (33954581129138,34014784851239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41693793795082,41969025587760), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41873517129568,42150770811596)⟩,⟨powerIntervalFromScaled (15838746012196399/8000000000000000:ℚ) (27083200531348,27122332280598), powerIntervalFromScaled (2035107195135057823/1000000000000000000:ℚ) (28192987083814,28235365506609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (47156525257207,47494757625242), powerIntervalFromScaled (52419/25600:ℚ) (47359795988666,47700431815548)⟩,⟨powerIntervalFromScaled (20208931181896399/8000000000000000:ℚ) (38642479935233,38718251359136), powerIntervalFromScaled (2590073295530257823/1000000000000000000:ℚ) (40077879909354,40158588394371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9413507052021,9416117266125), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (44609177586453,44917642575989), powerIntervalFromScaled (820575762601/411159552000:ℚ) (44795564402136,45106184902632)⟩,⟨powerIntervalFromScaled (2262106045019277449/1000000000000000000:ℚ) (32895279765375,32952091744412), powerIntervalFromScaled (2321376713513843851/1000000000000000000:ℚ) (34160077349500,34220944654970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41873517129568,42150770811596), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42053657335607,42332941204094)⟩,⟨powerIntervalFromScaled (1988539999330777449/1000000000000000000:ℚ) (27256914067329,27296549718876), powerIntervalFromScaled (2044052343660043851/1000000000000000000:ℚ) (28373933189500,28416847056543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (47359795988666,47700431815548), powerIntervalFromScaled (131307/64000:ℚ) (47563538210294,47906587153133)⟩,⟨powerIntervalFromScaled (2537167885240577449/1000000000000000000:ℚ) (38889332822815,38965947856055), powerIntervalFromScaled (2601416938563943851/1000000000000000000:ℚ) (40334181648674,40415779628577)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (251/256:ℚ) (9579119440673,9581009060955)⟩ ![
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (44795564402136,45106184902632), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44982370298177,45295154783589)⟩,⟨powerIntervalFromScaled (454285125883753121/200000000000000000:ℚ) (33093157838885,33150599677979), powerIntervalFromScaled (1165478883739000909/500000000000000000:ℚ) (34365935350729,34427469209807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42053657335607,42332941204094), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42234214553417,42515536916674)⟩,⟨powerIntervalFromScaled (399446984553173121/200000000000000000:ℚ) (27430939900832,27471081973952), powerIntervalFromScaled (1026497990393250909/500000000000000000:ℚ) (28555212231128,28598664209430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (47563538210294,47906587153133), powerIntervalFromScaled (263133/128000:ℚ) (47767752080680,48113223809356)⟩,⟨powerIntervalFromScaled (509644602046913121/200000000000000000:ℚ) (39136760931873,39214223826686), powerIntervalFromScaled (1306382335027350909/500000000000000000:ℚ) (40591089225202,40673581179326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9579119440673,9581009060955), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44982370298177,45295154783589), powerIntervalFromScaled (137287683297/68526592000:ℚ) (45169595411226,45484552366476)⟩,⟨powerIntervalFromScaled (142546473799285261/62500000000000000:ℚ) (33291373917988,33349448417542), powerIntervalFromScaled (2340537516442346463/1000000000000000000:ℚ) (34572153742014,34634357119109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42234214553417,42515536916674), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42415188922985,42698558100514)⟩,⟨powerIntervalFromScaled (125370500394535261/62500000000000000:ℚ) (27605276678583,27645927687033), powerIntervalFromScaled (2061938089846146463/1000000000000000000:ℚ) (28736822827818,28780815578846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (47767752080680,48113223809356), powerIntervalFromScaled (65913/32000:ℚ) (47972437758155,48320341955299)⟩,⟨powerIntervalFromScaled (159955109939929011/62500000000000000:ℚ) (39384763281076,39463078287785), powerIntervalFromScaled (2624116475324646463/1000000000000000000:ℚ) (40848601651549,40931992057523)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (253/256:ℚ) (9746296331958,9747445288778)⟩ ![
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (45169595411226,45484552366476), powerIntervalFromScaled (330120507349/164463820800:ℚ) (45357239877715,45674377798676)⟩,⟨powerIntervalFromScaled (1145029941676196859/500000000000000000:ℚ) (33489926645577,33548636600189), powerIntervalFromScaled (470023188692568001/200000000000000000:ℚ) (34778731137724,34841606991418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42415188922985,42698558100514), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42596580584071,42882004906547)⟩,⟨powerIntervalFromScaled (1007309617264146859/500000000000000000:ℚ) (27779923052918,27821085504935), powerIntervalFromScaled (414175730849988001/200000000000000000:ℚ) (28918763604248,28963299783925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (47972437758155,48320341955299), powerIntervalFromScaled (264171/128000:ℚ) (48177595400789,48527941761767)⟩,⟨powerIntervalFromScaled (1285172059022646859/500000000000000000:ℚ) (39633338893898,39712510260912), powerIntervalFromScaled (527094467954388001/200000000000000000:ℚ) (41106717945076,41191011278820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9746296331958,9747445288778), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (45357239877715,45674377798676), powerIntervalFromScaled (826876436963/411159552000:ℚ) (45545303833861,45864631227342)⟩,⟨powerIntervalFromScaled (114968726070440891/50000000000000000:ℚ) (33688814669713,33748162868175), powerIntervalFromScaled (1179846515837814149/500000000000000000:ℚ) (34985666157366,35049217440413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42596580584071,42882004906547), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42778389676205,43065877485462)⟩,⟨powerIntervalFromScaled (101165429602220891/50000000000000000:ℚ) (27954877681718,27996554080023), powerIntervalFromScaled (1039908828743814149/500000000000000000:ℚ) (29101033190607,29146115449315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (48177595400789,48527941761767), powerIntervalFromScaled (26469/12800:ℚ) (48383225166393,48736023399289)⟩,⟨powerIntervalFromScaled (129070503685810891/50000000000000000:ℚ) (39882486798550,39962518772367), powerIntervalFromScaled (1323416124435164149/500000000000000000:ℚ) (41365437127852,41450637863573)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (255/256:ℚ) (9915039962508,9915428034788)⟩ ![
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (45545303833861,45864631227342), powerIntervalFromScaled (32488298257/16123904000:ℚ) (45733787415664,46055312799395)⟩,⟨powerIntervalFromScaled (577171869832773007/250000000000000000:ℚ) (33888036643585,33948025868885), powerIntervalFromScaled (1184634382148364031/500000000000000000:ℚ) (35192957425551,35257187084878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42778389676205,43065877485462), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42960616338692,43250175987708)⟩,⟨powerIntervalFromScaled (507999015891373007/250000000000000000:ℚ) (28130139228356,28172332070156), powerIntervalFromScaled (1044377541564014031/500000000000000000:ℚ) (29283630222556,29329261205136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (48383225166393,48736023399289), powerIntervalFromScaled (265209/128000:ℚ) (48589327212524,48944587038122)⟩,⟨powerIntervalFromScaled (648119903146073007/250000000000000000:ℚ) (40132206027949,40213102853146), powerIntervalFromScaled (1329098094084714031/500000000000000000:ℚ) (41624758226631,41710870836823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915039962508,9915428034788), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (45733787415664,46055312799395), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45922690758910,46246422661530)⟩,⟨powerIntervalFromScaled (1158999370783087231/500000000000000000:ℚ) (34087591225456,34148224254784), powerIntervalFromScaled (594710781155233837/250000000000000000:ℚ) (35400603571938,35465514548648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42960616338692,43250175987708), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43143260710609,43434900563487)⟩,⟨powerIntervalFromScaled (1020340816934487231/500000000000000000:ℚ) (28305706361653,28348418138642), powerIntervalFromScaled (524422728704158837/250000000000000000:ℚ) (29466553341149,29512735686901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (48589327212524,48944587038122), powerIntervalFromScaled (519/250:ℚ) (48795901696479,49153632848245)⟩,⟨powerIntervalFromScaled (1301776360626087231/500000000000000000:ℚ) (40382495619670,40464261538912), powerIntervalFromScaled (667391035823108837/250000000000000000:ℚ) (41884680272766,41971709228209)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T0Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T0Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T0Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T0Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T0Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T0Pack4Fast.wy smallRowParametersB7T0Pack4Fast.wz smallRowParametersB7T0Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T1Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5059140273129/8000000000000:ℚ),(4047532273129/8000000000000:ℚ),(263893/1000000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (232871063/1606092000:ℚ) (148502010273,151397562012)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (466769703841,473377589280)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19589068013,20157456410), powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527391294123858421/1000000000000000000:ℚ) (3927205502527,3932520632067)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (148502010273,151397562012), powerIntervalFromScaled (882523/3212184:ℚ) (598215756042,605994372679)⟩,⟨powerIntervalFromScaled (28940054107466203/62500000000000000:ℚ) (3247333126111,3252622703192), powerIntervalFromScaled (708069938504455381/1000000000000000000:ℚ) (6039303118232,6043711868184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (466769703841,473377589280), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1129748061232,1141105308624)⟩,⟨powerIntervalFromScaled (25595610757809953/62500000000000000:ℚ) (2714033436982,2719160121348), powerIntervalFromScaled (676243169147655381/1000000000000000000:ℚ) (5646889543321,5651561236664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026), powerIntervalFromScaled (1066432811/3212184000:ℚ) (903795392962,913816072651)⟩,⟨powerIntervalFromScaled (27016168482641203/62500000000000000:ℚ) (2936863152956,2942074803107), powerIntervalFromScaled (692242700302755381/1000000000000000000:ℚ) (5843119081846,5847664052881)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (598215756042,605994372679), powerIntervalFromScaled (1090913437/3212184000:ℚ) (949637663646,959948716135)⟩,⟨powerIntervalFromScaled (625018357119018643/1000000000000000000:ℚ) (5033083587261,5038086324993), powerIntervalFromScaled (46635259080539623/62500000000000000:ℚ) (6519776476045,6523813267443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1129748061232,1141105308624), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1580977197402,1594410916821)⟩,⟨powerIntervalFromScaled (561572137050418643/1000000000000000000:ℚ) (4304515134680,4309768771394), powerIntervalFromScaled (43313182173102123/62500000000000000:ℚ) (5852594085279,5857132693690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (903795392962,913816072651), powerIntervalFromScaled (79676453/200761500:ℚ) (1333693520800,1346075890624)⟩,⟨powerIntervalFromScaled (586405639670118643/1000000000000000000:ℚ) (4585397649797,4590574175927), powerIntervalFromScaled (44725386349789623/62500000000000000:ℚ) (6133432851635,6137772951855)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (949637663646,959948716135), powerIntervalFromScaled (2390217311/6424368000:ℚ) (1158572485412,1170084268997)⟩,⟨powerIntervalFromScaled (171780246944755219/250000000000000000:ℚ) (5780072857372,5784659597485), powerIntervalFromScaled (187177784277285657/250000000000000000:ℚ) (6552312662016,6556322370651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1580977197402,1594410916821), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1837576520541,1851912461313)⟩,⟨powerIntervalFromScaled (154734542136855219/250000000000000000:ℚ) (4961719177096,4966753616100), powerIntervalFromScaled (171394295933385657/250000000000000000:ℚ) (5761111613547,5765710721747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1333693520800,1346075890624), powerIntervalFromScaled (2758036933/6424368000:ℚ) (1582843127088,1596284064387)⟩,⟨powerIntervalFromScaled (161125252060005219/250000000000000000:ℚ) (5263907025486,5268797308286), powerIntervalFromScaled (177576387848435657/250000000000000000:ℚ) (6067178604894,6071567244605)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/6424368000:ℚ) (1158572485412,1170084268997), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (87699108554657621/125000000000000000:ℚ) (5958770662118,5963236462446), powerIntervalFromScaled (30519156639489299/40000000000000000:ℚ) (6735515639026,6739368523797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1837576520541,1851912461313), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119)⟩,⟨powerIntervalFromScaled (78605220137745121/125000000000000000:ℚ) (5078123975657,5083105951009), powerIntervalFromScaled (27803140498973299/40000000000000000:ℚ) (5878119463687,5882640821109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/6424368000:ℚ) (1582843127088,1596284064387), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (81863744999457621/125000000000000000:ℚ) (5388559132720,5393382556368), powerIntervalFromScaled (28822074072785299/40000000000000000:ℚ) (6195454655586,6199748379056)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (561399637/1284873600:ℚ) (1644741130729,1658415835228)⟩,⟨powerIntervalFromScaled (355631832847920029/500000000000000000:ℚ) (6079137563093,6083517518422), powerIntervalFromScaled (772481047417737229/1000000000000000000:ℚ) (6858406776641,6862150415536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2414043751815,2429833868657)⟩,⟨powerIntervalFromScaled (317060931176470029/500000000000000000:ℚ) (5140532204105,5145484457078), powerIntervalFromScaled (699978603345937229/1000000000000000000:ℚ) (5938752901552,5943232639351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2151179775470,2166395885608)⟩,⟨powerIntervalFromScaled (330232830328920029/500000000000000000:ℚ) (5455466847826,5460252658208), powerIntervalFromScaled (725973331651937229/1000000000000000000:ℚ) (6263669135267,6267910815024)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1644741130729,1658415835228), powerIntervalFromScaled (5822386807/12848736000:ℚ) (1780756807797,1794908056195)⟩,⟨powerIntervalFromScaled (730361862785651899/1000000000000000000:ℚ) (6319059049329,6323257678992), powerIntervalFromScaled (381212263440018937/500000000000000000:ℚ) (6728367387876,6732226527992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2414043751815,2429833868657), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2571517205605,2587587160450)⟩,⟨powerIntervalFromScaled (651093952360151899/1000000000000000000:ℚ) (5342753831385,5347602313288), powerIntervalFromScaled (342747132385718937/500000000000000000:ℚ) (5760093746122,5764693515709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2151179775470,2166395885608), powerIntervalFromScaled (6558026051/12848736000:ℚ) (2308074139462,2323649543657)⟩,⟨powerIntervalFromScaled (677487714039451899/1000000000000000000:ℚ) (5662077542309,5666739775219), powerIntervalFromScaled (355890331202968937/500000000000000000:ℚ) (6085593679851,6089968932720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (5822386807/12848736000:ℚ) (1780756807797,1794908056195), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1922640479826,1937237882384)⟩,⟨powerIntervalFromScaled (731579105372492873/1000000000000000000:ℚ) (6334449725020,6338636267858), powerIntervalFromScaled (23862827688446111/31250000000000000:ℚ) (6743661972333,6747507714979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2571517205605,2587587160450), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2734390581379,2750703359977)⟩,⟨powerIntervalFromScaled (650232557613192873/1000000000000000000:ℚ) (5332431190730,5337285241491), powerIntervalFromScaled (21391701445296111/31250000000000000:ℚ) (5748315673996,5752923077780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6558026051/12848736000:ℚ) (2308074139462,2323649543657), powerIntervalFromScaled (845802061/1606092000:ℚ) (2470963544444,2486860102422)⟩,⟨powerIntervalFromScaled (676616883368692873/1000000000000000000:ℚ) (5651448871420,5656117731008), powerIntervalFromScaled (11107480513496493/15625000000000000:ℚ) (6074332278618,6078715727550)⟩⟩]))

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1922640479826,1937237882384), powerIntervalFromScaled (6239167681/12848736000:ℚ) (2070429414239,2085440322435)⟩,⟨powerIntervalFromScaled (731598107454436277/1000000000000000000:ℚ) (6334690078776,6338876432428), powerIntervalFromScaled (381799676954391929/500000000000000000:ℚ) (6743518357296,6747364225976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2734390581379,2750703359977), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2902691333361,2919208214897)⟩,⟨powerIntervalFromScaled (648221318208236277/1000000000000000000:ℚ) (5308353765484,5313220693116), powerIntervalFromScaled (341212171876741929/500000000000000000:ℚ) (5722449056635,5727073103808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2470963544444,2486860102422), powerIntervalFromScaled (278992277/513949440:ℚ) (2639881846783,2656059329013)⟩,⟨powerIntervalFromScaled (674536206796636277/1000000000000000000:ℚ) (5626079303061,5630763862912), powerIntervalFromScaled (354383523723491929/500000000000000000:ℚ) (6047990908813,6052393411040)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (6239167681/12848736000:ℚ) (2070429414239,2085440322435), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2224159836660,2239549394562)⟩,⟨powerIntervalFromScaled (365209550894335021/500000000000000000:ℚ) (6319782508052,6323980570771), powerIntervalFromScaled (762391386520725311/1000000000000000000:ℚ) (6727940154444,6731799668079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2902691333361,2919208214897), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3076446297243,3093126885794)⟩,⟨powerIntervalFromScaled (322530676332735021/500000000000000000:ℚ) (5270593946171,5275480749810), powerIntervalFromScaled (679165194608525311/1000000000000000000:ℚ) (5682569290282,5687218665772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (278992277/513949440:ℚ) (2639881846783,2656059329013), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2814862058113,2831278188388)⟩,⟨powerIntervalFromScaled (335623111203035021/500000000000000000:ℚ) (5586038279153,5590747281963), powerIntervalFromScaled (705446143266325311/1000000000000000000:ℚ) (6006639151405,6011071229358)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2224159836660,2239549394562), powerIntervalFromScaled (1331189711/2569747200:ℚ) (2383866993436,2399598186314)⟩,⟨powerIntervalFromScaled (182010630906831503/250000000000000000:ℚ) (6289766306345,6293987790739), powerIntervalFromScaled (759987066956629533/1000000000000000000:ℚ) (6696967388976,6700853876633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3076446297243,3093126885794), powerIntervalFromScaled (40954383353/68526592000:ℚ) (3255681720291,3272483974900)⟩,⟨powerIntervalFromScaled (160188486192181503/250000000000000000:ℚ) (5219260013147,5224173209873), powerIntervalFromScaled (674758420898329533/1000000000000000000:ℚ) (5628787028904,5633469920919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2814862058113,2831278188388), powerIntervalFromScaled (7391587799/12848736000:ℚ) (2995936390741,3012546886704)⟩,⟨powerIntervalFromScaled (166686913397081503/250000000000000000:ℚ) (5531434338752,5536176004859), powerIntervalFromScaled (700916844811329533/1000000000000000000:ℚ) (5950385017384,5954856668116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (1331189711/2569747200:ℚ) (2383866993436,2399598186314), powerIntervalFromScaled (429021187/803046000:ℚ) (2549585208537,2565618908934)⟩,⟨powerIntervalFromScaled (724469012822555743/1000000000000000000:ℚ) (6244717788423,6248974035227), powerIntervalFromScaled (378193553945364671/500000000000000000:ℚ) (6650676619345,6654603035026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/68526592000:ℚ) (3255681720291,3272483974900), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3440423289246,3457303552715)⟩,⟨powerIntervalFromScaled (635300548444455743/1000000000000000000:ℚ) (5154496496898,5159441948764), powerIntervalFromScaled (334602817602614671/500000000000000000:ℚ) (5561248522686,5565972450502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7391587799/12848736000:ℚ) (2995936390741,3012546886704), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148)⟩,⟨powerIntervalFromScaled (661041412601155743/1000000000000000000:ℚ) (5462415552110,5467197387888), powerIntervalFromScaled (347590084080114671/500000000000000000:ℚ) (5879375350160,5883895854665)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2549585208537,2565618908934), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2899187804884,2915700903624)⟩,⟨powerIntervalFromScaled (10967087837106567/15625000000000000:ℚ) (5962502511360,5966965702604), powerIntervalFromScaled (190695142156517929/250000000000000000:ℚ) (6732957888096,6736813012384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3440423289246,3457303552715), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3826524962776,3843423944260)⟩,⟨powerIntervalFromScaled (9517520586112817/15625000000000000:ℚ) (4847177902243,4852260109416), powerIntervalFromScaled (168424190138792929/250000000000000000:ℚ) (5615854182845,5620545023899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148), powerIntervalFromScaled (801675911/1284873600:ℚ) (3576035103397,3592943509624)⟩,⟨powerIntervalFromScaled (9908896265231567/15625000000000000:ℚ) (5141094705224,5146046685298), powerIntervalFromScaled (174856364885317929/250000000000000000:ℚ) (5931898508941,5936382996739)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2899187804884,2915700903624), powerIntervalFromScaled (384895037/642436800:ℚ) (3273225637223,3290037325693)⟩,⟨powerIntervalFromScaled (343777482640120643/500000000000000000:ℚ) (5785406575145,5789989819945), powerIntervalFromScaled (748448327350879289/1000000000000000000:ℚ) (6548953072591,6552965588546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3826524962776,3843423944260), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4234946541442,4251670886308)⟩,⟨powerIntervalFromScaled (295695804609370643/500000000000000000:ℚ) (4642463557073,4647621323650), powerIntervalFromScaled (655714611561679289/1000000000000000000:ℚ) (5398233472806,5403051531819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (801675911/1284873600:ℚ) (3576035103397,3592943509624), powerIntervalFromScaled (527096249/803046000:ℚ) (3993796345998,4010646827829)⟩,⟨powerIntervalFromScaled (307747007533320643/500000000000000000:ℚ) (4921437347811,4926489026512), powerIntervalFromScaled (680763597499579289/1000000000000000000:ℚ) (5702116755450,5706753766410)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3273225637223,3290037325693), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918)⟩,⟨powerIntervalFromScaled (626083471672678597/1000000000000000000:ℚ) (5045618105904,5050615123890), powerIntervalFromScaled (372725714862785033/500000000000000000:ℚ) (6510681145398,6514725465713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4234946541442,4251670886308), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5119493492060,5135240837556)⟩,⟨powerIntervalFromScaled (523797998308878597/1000000000000000000:ℚ) (3888178966903,3893497545799), powerIntervalFromScaled (324639669651835033/500000000000000000:ℚ) (5321015513168,5325875688804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (3993796345998,4010646827829), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (545235810866078597/1000000000000000000:ℚ) (4122822924609,4128112418585), powerIntervalFromScaled (336697179424035033/500000000000000000:ℚ) (5612172128390,5616865224708)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (359065952741712769/500000000000000000:ℚ) (6165082417174,6169398964196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5119493492060,5135240837556), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (307870325397112769/500000000000000000:ℚ) (4924318483665,4929368945095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (318604559051662769/500000000000000000:ℚ) (5177133290974,5182067601739)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15558674784499,15590400411940)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (215675020597/500000000000:ℚ) (2927848940051,2933057641050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2356527034761/5000000000000:ℚ) (3332349489245,3337652729069)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102), powerIntervalFromScaled (527096249/401523000:ℚ) (18048848970948,18098030086147)⟩,⟨powerIntervalFromScaled (5565977496753759/31250000000000000:ℚ) (804244192358,807182791310), powerIntervalFromScaled (313598501031285033/500000000000000000:ℚ) (5058732904455,5063723889690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15558674784499,15590400411940), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19133513618971,19190810767564)⟩,⟨powerIntervalFromScaled (9185974699597509/31250000000000000:ℚ) (1672017289384,1676350294979), powerIntervalFromScaled (368237535102135033/500000000000000000:ℚ) (6396472870425,6400610157714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15955563153720,15989954069522), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19800720869682,19863153332767)⟩,⟨powerIntervalFromScaled (5213125426706567/15625000000000000:ℚ) (2011827122028,2016500803900), powerIntervalFromScaled (401854663362285033/500000000000000000:ℚ) (7267178575867,7270536233065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (18048848970948,18098030086147), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875)⟩,⟨powerIntervalFromScaled (213305073156720029/500000000000000000:ℚ) (2880969341597,2886162054585), powerIntervalFromScaled (481012677910914671/500000000000000000:ℚ) (9450142791159,9450916207330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19133513618971,19190810767564), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133)⟩,⟨powerIntervalFromScaled (267538305557870029/500000000000000000:ℚ) (4011086575718,4016392399369), powerIntervalFromScaled (529655239223814671/500000000000000000:ℚ) (10876817249654,10878142115102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19800720869682,19863153332767), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24096754193924,24194615525689)⟩,⟨powerIntervalFromScaled (300898668093420029/500000000000000000:ℚ) (4762274630210,4767389723711), powerIntervalFromScaled (579427679901614671/500000000000000000:ℚ) (12399393476039,12403258443887)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24363263348417,24463446988870)⟩,⟨powerIntervalFromScaled (190813188280105219/250000000000000000:ℚ) (6739047357612,6742897147772), powerIntervalFromScaled (42792034536617299/40000000000000000:ℚ) (11034296803084,11035870736485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25250345868345,25358356190990)⟩,⟨powerIntervalFromScaled (214931981190780219/250000000000000000:ℚ) (8018860558000,8021422936242), powerIntervalFromScaled (46371671345097299/40000000000000000:ℚ) (12406205682369,12410082651321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24096754193924,24194615525689), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26416055809575,26534570693002)⟩,⟨powerIntervalFromScaled (239606208517780219/250000000000000000:ℚ) (9398519951982,9399363646188), powerIntervalFromScaled (51076529353145299/40000000000000000:ℚ) (14284310185527,14291693264838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24363263348417,24463446988870), powerIntervalFromScaled (252516587/160609200:ℚ) (26696067852639,26817142046705)⟩,⟨powerIntervalFromScaled (901959563574218643/1000000000000000000:ℚ) (8600742531032,8602618761294), powerIntervalFromScaled (77019995347708373/62500000000000000:ℚ) (13562499702849,13568490088093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25250345868345,25358356190990), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27493477670573,27621914552009)⟩,⟨powerIntervalFromScaled (990667815567018643/1000000000000000000:ℚ) (9863966331791,9864161836562), powerIntervalFromScaled (82049823505858373/62500000000000000:ℚ) (14873621721551,14882181251402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26416055809575,26534570693002), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28850660561380,28991874406281)⟩,⟨powerIntervalFromScaled (1107238809690018643/1000000000000000000:ℚ) (11602069801738,11604568475608), powerIntervalFromScaled (90612072595058373/62500000000000000:ℚ) (17190940865698,17204443554522)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26696067852639,26817142046705), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27905694136234,28037979494750)⟩,⟨powerIntervalFromScaled (1089821325194708547/1000000000000000000:ℚ) (11336807211155,11338868704586), powerIntervalFromScaled (1271338089006755381/1000000000000000000:ℚ) (14193425815876,14200630567720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27493477670573,27621914552009), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28653723047294,28793064098115)⟩,⟨powerIntervalFromScaled (1169562306988108547/1000000000000000000:ℚ) (12566858958859,12571020519261), powerIntervalFromScaled (1346846549343255381/1000000000000000000:ℚ) (15439682152512,15449403665977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28850660561380,28991874406281), powerIntervalFromScaled (10676873539/6424368000:ℚ) (30111452430415,30264802290601)⟩,⟨powerIntervalFromScaled (1305280596068808547/1000000000000000000:ℚ) (14749559737738,14757868737518), powerIntervalFromScaled (1494020368591855381/1000000000000000000:ℚ) (17961250619264,17976500221693)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27905694136234,28037979494750), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29144270801077,29288288357288)⟩,⟨powerIntervalFromScaled (116276255602849933/100000000000000000:ℚ) (12460423362869,12464396040781), powerIntervalFromScaled (337735914420324547/250000000000000000:ℚ) (15508242190635,15518106509578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28653723047294,28793064098115), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29839866833736,29990581374283)⟩,⟨powerIntervalFromScaled (123756544713449933/100000000000000000:ℚ) (13646794164289,13652944370100), powerIntervalFromScaled (355293239845199547/250000000000000000:ℚ) (16698154139263,16710565441944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (30111452430415,30264802290601), powerIntervalFromScaled (1360657997/803046000:ℚ) (31401367743200,31567388162582)⟩,⟨powerIntervalFromScaled (138333838544659933/100000000000000000:ℚ) (16053676086862,16064692026000), powerIntervalFromScaled (394713409552674547/250000000000000000:ℚ) (19468136490083,19486940388919)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29144270801077,29288288357288), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30411896514257,30568174996149)⟩,⟨powerIntervalFromScaled (617987722585094659/500000000000000000:ℚ) (13621225812749,13627327461401), powerIntervalFromScaled (357720260201553077/250000000000000000:ℚ) (16864803875433,16877581928130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29839866833736,29990581374283), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31051991461190,31214555250619)⟩,⟨powerIntervalFromScaled (652767524218044659/500000000000000000:ℚ) (14753754155791,14762071601078), powerIntervalFromScaled (373879766563303077/250000000000000000:ℚ) (17987539046329,18002849124496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31401367743200,31567388162582), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32720502364143,32899735398683)⟩,⟨powerIntervalFromScaled (730842569691244659/500000000000000000:ℚ) (17397019701382,17410984916051), powerIntervalFromScaled (416009270264903077/250000000000000000:ℚ) (21019090356350,21041729480924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30411896514257,30568174996149), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31708668333169,31877744058667)⟩,⟨powerIntervalFromScaled (81840622150816203/62500000000000000:ℚ) (14818335101807,14826782799812), powerIntervalFromScaled (12089108923642059/8000000000000000:ℚ) (18262237404131,18278182740612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31051991461190,31214555250619), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32290178103407,32465073257670)⟩,⟨powerIntervalFromScaled (85841215569147453/62500000000000000:ℚ) (15886715472741,15897375992824), powerIntervalFromScaled (12558972282844459/8000000000000000:ℚ) (19306788510366,19325203497078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32720502364143,32899735398683), powerIntervalFromScaled (226040897/128487360:ℚ) (34068950646131,34261945764883)⟩,⟨powerIntervalFromScaled (96269408712603703/62500000000000000:ℚ) (18778769633066,18795925667970), powerIntervalFromScaled (13996470288614859/8000000000000000:ℚ) (22613284646344,22640039244864)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31708668333169,31877744058667), powerIntervalFromScaled (22076840893/12848736000:ℚ) (32368013936599,32543691747157)⟩,⟨powerIntervalFromScaled (282297169560539519/200000000000000000:ℚ) (16532384066866,16544432951826), powerIntervalFromScaled (1524364723198558421/1000000000000000000:ℚ) (18495863815167,18512354154840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32290178103407,32465073257670), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32919069713254,33100313308101)⟩,⟨powerIntervalFromScaled (293927364965299519/200000000000000000:ℚ) (17535246374043,17549523815604), powerIntervalFromScaled (1580026879292958421/1000000000000000000:ℚ) (19489242901588,19508097819201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (34068950646131,34261945764883), powerIntervalFromScaled (22812480137/12848736000:ℚ) (34754196494734,34954280996783)⟩,⟨powerIntervalFromScaled (329502815819779519/200000000000000000:ℚ) (20715338790985,20737213301095), powerIntervalFromScaled (1765423648161158421/1000000000000000000:ℚ) (22913023384573,22940570368685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (22076840893/12848736000:ℚ) (32368013936599,32543691747157), powerIntervalFromScaled (2228523133/1284873600:ℚ) (33034681762306,33217098537852)⟩,⟨powerIntervalFromScaled (1449111151135792673/1000000000000000000:ℚ) (17179145583130,17192621906632), powerIntervalFromScaled (391003407281353379/250000000000000000:ℚ) (19201789097579,19219952045461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32919069713254,33100313308101), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33554506718130,33742221630434)⟩,⟨powerIntervalFromScaled (1504216728801292673/1000000000000000000:ℚ) (18140341838629,18156004537343), powerIntervalFromScaled (404131484595903379/250000000000000000:ℚ) (20149431849856,20169899170070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (34754196494734,34954280996783), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35446805482101,35654119471339)⟩,⟨powerIntervalFromScaled (1687729406949292673/1000000000000000000:ℚ) (21457057504816,21480810299517), powerIntervalFromScaled (451928930618528379/250000000000000000:ℚ) (23718091416261,23747794666900)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (33034681762306,33217098537852), powerIntervalFromScaled (22493621767/12848736000:ℚ) (33708683514527,33897977055734)⟩,⟨powerIntervalFromScaled (297359682000609831/200000000000000000:ℚ) (17834741018207,17849700372150), powerIntervalFromScaled (1603734730799072461/1000000000000000000:ℚ) (19917279934280,19937176625820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33554506718130,33742221630434), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34196498929227,34390808808475)⟩,⟨powerIntervalFromScaled (307756181117089831/200000000000000000:ℚ) (18751572820864,18768664589492), powerIntervalFromScaled (1653017906073172461/1000000000000000000:ℚ) (20816364228226,20838492329711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35446805482101,35654119471339), powerIntervalFromScaled (23229261011/12848736000:ℚ) (36146788999753,36361473480225)⟩,⟨powerIntervalFromScaled (345602156396509831/200000000000000000:ℚ) (22208166687914,22233859509970), powerIntervalFromScaled (1850084373248172461/1000000000000000000:ℚ) (24533327657961,24565254874186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (33708683514527,33897977055734), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34390030807007,34586339829342)⟩,⟨powerIntervalFromScaled (304909306897175993/200000000000000000:ℚ) (18499081837675,18515579714397), powerIntervalFromScaled (1643526821922445943/1000000000000000000:ℚ) (20642247347591,20663938831556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34196498929227,34390808808475), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34845056086556,35046085350168)⟩,⟨powerIntervalFromScaled (314665615191175993/200000000000000000:ℚ) (19368829310368,19387393608932), powerIntervalFromScaled (1689501374005045943/1000000000000000000:ℚ) (21489927388349,21513764292413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (36146788999753,36361473480225), powerIntervalFromScaled (2929706431/1606092000:ℚ) (36854158353943,37076355224211)⟩,⟨powerIntervalFromScaled (353671416601695993/200000000000000000:ℚ) (22968581302402,22996275786845), powerIntervalFromScaled (1892528361409345943/1000000000000000000:ℚ) (25358646209944,25392864997210)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34390030807007,34586339829342), powerIntervalFromScaled (22910402641/12848736000:ℚ) (35078735164526,35282199292395)⟩,⟨powerIntervalFromScaled (1562354462112380573/1000000000000000000:ℚ) (19172082275782,19190174067074), powerIntervalFromScaled (336677745345241847/200000000000000000:ℚ) (21376605033826,21400152270967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34845056086556,35046085350168), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35500187860086,35708061688796)⟩,⟨powerIntervalFromScaled (1607856990067280573/1000000000000000000:ℚ) (19992003788434,20012083724158), powerIntervalFromScaled (345194993273261847/200000000000000000:ℚ) (22170011118803,22195604488911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (36854158353943,37076355224211), powerIntervalFromScaled (4729208377/2569747200:ℚ) (37568924767044,37798776814639)⟩,⟨powerIntervalFromScaled (1808767216805980573/1000000000000000000:ℚ) (23738218696581,23767976369901), powerIntervalFromScaled (387009295790121847/200000000000000000:ℚ) (26193963501157,26230541370104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (35078735164526,35282199292395), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35774808024386,35985567785369)⟩,⟨powerIntervalFromScaled (1600221156735288219/1000000000000000000:ℚ) (19853659173127,19873400169351), powerIntervalFromScaled (1723319298709334173/1000000000000000000:ℚ) (22120269211165,22145733072990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35500187860086,35708061688796), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36161903850836,36376748184144)⟩,⟨powerIntervalFromScaled (1642366426291288219/1000000000000000000:ℚ) (20620991102420,20642629429756), powerIntervalFromScaled (1762437338586834173/1000000000000000000:ℚ) (22856507525470,22883904666851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (37568924767044,37798776814639), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38291099378913,38528750274868)⟩,⟨powerIntervalFromScaled (1849240116987088219/1000000000000000000:ℚ) (24516998477836,24548880757252), powerIntervalFromScaled (1977637547659234173/1000000000000000000:ℚ) (27039198168320,27078202533652)⟩⟩])

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35774808024386,35985567785369), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36478260737865,36696457557036)⟩,⟨powerIntervalFromScaled (65525824298953123/40000000000000000:ℚ) (20543731827568,20565177216856), powerIntervalFromScaled (1763317419453180667/1000000000000000000:ℚ) (22873158479591,22900599747229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36161903850836,36376748184144), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36830213591957,37052155123643)⟩,⟨powerIntervalFromScaled (67074207604753123/40000000000000000:ℚ) (21255688349367,21278927470084), powerIntervalFromScaled (1798887176113880667/1000000000000000000:ℚ) (23549310920547,23578558779881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38291099378913,38528750274868), powerIntervalFromScaled (24062822759/12848736000:ℚ) (39020693248216,39266287541678)⟩,⟨powerIntervalFromScaled (75590989717061123/40000000000000000:ℚ) (25304842395034,25338910587821), powerIntervalFromScaled (2020300417917380667/1000000000000000000:ℚ) (27894270943823,27935769123260)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36478260737865,36696457557036), powerIntervalFromScaled (46862757467/25697472000:ℚ) (36832758063811,37054726725415)⟩,⟨powerIntervalFromScaled (84619706830277717/50000000000000000:ℚ) (21543621947763,21567596405645), powerIntervalFromScaled (883683296723014189/500000000000000000:ℚ) (22949817150825,22977461796591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36830213591957,37052155123643), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37166844079716,37392381955261)⟩,⟨powerIntervalFromScaled (86379471100737717/50000000000000000:ℚ) (22200267801502,22225940027400), powerIntervalFromScaled (900566058215314189/500000000000000000:ℚ) (23592192815232,23621556209325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (39020693248216,39266287541678), powerIntervalFromScaled (9666807191/5139494400:ℚ) (39388275838357,39637896309459)⟩,⟨powerIntervalFromScaled (97331869382032717/50000000000000000:ℚ) (26423152375644,26460384334970), powerIntervalFromScaled (1012841775925214189/500000000000000000:ℚ) (28002756039004,28044573362420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (46862757467/25697472000:ℚ) (36832758063811,37054726725415), powerIntervalFromScaled (367743343/200761500:ℚ) (37189104571628,37414880765962)⟩,⟨powerIntervalFromScaled (1711576560309333433/1000000000000000000:ℚ) (21900743919324,21925638170258), powerIntervalFromScaled (1787234832175876241/1000000000000000000:ℚ) (23327127451456,23355778513426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37166844079716,37392381955261), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37505126549775,37734292723481)⟩,⟨powerIntervalFromScaled (1744985161899833433/1000000000000000000:ℚ) (22527104819555,22553632659298), powerIntervalFromScaled (1819176027927776241/1000000000000000000:ℚ) (23937749267497,23968047794831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9666807191/5139494400:ℚ) (39388275838357,39637896309459), powerIntervalFromScaled (6067803299/3212184000:ℚ) (39757717353721,40011400466643)⟩,⟨powerIntervalFromScaled (1967128337763933433/1000000000000000000:ℚ) (26829855552484,26868255313086), powerIntervalFromScaled (2046886802243976241/1000000000000000000:ℚ) (28431345673915,28474429783351)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (37189104571628,37414880765962), powerIntervalFromScaled (47279538341/25697472000:ℚ) (37547301656654,37776921184644)⟩,⟨powerIntervalFromScaled (432693268816441179/250000000000000000:ℚ) (22259970990079,22285798991726), powerIntervalFromScaled (28236236524484867/15625000000000000:ℚ) (23706674216087,23736346606488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37505126549775,37734292723481), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37845062175153,38077888694373)⟩,⟨powerIntervalFromScaled (440593818270116179/250000000000000000:ℚ) (22855333402438,22882727432972), powerIntervalFromScaled (57412996516872859/31250000000000000:ℚ) (24284803452641,24316048462091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (39757717353721,40011400466643), powerIntervalFromScaled (48750816829/25697472000:ℚ) (40129019154379,40386801481581)⟩,⟨powerIntervalFromScaled (496908588368766179/250000000000000000:ℚ) (27238807921536,27278390976103), powerIntervalFromScaled (64628348976897859/31250000000000000:ℚ) (28862325141064,28906692569383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (47279538341/25697472000:ℚ) (37547301656654,37776921184644), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37907350709109,38140849481969)⟩,⟨powerIntervalFromScaled (874991781335159271/500000000000000000:ℚ) (22621293871382,22648069568263), powerIntervalFromScaled (91350969042497827/50000000000000000:ℚ) (24088448100578,24119156720061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37845062175153,38077888694373), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38186652124818,38423171129687)⟩,⟨powerIntervalFromScaled (889879807260109271/500000000000000000:ℚ) (23184941405866,23213212159804), powerIntervalFromScaled (92762577281087827/50000000000000000:ℚ) (24633342965003,24665545760869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (40129019154379,40386801481581), powerIntervalFromScaled (24479603633/12848736000:ℚ) (40502182595562,40764100817468)⟩,⟨powerIntervalFromScaled (1004077656221409271/500000000000000000:ℚ) (27650000393116,27690782220269), powerIntervalFromScaled (104467225719992827/50000000000000000:ℚ) (29295685280456,29341352548141)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37907350709109,38140849481969), powerIntervalFromScaled (9539263843/5139494400:ℚ) (38269253114137,38506667153033)⟩,⟨powerIntervalFromScaled (884603952548900697/500000000000000000:ℚ) (22984703398536,23012440721994), powerIntervalFromScaled (923467717374133289/500000000000000000:ℚ) (24472439882852,24504199620437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38186652124818,38423171129687), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38529897563719,38770141286889)⟩,⟨powerIntervalFromScaled (898569023334350697/500000000000000000:ℚ) (23515916802835,23545074768474), powerIntervalFromScaled (936641424066933289/500000000000000000:ℚ) (24983355515020,25016527357019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (40502182595562,40764100817468), powerIntervalFromScaled (49167597703/25697472000:ℚ) (40877209027701,41143299932375)⟩,⟨powerIntervalFromScaled (1014345546871550697/500000000000000000:ℚ) (28063423987842,28105420052112), powerIntervalFromScaled (1055299356341233289/500000000000000000:ℚ) (29731417041103,29778400656204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (38269253114137,38506667153033), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38633010251848,38874375687560)⟩,⟨powerIntervalFromScaled (223555748309414859/125000000000000000:ℚ) (23350190527563,23378903395731), powerIntervalFromScaled (1866867173449575457/1000000000000000000:ℚ) (24858640459762,24891466192785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38529897563719,38770141286889), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38874799652816,39118800419191)⟩,⟨powerIntervalFromScaled (226813803929189859/125000000000000000:ℚ) (23848247680995,23878303302337), powerIntervalFromScaled (1891309646612675457/1000000000000000000:ℚ) (25334828926665,25368981029932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (40877209027701,41143299932375), powerIntervalFromScaled (2468799407/1284873600:ℚ) (41254099796465,41524400279296)⟩,⟨powerIntervalFromScaled (256155197228964859/125000000000000000:ℚ) (28479069834006,28522295585795), powerIntervalFromScaled (2131869632623175457/1000000000000000000:ℚ) (30169511478468,30217827936556)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38633010251848,38874375687560), powerIntervalFromScaled (48113100089/25697472000:ℚ) (38998623497353,39243976569947)⟩,⟨powerIntervalFromScaled (1807697692057832367/1000000000000000000:ℚ) (23717746332129,23747448649902), powerIntervalFromScaled (58962952268068589/31250000000000000:ℚ) (25247040844078,25280947438146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38874799652816,39118800419191), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39221359549111,39469149775582)⟩,⟨powerIntervalFromScaled (1831876632154632367/1000000000000000000:ℚ) (24181922240156,24212885916927), powerIntervalFromScaled (14916654633919491/7812500000000000:ℚ) (25687751134980,25722894670069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (41254099796465,41524400279296), powerIntervalFromScaled (49584378577/25697472000:ℚ) (41632856242799,41907403306182)⟩,⟨powerIntervalFromScaled (2069806646519532367/1000000000000000000:ℚ) (28896929165052,28941400040615), powerIntervalFromScaled (16821540204700741/7812500000000000:ℚ) (30609959751975,30659625536095)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (38998623497353,39243976569947), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39366094220809,39615471279306)⟩,⟨powerIntervalFromScaled (1826962908402339121/1000000000000000000:ℚ) (24087362000547,24118067659548), powerIntervalFromScaled (190677720916866107/100000000000000000:ℚ) (25637632161602,25672634470540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39221359549111,39469149775582), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39569578405678,39821190600863)⟩,⟨powerIntervalFromScaled (1849236513578139121/1000000000000000000:ℚ) (24516928789839,24548810877513), powerIntervalFromScaled (192734914132436107/100000000000000000:ℚ) (26042110183714,26078256276595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (41632856242799,41907403306182), powerIntervalFromScaled (24896384507/12848736000:ℚ) (42013479702956,42292310455983)⟩,⟨powerIntervalFromScaled (2090386182946939121/1000000000000000000:ℚ) (29316993317123,29362724738537), powerIntervalFromScaled (217446112683636107/100000000000000000:ℚ) (31052753122633,31103784703257)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39366094220809,39615471279306), powerIntervalFromScaled (48529880963/25697472000:ℚ) (39735423787456,39988861289505)⟩,⟨powerIntervalFromScaled (1846241523344631053/1000000000000000000:ℚ) (24459028832916,24490751711471), powerIntervalFromScaled (30105550963108381/15625000000000000:ℚ) (26030405648353,26066518514160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39569578405678,39821190600863), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39919457371687,40174924135674)⟩,⟨powerIntervalFromScaled (1866589941831531053/1000000000000000000:ℚ) (24853255746930,24886066556753), powerIntervalFromScaled (60792548320494887/31250000000000000:ℚ) (26397894222992,26435053955059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (42013479702956,42292310455983), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42395971508539,42679123166684)⟩,⟨powerIntervalFromScaled (2110980071559331053/1000000000000000000:ℚ) (29739253726696,29786261101838), powerIntervalFromScaled (68618170292401137/31250000000000000:ℚ) (31497882950703,31550296785686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (39735423787456,39988861289505), powerIntervalFromScaled (243691357/128487360:ℚ) (40106613557655,40364148069208)⟩,⟨powerIntervalFromScaled (373106685195050717/200000000000000000:ℚ) (24832738238340,24865492201450), powerIntervalFromScaled (12167178186033921/6250000000000000:ℚ) (26425352647878,26462590900682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39919457371687,40174924135674), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40270997592443,40530351616525)⟩,⟨powerIntervalFromScaled (376787356879670717/200000000000000000:ℚ) (25190891633383,25224641432398), powerIntervalFromScaled (6135527701553523/3125000000000000:ℚ) (26755091507098,26793275915168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42395971508539,42679123166684), powerIntervalFromScaled (784524217/401523000:ℚ) (42780332986531,43067842871343)⟩,⟨powerIntervalFromScaled (426317639616710717/200000000000000000:ℚ) (30163701928294,30212000650815), powerIntervalFromScaled (1732123429671037/781250000000000:ℚ) (31945340693467,31999153228005)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (40106613557655,40364148069208), powerIntervalFromScaled (48946661837/25697472000:ℚ) (40479664886927,40741333081917)⟩,⟨powerIntervalFromScaled (1884838506616804927/1000000000000000000:ℚ) (25208481732260,25242280631574), powerIntervalFromScaled (1966756834657864937/1000000000000000000:ℚ) (26822464608639,26860843066651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40270997592443,40530351616525), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40624200209404,40887474275830)⟩,⟨powerIntervalFromScaled (1901276910095604927/1000000000000000000:ℚ) (25529825074042,25564524085114), powerIntervalFromScaled (1981370954049164937/1000000000000000000:ℚ) (27113690392312,27152910468636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (42780332986531,43067842871343), powerIntervalFromScaled (2016717613/1027898880:ℚ) (43166565459333,43458470998129)⟩,⟨powerIntervalFromScaled (2152210449504404927/1000000000000000000:ℚ) (30590329552270,30639935001574), powerIntervalFromScaled (2238470626279064937/1000000000000000000:ℚ) (32395117903055,32450345569644)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (40479664886927,40741333081917), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40854579125993,41120417786014)⟩,⟨powerIntervalFromScaled (952078328400893219/500000000000000000:ℚ) (25586250933870,25621108607665), powerIntervalFromScaled (1986780118735537711/1000000000000000000:ℚ) (27221733081506,27261266550982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40624200209404,40887474275830), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40979066360217,41246293341935)⟩,⟨powerIntervalFromScaled (959305094524743219/500000000000000000:ℚ) (25870044794481,25905703196325), powerIntervalFromScaled (1999367674327637711/1000000000000000000:ℚ) (27473679334817,27513946027082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (43166565459333,43458470998129), powerIntervalFromScaled (25313165381/12848736000:ℚ) (43554670244799,43851008970360)⟩,⟨powerIntervalFromScaled (1086423357021193219/500000000000000000:ℚ) (31019128322668,31070055863890), powerIntervalFromScaled (2259839237170137711/1000000000000000000:ℚ) (32847206224353,32903865442744)⟩⟩])

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (245/256:ℚ) (9086966762566,9090958565279)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40854579125993,41120417786014), powerIntervalFromScaled (19703698997/10278988800:ℚ) (41042735257495,41310672976685)⟩,⟨powerIntervalFromScaled (1932589606151352449/1000000000000000000:ℚ) (26145464075272,26181903902711), powerIntervalFromScaled (1987745179891950761/1000000000000000000:ℚ) (27241023418073,27280612907550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40979066360217,41246293341935), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41157123615297,41426339410290)⟩,⟨powerIntervalFromScaled (1945038329573752449/1000000000000000000:ℚ) (26391496627147,26428638070464), powerIntervalFromScaled (1999311823252450761/1000000000000000000:ℚ) (27472559836253,27512823263064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (43554670244799,43851008970360), powerIntervalFromScaled (101461051961/51394944000:ℚ) (43749425165375,44047994591986)⟩,⟨powerIntervalFromScaled (2202598718031952449/1000000000000000000:ℚ) (31640634971059,31693494034324), powerIntervalFromScaled (2261477341422050761/1000000000000000000:ℚ) (32881944259065,32938713852355)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9086966762566,9090958565279), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (19703698997/10278988800:ℚ) (41042735257495,41310672976685), powerIntervalFromScaled (49363442711/25697472000:ℚ) (41231357620808,41501403634794)⟩,⟨powerIntervalFromScaled (971151691200320109/500000000000000000:ℚ) (26337381921060,26374368757366), powerIntervalFromScaled (998861104315797373/500000000000000000:ℚ) (27440703057960,27480873589856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41157123615297,41426339410290), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41335597178743,41606810039146)⟩,⟨powerIntervalFromScaled (976871109090420109/500000000000000000:ℚ) (26563947326386,26601582539645), powerIntervalFromScaled (1004131424533397373/500000000000000000:ℚ) (27652160275994,27692948423557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101461051961/51394944000:ℚ) (43749425165375,44047994591986), powerIntervalFromScaled (50834721199/25697472000:ℚ) (43944648656269,44245458206536)⟩,⟨powerIntervalFromScaled (1106486186594320109/500000000000000000:ℚ) (31858245909630,31911785478138), powerIntervalFromScaled (1136063832902897373/500000000000000000:ℚ) (33108078934776,33165568338655)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (247/256:ℚ) (9249456914710,9252767805257)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (41231357620808,41501403634794), powerIntervalFromScaled (98935275859/51394944000:ℚ) (41420446383437,41692609941217)⟩,⟨powerIntervalFromScaled (1952020389449773367/1000000000000000000:ℚ) (26529804606265,26567341930775), powerIntervalFromScaled (1003851443499012467/500000000000000000:ℚ) (27640913968058,27681669208529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41335597178743,41606810039146), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41514487191700,41787705380915)⟩,⟨powerIntervalFromScaled (1962444345243273367/1000000000000000000:ℚ) (26736715793352,26774847317934), powerIntervalFromScaled (1008606215483912467/500000000000000000:ℚ) (27832099232012,27873414789521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (43944648656269,44245458206536), powerIntervalFromScaled (20375566567/10278988800:ℚ) (44140340880949,44443399990578)⟩,⟨powerIntervalFromScaled (2223349492995873367/1000000000000000000:ℚ) (32076398195538,32130622131026), powerIntervalFromScaled (1141390945967062467/500000000000000000:ℚ) (33334783475648,33392996757969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9249456914710,9252767805257), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (98935275859/51394944000:ℚ) (41420446383437,41692609941217), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41610001712597,41884292076513)⟩,⟨powerIntervalFromScaled (1961740614113029311/1000000000000000000:ℚ) (26722731118402,26760822408769), powerIntervalFromScaled (201768720083636801/100000000000000000:ℚ) (27841655130893,27882998744589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41514487191700,41787705380915), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41693793795082,41969025587760)⟩,⟨powerIntervalFromScaled (1971144694939329311/1000000000000000000:ℚ) (26909800651809,26948431023563), powerIntervalFromScaled (202616055196106801/100000000000000000:ℚ) (28012375300591,28054220951692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20375566567/10278988800:ℚ) (44140340880949,44443399990578), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44336502002605,44641820120379)⟩,⟨powerIntervalFromScaled (2233730063864229311/1000000000000000000:ℚ) (32295090825598,32350002988006), powerIntervalFromScaled (229344000522296801/100000000000000000:ℚ) (33562056872939,33620998099951)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (249/256:ℚ) (9413507052021,9416117266125)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41610001712597,41884292076513), powerIntervalFromScaled (99352056733/51394944000:ℚ) (41800023775208,42076450220935)⟩,⟨powerIntervalFromScaled (15771712346208399/8000000000000000:ℚ) (26916160450909,26954809183096), powerIntervalFromScaled (2027675136068957823/1000000000000000000:ℚ) (28042925534877,28084861184943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41693793795082,41969025587760), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41873517129568,42150770811596)⟩,⟨powerIntervalFromScaled (15838746012196399/8000000000000000:ℚ) (27083200531348,27122332280598), powerIntervalFromScaled (2035107195135057823/1000000000000000000:ℚ) (28192987083814,28235365506609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44336502002605,44641820120379), powerIntervalFromScaled (102294613709/51394944000:ℚ) (44533132184149,44840718771916)⟩,⟨powerIntervalFromScaled (17952912578214799/8000000000000000:ℚ) (32514322802009,32569927049479), powerIntervalFromScaled (2304101991167057823/1000000000000000000:ℚ) (33789898123271,33849571359622)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9413507052021,9416117266125), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (99352056733/51394944000:ℚ) (41800023775208,42076450220935), powerIntervalFromScaled (9956044717/5139494400:ℚ) (41990512737898,42269084554420)⟩,⟨powerIntervalFromScaled (1981190663894777449/1000000000000000000:ℚ) (27110091603070,27149301251349), powerIntervalFromScaled (2037666678692643851/1000000000000000000:ℚ) (28244724174203,28287255522275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41873517129568,42150770811596), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42053657335607,42332941204094)⟩,⟨powerIntervalFromScaled (1988539999330777449/1000000000000000000:ℚ) (27256914067329,27296549718876), powerIntervalFromScaled (2044052343660043851/1000000000000000000:ℚ) (28373933189500,28416847056543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102294613709/51394944000:ℚ) (44533132184149,44840718771916), powerIntervalFromScaled (51251502073/25697472000:ℚ) (44730231588221,45040096120866)⟩,⟨powerIntervalFromScaled (2254501504788877449/1000000000000000000:ℚ) (32734093132300,32790393321171), powerIntervalFromScaled (2314767835337243851/1000000000000000000:ℚ) (34018306228535,34078715537266)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (251/256:ℚ) (9579119440673,9581009060955)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (41990512737898,42269084554420), powerIntervalFromScaled (99768837607/51394944000:ℚ) (42181468767009,42462195256600)⟩,⟨powerIntervalFromScaled (398184092598993121/200000000000000000:ℚ) (27304523579949,27344297616902), powerIntervalFromScaled (1023830907389550909/500000000000000000:ℚ) (28447050048793,28490180754999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42053657335607,42332941204094), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42234214553417,42515536916674)⟩,⟨powerIntervalFromScaled (399446984553173121/200000000000000000:ℚ) (27430939900832,27471081973952), powerIntervalFromScaled (1026497990393250909/500000000000000000:ℚ) (28555212231128,28598664209430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (44730231588221,45040096120866), powerIntervalFromScaled (102711394583/51394944000:ℚ) (44927800377181,45239952342618)⟩,⟨powerIntervalFromScaled (452978469605453121/200000000000000000:ℚ) (32954400829279,33011400814091), powerIntervalFromScaled (1162718761690450909/500000000000000000:ℚ) (34247280195857,34308429638402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9579119440673,9581009060955), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (99768837607/51394944000:ℚ) (42181468767009,42462195256600), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42372892028590,42655782506797)⟩,⟨powerIntervalFromScaled (125040839229485261/62500000000000000:ℚ) (27499455392325,27539797288842), powerIntervalFromScaled (2057660530474446463/1000000000000000000:ℚ) (28649902164246,28693635887198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42234214553417,42515536916674), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42415188922985,42698558100514)⟩,⟨powerIntervalFromScaled (125370500394535261/62500000000000000:ℚ) (27605276678583,27645927687033), powerIntervalFromScaled (2061938089846146463/1000000000000000000:ℚ) (28736822827818,28780815578846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102711394583/51394944000:ℚ) (44927800377181,45239952342618), powerIntervalFromScaled (5145989251/2569747200:ℚ) (45125838713120,45440287612264)⟩,⟨powerIntervalFromScaled (142205411793060261/62500000000000000:ℚ) (33175244910955,33232948544442), powerIntervalFromScaled (2336111041021146463/1000000000000000000:ℚ) (34476819037538,34538712673721)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (253/256:ℚ) (9746296331958,9747445288778)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42372892028590,42655782506797), powerIntervalFromScaled (100185618481/51394944000:ℚ) (42564782688407,42849846484027)⟩,⟨powerIntervalFromScaled (1005194772544396859/500000000000000000:ℚ) (27694886056626,27735799281902), powerIntervalFromScaled (413532562399588001/200000000000000000:ℚ) (28853279531752,28897619928550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42415188922985,42698558100514), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42596580584071,42882004906547)⟩,⟨powerIntervalFromScaled (1007309617264146859/500000000000000000:ℚ) (27779923052918,27821085504935), powerIntervalFromScaled (414175730849988001/200000000000000000:ℚ) (28918763604248,28963299783925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (45125838713120,45440287612264), powerIntervalFromScaled (103128175457/51394944000:ℚ) (45324346757853,45641102104610)⟩,⟨powerIntervalFromScaled (1142842106770896859/500000000000000000:ℚ) (33396624400510,33455035533606), powerIntervalFromScaled (469357674811248001/200000000000000000:ℚ) (34706921771002,34769563659036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9746296331958,9747445288778), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (100185618481/51394944000:ℚ) (42564782688407,42849846484027), powerIntervalFromScaled (50197004459/25697472000:ℚ) (42757140911935,43044387366999)⟩,⟨powerIntervalFromScaled (101006440123900891/50000000000000000:ℚ) (27890814594868,27932302616404), powerIntervalFromScaled (1038834322820664149/500000000000000000:ℚ) (29057181168032,29102131894258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42596580584071,42882004906547), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42778389676205,43065877485462)⟩,⟨powerIntervalFromScaled (101165429602220891/50000000000000000:ℚ) (27954877681718,27996554080023), powerIntervalFromScaled (1039908828743814149/500000000000000000:ℚ) (29101033190607,29146115449315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (45324346757853,45641102104610), powerIntervalFromScaled (51668282947/25697472000:ℚ) (45523324672925,45842395994168)⟩,⟨powerIntervalFromScaled (114804260471130891/50000000000000000:ℚ) (33618538326225,33677660808056), powerIntervalFromScaled (1178734754179114149/500000000000000000:ℚ) (34937587418729,35000981615212)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (255/256:ℚ) (9915039962508,9915428034788)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (42757140911935,43044387366999), powerIntervalFromScaled (20120479871/10278988800:ℚ) (42949966864367,43239405334118)⟩,⟨powerIntervalFromScaled (507467796784623007/250000000000000000:ℚ) (28087240034583,28129306318185), powerIntervalFromScaled (1043839008884514031/500000000000000000:ℚ) (29261606095293,29307170805012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42778389676205,43065877485462), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42960616338692,43250175987708)⟩,⟨powerIntervalFromScaled (507999015891373007/250000000000000000:ℚ) (28130139228356,28172332070156), powerIntervalFromScaled (1044377541564014031/500000000000000000:ℚ) (29283630222556,29329261205136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (45523324672925,45842395994168), powerIntervalFromScaled (103544956331/51394944000:ℚ) (45722772619609,46044169455162)⟩,⟨powerIntervalFromScaled (576622390809373007/250000000000000000:ℚ) (33840985721435,33900823399324), powerIntervalFromScaled (1184077214936714031/500000000000000000:ℚ) (35168815008221,35232965568135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915039962508,9915428034788), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (20120479871/10278988800:ℚ) (42949966864367,43239405334118), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43143260710609,43434900563487)⟩,⟨powerIntervalFromScaled (1019808343218237231/500000000000000000:ℚ) (28284161408768,28326809418545), powerIntervalFromScaled (524422728704158837/250000000000000000:ℚ) (29466553341149,29512735686901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42960616338692,43250175987708), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43143260710609,43434900563487)⟩,⟨powerIntervalFromScaled (1020340816934487231/500000000000000000:ℚ) (28305706361653,28348418138642), powerIntervalFromScaled (524422728704158837/250000000000000000:ℚ) (29466553341149,29512735686901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (45722772619609,46044169455162), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45922690758910,46246422661530)⟩,⟨powerIntervalFromScaled (1158448630980337231/500000000000000000:ℚ) (34063965624475,34124522343937), powerIntervalFromScaled (594710781155233837/250000000000000000:ℚ) (35400603571938,35465514548648)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T1Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T1Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (739617643/2141456000:ℚ) (985121671236,995650444462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (466769703841,473377589280)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19589068013,20157456410), powerIntervalFromScaled (51813019/171316480:ℚ) (737555434563,746428597321)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (523416641681558421/1000000000000000000:ℚ) (3884044301524,3889363212756)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (985121671236,995650444462), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1847109675803,1861475805112)⟩,⟨powerIntervalFromScaled (21093295154759953/62500000000000000:ℚ) (2045854485566,2050557448309), powerIntervalFromScaled (624407972408155381/1000000000000000000:ℚ) (5025904870936,5030910864130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (466769703841,473377589280), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1129748061232,1141105308624)⟩,⟨powerIntervalFromScaled (25595610757809953/62500000000000000:ℚ) (2714033436982,2719160121348), powerIntervalFromScaled (676243169147655381/1000000000000000000:ℚ) (5646889543321,5651561236664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (737555434563,746428597321), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1548683961640,1561991145809)⟩,⟨powerIntervalFromScaled (22965074275403703/62500000000000000:ℚ) (2316400064720,2321307723608), powerIntervalFromScaled (649164596075455381/1000000000000000000:ℚ) (5319641876583,5324502786833)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1847109675803,1861475805112), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2389005825242,2404747175770)⟩,⟨powerIntervalFromScaled (480538511155518643/1000000000000000000:ℚ) (3428144862348,3433459739487), powerIntervalFromScaled (38829672082033373/62500000000000000:ℚ) (4989106106061,4994128553725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1129748061232,1141105308624), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1580977197402,1594410916821)⟩,⟨powerIntervalFromScaled (561572137050418643/1000000000000000000:ℚ) (4304515134680,4309768771394), powerIntervalFromScaled (43313182173102123/62500000000000000:ℚ) (5852594085279,5857132693690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1548683961640,1561991145809), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2077352739394,2092381800880)⟩,⟨powerIntervalFromScaled (511775048644518643/1000000000000000000:ℚ) (3758496768332,3763822705977), powerIntervalFromScaled (40694832795552123/62500000000000000:ℚ) (5343034005077,5347882335428)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2389005825242,2404747175770), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2688408487125,2704657345968)⟩,⟨powerIntervalFromScaled (133415920020480219/250000000000000000:ℚ) (3995623278126,4000931009706), powerIntervalFromScaled (151193580237385657/250000000000000000:ℚ) (4796728230660,4801830240738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1580977197402,1594410916821), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1837576520541,1851912461313)⟩,⟨powerIntervalFromScaled (154734542136855219/250000000000000000:ℚ) (4961719177096,4966753616100), powerIntervalFromScaled (171394295933385657/250000000000000000:ℚ) (5761111613547,5765710721747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2077352739394,2092381800880), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2373395864091,2389106201561)⟩,⟨powerIntervalFromScaled (141304698630655219/250000000000000000:ℚ) (4345409338150,4350653357590), powerIntervalFromScaled (158984907383585657/250000000000000000:ℚ) (5162072901297,5167014640278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2688408487125,2704657345968), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453)⟩,⟨powerIntervalFromScaled (67438428021070121/125000000000000000:ℚ) (4059699935713,4064999200961), powerIntervalFromScaled (24399812632637299/40000000000000000:ℚ) (4857341297158,4862419422741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1837576520541,1851912461313), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119)⟩,⟨powerIntervalFromScaled (78605220137745121/125000000000000000:ℚ) (5078123975657,5083105951009), powerIntervalFromScaled (27803140498973299/40000000000000000:ℚ) (5878119463687,5882640821109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2373395864091,2389106201561), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458)⟩,⟨powerIntervalFromScaled (71394745596007621/125000000000000000:ℚ) (4412272613108,4417499710996), powerIntervalFromScaled (25659863124773299/40000000000000000:ℚ) (5228099103244,5233007807240)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453), powerIntervalFromScaled (60716279509/102789888000:ℚ) (3173608670886,3190360990782)⟩,⟨powerIntervalFromScaled (279034575070220029/500000000000000000:ℚ) (4265347136738,4270609457855), powerIntervalFromScaled (594774095731087371/1000000000000000000:ℚ) (4681303655834,4686448073200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2115183502508,2130309893119), powerIntervalFromScaled (34653708991/68526592000:ℚ) (2261942114688,2277417118775)⟩,⟨powerIntervalFromScaled (324681768670570029/500000000000000000:ℚ) (5322023552354,5326883188570), powerIntervalFromScaled (683958997666787371/1000000000000000000:ℚ) (5741257908670,5745869870371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458), powerIntervalFromScaled (115731354877/205579776000:ℚ) (2857761721422,2874228611436)⟩,⟨powerIntervalFromScaled (294841194037520029/500000000000000000:ℚ) (4622875937076,4628040257793), powerIntervalFromScaled (626387803055187371/1000000000000000000:ℚ) (5049201355328,5054196729924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (60716279509/102789888000:ℚ) (3173608670886,3190360990782), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3345056579303,3361902417177)⟩,⟨powerIntervalFromScaled (278798845199739563/500000000000000000:ℚ) (4260084226665,4265347675132), powerIntervalFromScaled (594136086508137229/1000000000000000000:ℚ) (4673969774531,4679116748345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/68526592000:ℚ) (2261942114688,2277417118775), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2414043751815,2429833868657)⟩,⟨powerIntervalFromScaled (325402272625739563/500000000000000000:ℚ) (5339284979629,5344135336128), powerIntervalFromScaled (685302742127937229/1000000000000000000:ℚ) (5757742936707,5762344232804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115731354877/205579776000:ℚ) (2857761721422,2874228611436), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3030075184669,3046716599890)⟩,⟨powerIntervalFromScaled (294558136064089563/500000000000000000:ℚ) (4616394028478,4621560491669), powerIntervalFromScaled (625720781454537229/1000000000000000000:ℚ) (5041348777826,5046347749054)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3345056579303,3361902417177), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3521397459227,3538297416399)⟩,⟨powerIntervalFromScaled (556022926765251899/1000000000000000000:ℚ) (4242519990078,4247787132776), powerIntervalFromScaled (296196491011318937/500000000000000000:ℚ) (4653951387617,4659105254643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2414043751815,2429833868657), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2571517205605,2587587160450)⟩,⟨powerIntervalFromScaled (651093952360151899/1000000000000000000:ℚ) (5342753831385,5347602313288), powerIntervalFromScaled (342747132385718937/500000000000000000:ℚ) (5760093746122,5764693515709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3030075184669,3046716599890), powerIntervalFromScaled (122032029239/205579776000:ℚ) (3207862238074,3224636568692)⟩,⟨powerIntervalFromScaled (587389011535951899/1000000000000000000:ℚ) (4596634999564,4601807912418), powerIntervalFromScaled (311945560743018937/500000000000000000:ℚ) (5019828730577,5024837467639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3521397459227,3538297416399), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3702652111894,3719565473595)⟩,⟨powerIntervalFromScaled (553346346251392873/1000000000000000000:ℚ) (4212719140411,4217992310120), powerIntervalFromScaled (18423325652727361/31250000000000000:ℚ) (4621318879578,4626483716152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2571517205605,2587587160450), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2734390581379,2750703359977)⟩,⟨powerIntervalFromScaled (650232557613192873/1000000000000000000:ℚ) (5332431190730,5337285241491), powerIntervalFromScaled (21391701445296111/31250000000000000:ℚ) (5748315673996,5752923077780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122032029239/205579776000:ℚ) (3207862238074,3224636568692), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3391148713663,3408012726148)⟩,⟨powerIntervalFromScaled (584501620996092873/1000000000000000000:ℚ) (4563664414973,4568847816128), powerIntervalFromScaled (9701561609415243/15625000000000000:ℚ) (4984709781865,4989734169138)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3702652111894,3719565473595), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3888840944928,3905725700745)⟩,⟨powerIntervalFromScaled (549569569623436277/1000000000000000000:ℚ) (4170781700863,4176062835014), powerIntervalFromScaled (292799095350991929/500000000000000000:ℚ) (4576177125133,4581356586296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2734390581379,2750703359977), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2902691333361,2919208214897)⟩,⟨powerIntervalFromScaled (648221318208236277/1000000000000000000:ℚ) (5308353765484,5313220693116), powerIntervalFromScaled (341212171876741929/500000000000000000:ℚ) (5722449056635,5727073103808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3391148713663,3408012726148), powerIntervalFromScaled (42777567867/68526592000:ℚ) (3579959902181,3596868767190)⟩,⟨powerIntervalFromScaled (580455262978936277/1000000000000000000:ℚ) (4517585987161,4522783468506), powerIntervalFromScaled (308374265262541929/500000000000000000:ℚ) (4936097804872,4941143264228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3888840944928,3905725700745), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4079983988500,4096796852071)⟩,⟨powerIntervalFromScaled (272347178018885021/500000000000000000:ℚ) (4116843317273,4122133797170), powerIntervalFromScaled (580550233451825311/1000000000000000000:ℚ) (4518665784306,4523862943450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2902691333361,2919208214897), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3076446297243,3093126885794)⟩,⟨powerIntervalFromScaled (322530676332735021/500000000000000000:ℚ) (5270593946171,5275480749810), powerIntervalFromScaled (679165194608525311/1000000000000000000:ℚ) (5682569290282,5687218665772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42777567867/68526592000:ℚ) (3579959902181,3596868767190), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3774320577645,3791227896782)⟩,⟨powerIntervalFromScaled (287625625783335021/500000000000000000:ℚ) (4458541967861,4463756496539), powerIntervalFromScaled (611438337726525311/1000000000000000000:ℚ) (4874136340615,4879207653973)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4079983988500,4096796852071), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4477211030683,4493745241107)⟩,⟨powerIntervalFromScaled (129656954537006503/250000000000000000:ℚ) (3832242246005,3837564779015), powerIntervalFromScaled (293387704192164671/500000000000000000:ℚ) (4589622114103,4594797286560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3076446297243,3093126885794), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3440423289246,3457303552715)⟩,⟨powerIntervalFromScaled (155567996746806503/250000000000000000:ℚ) (5000809074818,5005826331966), powerIntervalFromScaled (343564588755014671/500000000000000000:ℚ) (5780173497332,5784760171560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3774320577645,3791227896782), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4179787037504,4196545920964)⟩,⟨powerIntervalFromScaled (137086937540581503/250000000000000000:ℚ) (4157242945872,4162526521226), powerIntervalFromScaled (308670874734914671/500000000000000000:ℚ) (4943035039705,4948077534143)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4477211030683,4493745241107), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4894486484163,4910554046568)⟩,⟨powerIntervalFromScaled (7850129801256567/15625000000000000:ℚ) (3658431888896,3663759090139), powerIntervalFromScaled (142504496602867929/250000000000000000:ℚ) (4399413755397,4404644222100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3440423289246,3457303552715), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3826524962776,3843423944260)⟩,⟨powerIntervalFromScaled (9517520586112817/15625000000000000:ℚ) (4847177902243,4852260109416), powerIntervalFromScaled (168424190138792929/250000000000000000:ℚ) (5615854182845,5620545023899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4179787037504,4196545920964), powerIntervalFromScaled (72042194753/102789888000:ℚ) (4607736782527,4624143431831)⟩,⟨powerIntervalFromScaled (16595292773566259/31250000000000000:ℚ) (3967061660619,3972372688339), powerIntervalFromScaled (149940096432342929/250000000000000000:ℚ) (4738745540579,4743869361986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4894486484163,4910554046568), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5331958435647,5347361788688)⟩,⟨powerIntervalFromScaled (240911259490370643/500000000000000000:ℚ) (3441534392531,3446850585152), powerIntervalFromScaled (548918459422979289/1000000000000000000:ℚ) (4163565141118,4168847584429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3826524962776,3843423944260), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4234946541442,4251670886308)⟩,⟨powerIntervalFromScaled (295695804609370643/500000000000000000:ℚ) (4642463557073,4647621323650), powerIntervalFromScaled (655714611561679289/1000000000000000000:ℚ) (5398233472806,5403051531819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72042194753/102789888000:ℚ) (4607736782527,4624143431831), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5058351549933,5074190476751)⟩,⟨powerIntervalFromScaled (254569825087220643/500000000000000000:ℚ) (3730256761043,3735583450260), powerIntervalFromScaled (577593429586579289/1000000000000000000:ℚ) (4485085680155,4490292684133)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5331958435647,5347361788688), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727)⟩,⟨powerIntervalFromScaled (409171500691778597/1000000000000000000:ℚ) (2710565638453,2715690796664), powerIntervalFromScaled (269789074941585033/500000000000000000:ℚ) (4060477410832,4065776564322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4234946541442,4251670886308), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5119493492060,5135240837556)⟩,⟨powerIntervalFromScaled (523797998308878597/1000000000000000000:ℚ) (3888178966903,3893497545799), powerIntervalFromScaled (324639669651835033/500000000000000000:ℚ) (5321015513168,5325875688804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5058351549933,5074190476751), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083)⟩,⟨powerIntervalFromScaled (433093734156178597/1000000000000000000:ℚ) (2945154768679,2950369096208), powerIntervalFromScaled (283469419227285033/500000000000000000:ℚ) (4364740475871,4369979754996)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (250441971634012769/500000000000000000:ℚ) (3642227879421,3647554915491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5119493492060,5135240837556), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (307870325397112769/500000000000000000:ℚ) (4924318483665,4929368945095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6028271543081,6042283479083), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (262431422846062769/500000000000000000:ℚ) (3899731377550,3905048994189)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16765536873409,16805508080728)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (691076010091/1250000000000:ℚ) (4207320299324,4212594528341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15558674784499,15590400411940)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (215675020597/500000000000:ℚ) (2927848940051,2933057641050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17178643195481,17221530983632)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371539436477/625000000000:ℚ) (4677728304888,4682873970629)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16765536873409,16805508080728), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20252383069410,20318351341025)⟩,⟨powerIntervalFromScaled (12957418727441259/31250000000000000:ℚ) (2763623185172,2768770995881), powerIntervalFromScaled (424614563775185033/500000000000000000:ℚ) (7876213022168,7878934457762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15558674784499,15590400411940), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19133513618971,19190810767564)⟩,⟨powerIntervalFromScaled (9185974699597509/31250000000000000:ℚ) (1672017289384,1676350294979), powerIntervalFromScaled (368237535102135033/500000000000000000:ℚ) (6396472870425,6400610157714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17178643195481,17221530983632), powerIntervalFromScaled (12041662493/8565824000:ℚ) (20940186679960,21011628912229)⟩,⟨powerIntervalFromScaled (14248375983916259/31250000000000000:ℚ) (3174925042292,3180200445730), powerIntervalFromScaled (459278442335385033/500000000000000000:ℚ) (8832918826893,8834505172369)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20252383069410,20318351341025), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22129563754133,22210717550013)⟩,⟨powerIntervalFromScaled (710000446638936277/1000000000000000000:ℚ) (6063371918617,6067763315527), powerIntervalFromScaled (480232781117814671/500000000000000000:ℚ) (9427768144459,9428572071078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19133513618971,19190810767564), powerIntervalFromScaled (72457755163/51394944000:ℚ) (21071085852939,21143581854297)⟩,⟨powerIntervalFromScaled (598113501595036277/1000000000000000000:ℚ) (4719749058328,4724879803053), powerIntervalFromScaled (426875996332014671/500000000000000000:ℚ) (7937566310913,7940219789046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (20940186679960,21011628912229), powerIntervalFromScaled (75400312139/51394944000:ℚ) (22972193195771,23060408034387)⟩,⟨powerIntervalFromScaled (778780807693936277/1000000000000000000:ℚ) (6940267029023,6943936126844), powerIntervalFromScaled (522717305336514671/500000000000000000:ℚ) (10669612599572,10670614802045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22129563754133,22210717550013), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24096754193924,24194615525689)⟩,⟨powerIntervalFromScaled (417340812315970029/500000000000000000:ℚ) (7679896143187,7682830358879), powerIntervalFromScaled (34555241230589861/31250000000000000:ℚ) (11579591073213,11582052355542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (21071085852939,21143581854297), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133)⟩,⟨powerIntervalFromScaled (364416917256270029/500000000000000000:ℚ) (6299755562748,6303969275461), powerIntervalFromScaled (31444463688227361/31250000000000000:ℚ) (10090902920736,10091035250450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (22972193195771,23060408034387), powerIntervalFromScaled (1963766233/1284873600:ℚ) (25106013577609,25212740458263)⟩,⟨powerIntervalFromScaled (459472284397870029/500000000000000000:ℚ) (8838365332537,8839944770956), powerIntervalFromScaled (37736881644883611/31250000000000000:ℚ) (13167160500081,13172411558488)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24096754193924,24194615525689), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26154557046486,26270694292080)⟩,⟨powerIntervalFromScaled (239606208517780219/250000000000000000:ℚ) (9398519951982,9399363646188), powerIntervalFromScaled (50021023749457299/40000000000000000:ℚ) (13855763676950,13862313334854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25250345868345,25358356190990)⟩,⟨powerIntervalFromScaled (214931981190780219/250000000000000000:ℚ) (8018860558000,8021422936242), powerIntervalFromScaled (46371671345097299/40000000000000000:ℚ) (12406205682369,12410082651321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (25106013577609,25212740458263), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27342358931073,27469392137514)⟩,⟨powerIntervalFromScaled (264837693109905219/250000000000000000:ℚ) (10877420771888,10878746585573), powerIntervalFromScaled (54815815131193299/40000000000000000:ℚ) (15835042275151,15845593310524)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26154557046486,26270694292080), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27217621237767,27343498736745)⟩,⟨powerIntervalFromScaled (1123926418958092849/1000000000000000000:ℚ) (11858018857216,11860947709997), powerIntervalFromScaled (80309724660458373/62500000000000000:ℚ) (14415735269104,14423377705833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25250345868345,25358356190990), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26359046970959,26477042479925)⟩,⟨powerIntervalFromScaled (1033505301143992849/1000000000000000000:ℚ) (10492480511737,10493211507048), powerIntervalFromScaled (74894373055333373/62500000000000000:ℚ) (13019972801401,13024952978222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27342358931073,27469392137514), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28499194275661,28637070228672)⟩,⟨powerIntervalFromScaled (1242706607416792849/1000000000000000000:ℚ) (13729570753952,13735878638183), powerIntervalFromScaled (88394546485002123/62500000000000000:ℚ) (16580705386455,16592859666538)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27217621237767,27343498736745), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28303556008161,28439582695275)⟩,⟨powerIntervalFromScaled (1187395352509218643/1000000000000000000:ℚ) (12847345179674,12852010735879), powerIntervalFromScaled (677160365872397303/500000000000000000:ℚ) (15564825112134,15574807620720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26359046970959,26477042479925), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27493477670573,27621914552009)⟩,⟨powerIntervalFromScaled (1101537925828418643/1000000000000000000:ℚ) (11515034918031,11517389169024), powerIntervalFromScaled (636276958709097303/500000000000000000:ℚ) (14213230335860,14220473875042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28499194275661,28637070228672), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29681917060294,29831104224616)⟩,⟨powerIntervalFromScaled (1315552656298618643/1000000000000000000:ℚ) (14919183006445,14927834920411), powerIntervalFromScaled (746736442339447303/500000000000000000:ℚ) (17951650303058,17966877834174)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28303556008161,28439582695275), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29412431564937,29559021840738)⟩,⟨powerIntervalFromScaled (1250570140746908547/1000000000000000000:ℚ) (13856483673842,13863034715994), powerIntervalFromScaled (1423442323605555381/1000000000000000000:ℚ) (16737063611809,16749560328221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27493477670573,27621914552009), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28653723047294,28793064098115)⟩,⟨powerIntervalFromScaled (1169562306988108547/1000000000000000000:ℚ) (12566858958859,12571020519261), powerIntervalFromScaled (1346846549343255381/1000000000000000000:ℚ) (15439682152512,15449403665977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29681917060294,29831104224616), powerIntervalFromScaled (11523532303/6852659200:ℚ) (30890609885365,31051583175561)⟩,⟨powerIntervalFromScaled (1388406245960208547/1000000000000000000:ℚ) (16139539049686,16150738753999), powerIntervalFromScaled (1572698457087855381/1000000000000000000:ℚ) (19357523737504,19376060805726)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29412431564937,29559021840738), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29975493794433,30127522954434)⟩,⟨powerIntervalFromScaled (66888682345421631/50000000000000000:ℚ) (15288198851090,15297606406433), powerIntervalFromScaled (358716779348974547/250000000000000000:ℚ) (16933379739525,16946309404671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28653723047294,28793064098115), powerIntervalFromScaled (337086078367/205579776000:ℚ) (29243552457369,29388521183632)⟩,⟨powerIntervalFromScaled (63095139757206631/50000000000000000:ℚ) (14040030762433,14046936451855), powerIntervalFromScaled (340241735078924547/250000000000000000:ℚ) (15676371478130,15686587857112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (30890609885365,31051583175561), powerIntervalFromScaled (348856306271/205579776000:ℚ) (31504720529128,31671766968205)⟩,⟨powerIntervalFromScaled (74279573947561631/50000000000000000:ℚ) (17813626220342,17828537257699), powerIntervalFromScaled (397322879693249547/250000000000000000:ℚ) (19656164564066,19675424134353)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29975493794433,30127522954434), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30544317081696,30701890745391)⟩,⟨powerIntervalFromScaled (136974252184839933/100000000000000000:ℚ) (15824039197073,15834566950819), powerIntervalFromScaled (183575987717726453/125000000000000000:ℚ) (17517340907912,17531577815054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (29243552457369,29388521183632), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29839866833736,29990581374283)⟩,⟨powerIntervalFromScaled (129654838814199933/100000000000000000:ℚ) (14605844712140,14613865389794), powerIntervalFromScaled (174684620578876453/125000000000000000:ℚ) (16293580076227,16305111121722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348856306271/205579776000:ℚ) (31504720529128,31671766968205), powerIntervalFromScaled (88001660863/51394944000:ℚ) (32125354088082,32298594786187)⟩,⟨powerIntervalFromScaled (152266519531789933/100000000000000000:ℚ) (18465791036504,18482210980948), powerIntervalFromScaled (203534788227676453/125000000000000000:ℚ) (20363473719619,20384470597978)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30544317081696,30701890745391), powerIntervalFromScaled (57813506523/34263296000:ℚ) (31118909917326,31282134368869)⟩,⟨powerIntervalFromScaled (280326329131098869/200000000000000000:ℚ) (16364289296880,16375973146870), powerIntervalFromScaled (375569244519553077/250000000000000000:ℚ) (18106228588193,18121812401652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29839866833736,29990581374283), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30442676440001,30599255735902)⟩,⟨powerIntervalFromScaled (266237324171898869/200000000000000000:ℚ) (15178515043457,15187696631841), powerIntervalFromScaled (358497278695378077/250000000000000000:ℚ) (16918267200408,16931163418960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (32125354088082,32298594786187), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32752520538869,32932077389624)⟩,⟨powerIntervalFromScaled (311947069258818869/200000000000000000:ℚ) (19125217345431,19143197017397), powerIntervalFromScaled (416817820038428077/250000000000000000:ℚ) (21078708957553,21101498907831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (31118909917326,31282134368869), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31699280731351,31868262915601)⟩,⟨powerIntervalFromScaled (716719678397544659/500000000000000000:ℚ) (16908806702226,16921681993080), powerIntervalFromScaled (95992032587857701/62500000000000000:ℚ) (18699896100843,18716865914925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30442676440001,30599255735902), powerIntervalFromScaled (34653708991/20557977600:ℚ) (31051991461190,31214555250619)⟩,⟨powerIntervalFromScaled (682908004531294659/500000000000000000:ℚ) (15757913498491,15768301569881), powerIntervalFromScaled (91906359681720201/62500000000000000:ℚ) (17550302460065,17564614006169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32752520538869,32932077389624), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33386229784290,33572225459948)⟩,⟨powerIntervalFromScaled (798400209474694659/500000000000000000:ℚ) (19791780940530,19811370789925), powerIntervalFromScaled (106641798490026451/62500000000000000:ℚ) (21801743448116,21826381862731)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31699280731351,31868262915601), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32285437894173,32460285412788)⟩,⟨powerIntervalFromScaled (732582016785041761/500000000000000000:ℚ) (17457452092475,17471553616536), powerIntervalFromScaled (12555142006938859/8000000000000000:ℚ) (19298199833954,19316594173339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (31051991461190,31214555250619), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31667822005066,31836490818254)⟩,⟨powerIntervalFromScaled (700217553276991761/500000000000000000:ℚ) (16343915324128,16355555099834), powerIntervalFromScaled (12056106331311659/8000000000000000:ℚ) (18189558858372,18205335533233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33386229784290,33572225459948), powerIntervalFromScaled (72291530999/41115955200:ℚ) (34026491654505,34219049601180)⟩,⟨powerIntervalFromScaled (816929469431991761/500000000000000000:ℚ) (20465360623943,20486610729653), powerIntervalFromScaled (13962153357652459/8000000000000000:ℚ) (22532453304246,22558995203148)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32285437894173,32460285412788), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32580688956057,32758509696675)⟩,⟨powerIntervalFromScaled (30207499546893829/20000000000000000:ℚ) (18248777016787,18264691084643), powerIntervalFromScaled (1572865814981012161/1000000000000000000:ℚ) (19360528649556,19379072954405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31667822005066,31836490818254), powerIntervalFromScaled (702525191363/411159552000:ℚ) (31978183735876,32149950505936)⟩,⟨powerIntervalFromScaled (28972267768679829/20000000000000000:ℚ) (17170538448017,17183995539904), powerIntervalFromScaled (1512009895907112161/1000000000000000000:ℚ) (18277598977488,18293580016677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (34026491654505,34219049601180), powerIntervalFromScaled (726065647171/411159552000:ℚ) (34349082876258,34544968491280)⟩,⟨powerIntervalFromScaled (33689607067557829/20000000000000000:ℚ) (21396828875478,21420427743582), powerIntervalFromScaled (1751511694441512161/1000000000000000000:ℚ) (22650114394702,22676966046341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32580688956057,32758509696675), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32877389717490,33058210825087)⟩,⟨powerIntervalFromScaled (95395574912066203/62500000000000000:ℚ) (18530643950538,18547215793119), powerIntervalFromScaled (63576407239615527/40000000000000000:ℚ) (19658305411588,19677570185145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (702525191363/411159552000:ℚ) (31978183735876,32149950505936), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32290178103407,32465073257670)⟩,⟨powerIntervalFromScaled (91629917285934953/62500000000000000:ℚ) (17473351429805,17487488866438), powerIntervalFromScaled (61203856969947527/40000000000000000:ℚ) (18597398402131,18614126940937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (726065647171/411159552000:ℚ) (34349082876258,34544968491280), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34673315908194,34872560341162)⟩,⟨powerIntervalFromScaled (106448036913322453/62500000000000000:ℚ) (21743984274629,21768473729900), powerIntervalFromScaled (70833805303915527/40000000000000000:ℚ) (23015736976005,23043556806939)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32877389717490,33058210825087), powerIntervalFromScaled (357263534933/205579776000:ℚ) (33175541208410,33359389908988)⟩,⟨powerIntervalFromScaled (1542261981395895197/1000000000000000000:ℚ) (18813484161407,18830722310119), powerIntervalFromScaled (1605934539381658421/1000000000000000000:ℚ) (19957144734078,19977139134886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32290178103407,32465073257670), powerIntervalFromScaled (9451011543/5482127360:ℚ) (32603806349963,32781860413382)⟩,⟨powerIntervalFromScaled (1483540819987595197/1000000000000000000:ℚ) (17777768766328,17792597835069), powerIntervalFromScaled (1548181589821058421/1000000000000000000:ℚ) (18918912309491,18936400407807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34673315908194,34872560341162), powerIntervalFromScaled (732366321533/411159552000:ℚ) (34999191959164,35201826455100)⟩,⟨powerIntervalFromScaled (1721854600466295197/1000000000000000000:ℚ) (22092849759720,22118242301582), powerIntervalFromScaled (1790178193992858421/1000000000000000000:ℚ) (23383188069890,23411989424949)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (33175541208410,33359389908988), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33475144455197,33662048055552)⟩,⟨powerIntervalFromScaled (311634627065359519/200000000000000000:ℚ) (19097281232507,19115194149647), powerIntervalFromScaled (811219342144014069/500000000000000000:ℚ) (20257029779505,20277762895636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/5482127360:ℚ) (32603806349963,32781860413382), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32919069713254,33100313308101)⟩,⟨powerIntervalFromScaled (300199929896419519/200000000000000000:ℚ) (18083775993656,18099307937498), powerIntervalFromScaled (783132604771464069/500000000000000000:ℚ) (19242126004127,19260385677631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (732366321533/411159552000:ℚ) (34999191959164,35201826455100), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35326712233696,35532768132757)⟩,⟨powerIntervalFromScaled (348107642080439519/200000000000000000:ℚ) (22443411147200,22469719228285), powerIntervalFromScaled (904755346004264069/500000000000000000:ℚ) (23752453238677,23782249416122)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33475144455197,33662048055552), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33776200480700,33966186368190)⟩,⟨powerIntervalFromScaled (49189452253246219/31250000000000000:ℚ) (19382018909148,19400614987989), powerIntervalFromScaled (409730603039803379/250000000000000000:ℚ) (20557943871001,20579424720108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32919069713254,33100313308101), powerIntervalFromScaled (715126540087/411159552000:ℚ) (33235969426433,33420433272000)⟩,⟨powerIntervalFromScaled (5931464835584293/3906250000000000:ℚ) (18391358822650,18407604840194), powerIntervalFromScaled (396086775635053379/250000000000000000:ℚ) (19567024962719,19586068182832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35326712233696,35532768132757), powerIntervalFromScaled (49244466393/27410636800:ℚ) (35655877932021,35865386669218)⟩,⟨powerIntervalFromScaled (27487800780527797/15625000000000000:ℚ) (22795654407322,22822890433458), powerIntervalFromScaled (457210610565503379/250000000000000000:ℚ) (24123518196676,24154322448161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33776200480700,33966186368190), powerIntervalFromScaled (90428293997/51394944000:ℚ) (34078710304264,34271805946577)⟩,⟨powerIntervalFromScaled (1589929805545892673/1000000000000000000:ℚ) (19667681095164,19686968660043), powerIntervalFromScaled (1655385521713959491/1000000000000000000:ℚ) (20859870488757,20882108018131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (33235969426433,33420433272000), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33554506718130,33742221630434)⟩,⟨powerIntervalFromScaled (1535906700119192673/1000000000000000000:ℚ) (18700503134229,18717474379677), powerIntervalFromScaled (1602427090099659491/1000000000000000000:ℚ) (19893594829481,19913433523324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49244466393/27410636800:ℚ) (35655877932021,35865386669218), powerIntervalFromScaled (185454333269/102789888000:ℚ) (35986690250115,36199683355030)⟩,⟨powerIntervalFromScaled (1777897550677992673/1000000000000000000:ℚ) (23149565660360,23177741990570), powerIntervalFromScaled (1848173262559259491/1000000000000000000:ℚ) (24496368806523,24528194337064)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (34078710304264,34271805946577), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34382674941756,34578907886683)⟩,⟨powerIntervalFromScaled (1605774951529486591/1000000000000000000:ℚ) (19954251849371,19974239155776), powerIntervalFromScaled (1671827813893972461/1000000000000000000:ℚ) (21162793266566,21185796353195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33554506718130,33742221630434), powerIntervalFromScaled (721427214449/411159552000:ℚ) (33874682812495,34065679703981)⟩,⟨powerIntervalFromScaled (1553354592916086591/1000000000000000000:ℚ) (19011194974833,19028902557975), powerIntervalFromScaled (1620504995623772461/1000000000000000000:ℚ) (20221821411753,20242467462111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (35986690250115,36199683355030), powerIntervalFromScaled (744967670257/411159552000:ℚ) (36319150379725,36535659476231)⟩,⟨powerIntervalFromScaled (1796572946114586591/1000000000000000000:ℚ) (23505131172989,23534260119485), powerIntervalFromScaled (1867502972848772461/1000000000000000000:ℚ) (24870991075611,24903851043551)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34382674941756,34578907886683), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34688095405592,34887493280799)⟩,⟨powerIntervalFromScaled (324319545589609831/200000000000000000:ℚ) (20241715382155,20262410616813), powerIntervalFromScaled (67529963672770803/40000000000000000:ℚ) (21466695988481,21490473439116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (33874682812495,34065679703981), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34196498929227,34390808808475)⟩,⟨powerIntervalFromScaled (314159703004389831/200000000000000000:ℚ) (19323420552075,19341875538281), powerIntervalFromScaled (65543225783474803/40000000000000000:ℚ) (20551690675759,20573155921046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (36319150379725,36535659476231), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36653259508404,36873316314392)⟩,⟨powerIntervalFromScaled (363049054348989831/200000000000000000:ℚ) (23862337354775,23892431182961), powerIntervalFromScaled (75473255807142803/40000000000000000:ℚ) (25247371152694,25281278669677)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34688095405592,34887493280799), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34994972704762,35197563217563)⟩,⟨powerIntervalFromScaled (818698977336004003/500000000000000000:ℚ) (20530056052178,20551467333151), powerIntervalFromScaled (1704649160744545943/1000000000000000000:ℚ) (21771562585590,21796123136806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34196498929227,34390808808475), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34519956283610,34717610255049)⟩,⟨powerIntervalFromScaled (794119153517754003/500000000000000000:ℚ) (19637166230546,19656379640764), powerIntervalFromScaled (1656653864493145943/1000000000000000000:ℚ) (20883188742541,20905484976770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36653259508404,36873316314392), powerIntervalFromScaled (751268344619/411159552000:ℚ) (36989018819547,37212655146644)⟩,⟨powerIntervalFromScaled (916957182476604003/500000000000000000:ℚ) (24221170754810,24252241683280), powerIntervalFromScaled (1906158353652645943/1000000000000000000:ℚ) (25625495324563,25660463455506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34994972704762,35197563217563), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35303307844856,35509118781989)⟩,⟨powerIntervalFromScaled (330635090701875993/200000000000000000:ℚ) (20819258363191,20841393739968), powerIntervalFromScaled (344205565603414961/200000000000000000:ℚ) (22077377132901,22102729451168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34519956283610,34717610255049), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34845056086556,35046085350168)⟩,⟨powerIntervalFromScaled (321134762278835993/200000000000000000:ℚ) (19952418527781,19972401338532), powerIntervalFromScaled (334944896966994961/200000000000000000:ℚ) (21216301884027,21239440856783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (36989018819547,37212655146644), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37326429492419,37553677245718)⟩,⟨powerIntervalFromScaled (370516012997575993/200000000000000000:ℚ) (24581618058453,24613678258997), powerIntervalFromScaled (385096734877994961/200000000000000000:ℚ) (26005350012872,26041391775944)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (209/256:ℚ) (6426222810106,6439271195021)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35303307844856,35509118781989), powerIntervalFromScaled (736775275141/411159552000:ℚ) (35458022418573,35665454012658)⟩,⟨powerIntervalFromScaled (1676490611094276851/1000000000000000000:ℚ) (21248947412477,21272169385488), powerIntervalFromScaled (344342839750501847/200000000000000000:ℚ) (22090221972617,22115607682011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34845056086556,35046085350168), powerIntervalFromScaled (97660452611/54821273600:ℚ) (35008222283460,35210950922936)⟩,⟨powerIntervalFromScaled (1630665435264276851/1000000000000000000:ℚ) (20407036520143,20428141578062), powerIntervalFromScaled (335252777956061847/200000000000000000:ℚ) (21244755754861,21267967066632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37326429492419,37553677245718), powerIntervalFromScaled (1511987700781/822319104000:ℚ) (37495754456901,37724819916846)⟩,⟨powerIntervalFromScaled (1878802775850576851/1000000000000000000:ℚ) (25090814983188,25124285772259), powerIntervalFromScaled (385530157834261847/200000000000000000:ℚ) (26048055873175,26084218847729)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6426222810106,6439271195021), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (35458022418573,35665454012658), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35613101828089,35822161055494)⟩,⟨powerIntervalFromScaled (1684401505540150807/1000000000000000000:ℚ) (21395367912484,21418963049856), powerIntervalFromScaled (864923692738278243/500000000000000000:ℚ) (22242606290272,22268388960450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/54821273600:ℚ) (35008222283460,35210950922936), powerIntervalFromScaled (734028563173/411159552000:ℚ) (35171799544629,35376235395669)⟩,⟨powerIntervalFromScaled (1639421492028850807/1000000000000000000:ℚ) (20567076425887,20588580068746), powerIntervalFromScaled (842627409747028243/500000000000000000:ℚ) (21411180540920,21434816065317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1511987700781/822319104000:ℚ) (37495754456901,37724819916846), powerIntervalFromScaled (252523006327/137053184000:ℚ) (37665492702185,37896383879976)⟩,⟨powerIntervalFromScaled (1888174709372950807/1000000000000000000:ℚ) (25273595349868,25307576159858), powerIntervalFromScaled (968634833962378243/500000000000000000:ℚ) (26237874288651,26274577251265)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (211/256:ℚ) (6561039134142,6573735157773)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35613101828089,35822161055494), powerIntervalFromScaled (739741702511/411159552000:ℚ) (35768546198157,35979240045116)⟩,⟨powerIntervalFromScaled (1692306642801996563/1000000000000000000:ℚ) (21541997297142,21565967590167), powerIntervalFromScaled (1737975090131601883/1000000000000000000:ℚ) (22395216570814,22421398310631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (35171799544629,35376235395669), powerIntervalFromScaled (1471207463527/822319104000:ℚ) (35335788020211,35541938930380)⟩,⟨powerIntervalFromScaled (1648176414455996563/1000000000000000000:ℚ) (20727488098133,20749393067317), powerIntervalFromScaled (1694244978658001883/1000000000000000000:ℚ) (21577998798746,21602061424786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (37665492702185,37896383879976), powerIntervalFromScaled (1518288375143/822319104000:ℚ) (37835644374531,38068369292975)⟩,⟨powerIntervalFromScaled (1897545730211596563/1000000000000000000:ℚ) (25456774490890,25491268361772), powerIntervalFromScaled (1946888014917501883/1000000000000000000:ℚ) (26428114999452,26465361153835)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6561039134142,6573735157773), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (35768546198157,35979240045116), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35924355653324,36136691115922)⟩,⟨powerIntervalFromScaled (1700206001227380573/1000000000000000000:ℚ) (21688833677308,21713181108712), powerIntervalFromScaled (873048644737070401/500000000000000000:ℚ) (22548050879797,22574633789405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1471207463527/822319104000:ℚ) (35335788020211,35541938930380), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35500187860086,35708061688796)⟩,⟨powerIntervalFromScaled (1656930183432780573/1000000000000000000:ℚ) (20888269903225,20910578934548), powerIntervalFromScaled (851617173380770401/500000000000000000:ℚ) (21745208869186,21769701480342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1518288375143/822319104000:ℚ) (37835644374531,38068369292975), powerIntervalFromScaled (380359678081/205579776000:ℚ) (38006209619947,38240776313443)⟩,⟨powerIntervalFromScaled (1906915818864780573/1000000000000000000:ℚ) (25640350787429,25675360753310), powerIntervalFromScaled (978252904613120401/500000000000000000:ℚ) (26618776360015,26656568904044)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (213/256:ℚ) (6697371830086,6709698641071)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35924355653324,36136691115922), powerIntervalFromScaled (247569376627/137053184000:ℚ) (36080530317927,36294514402088)⟩,⟨powerIntervalFromScaled (1708099559277464401/1000000000000000000:ℚ) (21835875172219,21860601716170), powerIntervalFromScaled (1754213960381234173/1000000000000000000:ℚ) (22701107291095,22728093461945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35500187860086,35708061688796), powerIntervalFromScaled (1477508137889/822319104000:ℚ) (35664999213869,35874603832359)⟩,⟨powerIntervalFromScaled (1665682779953664401/1000000000000000000:ℚ) (21049420216191,21072136039894), powerIntervalFromScaled (1712222903408334173/1000000000000000000:ℚ) (21912809101685,21937734575886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (38006209619947,38240776313443), powerIntervalFromScaled (101639269967/54821273600:ℚ) (38177188584192,38413605098711)⟩,⟨powerIntervalFromScaled (1916284955939764401/1000000000000000000:ℚ) (25824322628468,25859851717588), powerIntervalFromScaled (1966123030043534173/1000000000000000000:ℚ) (26809856732516,26848198858237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6697371830086,6709698641071), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (36080530317927,36294514402088), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36237070316099,36452710037572)⟩,⟨powerIntervalFromScaled (343197459105005191/200000000000000000:ℚ) (21983119909394,22008227531504), powerIntervalFromScaled (881162539925115933/500000000000000000:ℚ) (22854383886835,22881775401685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1477508137889/822319104000:ℚ) (35664999213869,35874603832359), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35830222230908,36041565522232)⟩,⟨powerIntervalFromScaled (334886837023845191/200000000000000000:ℚ) (21210937420632,21234062761383), powerIntervalFromScaled (860605314158115933/500000000000000000:ℚ) (22080797854202,22106159063831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101639269967/54821273600:ℚ) (38177188584192,38413605098711), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38348581412771,38586855805843)⟩,⟨powerIntervalFromScaled (385130624430305191/200000000000000000:ℚ) (26008688410713,26044739645445), powerIntervalFromScaled (987869828338665933/500000000000000000:ℚ) (27001354486799,27040249380421)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (215/256:ℚ) (6835223475145,6847164051783)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36237070316099,36452710037572), powerIntervalFromScaled (745674557251/411159552000:ℚ) (36393975771767,36611278156110)⟩,⟨powerIntervalFromScaled (1723869188654382873/1000000000000000000:ℚ) (22130566024566,22156056681899), powerIntervalFromScaled (1770430624996568387/1000000000000000000:ℚ) (23007878757297,23035677690211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35830222230908,36041565522232), powerIntervalFromScaled (494602937417/274106368000:ℚ) (35995857060290,36208946919294)⟩,⟨powerIntervalFromScaled (1683184380135282873/1000000000000000000:ℚ) (21372819908620,21396357485518), powerIntervalFromScaled (1730197501314968387/1000000000000000000:ℚ) (22249173493082,22274973304976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38348581412771,38586855805843), powerIntervalFromScaled (1530889723867/822319104000:ℚ) (38520388250944,38760528591637)⟩,⟨powerIntervalFromScaled (1935020298321582873/1000000000000000000:ℚ) (26193446538500,26230022935353), powerIntervalFromScaled (1985355668549268387/1000000000000000000:ℚ) (27193268000277,27232718842176)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6835223475145,6847164051783), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (36393975771767,36611278156110), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36551246808652,36770218891222)⟩,⟨powerIntervalFromScaled (1731745217459388219/1000000000000000000:ℚ) (22278211661579,22304087302662), powerIntervalFromScaled (355706114610714699/200000000000000000:ℚ) (23161590000843,23189798417205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (494602937417/274106368000:ℚ) (35995857060290,36208946919294), powerIntervalFromScaled (185869893679/102789888000:ℚ) (36161903850836,36376748184144)⟩,⟨powerIntervalFromScaled (1691933346311688219/1000000000000000000:ℚ) (21535066080595,21559018607166), powerIntervalFromScaled (347836700469154699/200000000000000000:ℚ) (22417934392973,22444175668422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1530889723867/822319104000:ℚ) (38520388250944,38760528591637), powerIntervalFromScaled (63918335877/34263296000:ℚ) (38692609243719,38934623612626)⟩,⟨powerIntervalFromScaled (1944386465377088219/1000000000000000000:ℚ) (26378595423718,26415699993336), powerIntervalFromScaled (398994209038794699/200000000000000000:ℚ) (27385595657862,27425605622578)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (217/256:ℚ) (6974596626762,6986133778093)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36551246808652,36770218891222), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36708883550272,36929532376210)⟩,⟨powerIntervalFromScaled (1739615360843430483/1000000000000000000:ℚ) (22426054972332,22452317537156), powerIntervalFromScaled (1786624901370580667/1000000000000000000:ℚ) (23315515723832,23344135680342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (36161903850836,36376748184144), powerIntervalFromScaled (1490109486613/822319104000:ℚ) (36328362751107,36544969477100)⟩,⟨powerIntervalFromScaled (1700681065061830483/1000000000000000000:ℚ) (21697674345271,21722044529472), powerIntervalFromScaled (1748168611459580667/1000000000000000000:ℚ) (22587078936713,22613764531459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (38692609243719,38934623612626), powerIntervalFromScaled (1537190398229/822319104000:ℚ) (38865244535858,39109141025081)⟩,⟨powerIntervalFromScaled (1953751604350130483/1000000000000000000:ℚ) (26564133485729,26601769232891), powerIntervalFromScaled (2004585766257680667/1000000000000000000:ℚ) (27578335851871,27618908108108)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6974596626762,6986133778093), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36708883550272,36929532376210), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36866886119942,37089218744159)⟩,⟨powerIntervalFromScaled (1747479597817252663/1000000000000000000:ℚ) (22574094116676,22600745536703), powerIntervalFromScaled (897356793706288011/500000000000000000:ℚ) (23469654040546,23498687585232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1490109486613/822319104000:ℚ) (36328362751107,36544969477100), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36495233909401,36713610958206)⟩,⟨powerIntervalFromScaled (1709427517900752663/1000000000000000000:ℚ) (21860643119526,21885433663744), powerIntervalFromScaled (878576404408638011/500000000000000000:ℚ) (22756605515257,22783738279493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1537190398229/822319104000:ℚ) (38865244535858,39109141025081), powerIntervalFromScaled (154034073541/82231910400:ℚ) (39038294271877,39284080985008)⟩,⟨powerIntervalFromScaled (1963115696375852663/1000000000000000000:ℚ) (26750059151270,26788229074893), powerIntervalFromScaled (1007099905748738011/500000000000000000:ℚ) (27771486981957,27812624692583)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (219/256:ℚ) (7115493822943,7126610189815)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36866886119942,37089218744159), powerIntervalFromScaled (250535803997/137053184000:ℚ) (37025254640773,37249278127937)⟩,⟨powerIntervalFromScaled (351067581499790453/200000000000000000:ℚ) (22722327262351,22749369460525), powerIntervalFromScaled (1802796608758394017/1000000000000000000:ℚ) (23624003073108,23653452245327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36495233909401,36713610958206), powerIntervalFromScaled (59856406439/32892764160:ℚ) (36662517473758,36882672787224)⟩,⟨powerIntervalFromScaled (343634537288970453/200000000000000000:ℚ) (22023970828313,22049184429368), powerIntervalFromScaled (1766136074687094017/1000000000000000000:ℚ) (22926512527552,22954095305921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (39038294271877,39284080985008), powerIntervalFromScaled (514497024197/274106368000:ℚ) (39211758596044,39459443648150)⟩,⟨powerIntervalFromScaled (394495744538490453/200000000000000000:ℚ) (26936370854396,26975077947536), powerIntervalFromScaled (2023813160779694017/1000000000000000000:ℚ) (27965047455021,28006753777065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7115493822943,7126610189815), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (37025254640773,37249278127937), powerIntervalFromScaled (188272656419/102789888000:ℚ) (37183989235675,37409710660197)⟩,⟨powerIntervalFromScaled (70527610764501123/40000000000000000:ℚ) (22870752584905,22898187475656), powerIntervalFromScaled (1810873943100240833/1000000000000000000:ℚ) (23778560951409,23808427781854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/32892764160:ℚ) (36662517473758,36882672787224), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36830213591957,37052155123643)⟩,⟨powerIntervalFromScaled (69076662096441123/40000000000000000:ℚ) (22187655904572,22213295253714), powerIntervalFromScaled (1775118389444840833/1000000000000000000:ℚ) (23096798380469,23124834012066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (514497024197/274106368000:ℚ) (39211758596044,39459443648150), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39385637652387,39635229169993)⟩,⟨powerIntervalFromScaled (79273626585585123/40000000000000000:ℚ) (27123067036386,27162314286237), powerIntervalFromScaled (2033425794079840833/1000000000000000000:ℚ) (28159015685145,28201293769800)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (221/256:ℚ) (7257917582584,7268595638701)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (37183989235675,37409710660197), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37343090027357,37570516473380)⟩,⟨powerIntervalFromScaled (1771036661986826931/1000000000000000000:ℚ) (23019368267615,23047197756864), powerIntervalFromScaled (909472784121264189/500000000000000000:ℚ) (23933325813035,23963612323741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36830213591957,37052155123643), powerIntervalFromScaled (500903611779/274106368000:ℚ) (36998322411522,37222058126676)⟩,⟨powerIntervalFromScaled (1735659097615026931/1000000000000000000:ℚ) (22351696789122,22377764572034), powerIntervalFromScaled (892049866786064189/500000000000000000:ℚ) (23267461488697,23295952807063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39385637652387,39635229169993), powerIntervalFromScaled (91164220409/48371712000:ℚ) (39559931584684,39811437705760)⟩,⟨powerIntervalFromScaled (1991201503658026931/1000000000000000000:ℚ) (27310146145675,27349936533572), powerIntervalFromScaled (1021518845740264189/500000000000000000:ℚ) (28353390093507,28396243086125)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7257917582584,7268595638701), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37343090027357,37570516473380), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37502557138327,37731695699709)⟩,⟨powerIntervalFromScaled (88943853277737717/50000000000000000:ℚ) (23168172501415,23196398486583), powerIntervalFromScaled (228376432762560613/125000000000000000:ℚ) (24088295803186,24119004007534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (500903611779/274106368000:ℚ) (36998322411522,37222058126676), powerIntervalFromScaled (752930586259/411159552000:ℚ) (37166844079716,37392381955261)⟩,⟨powerIntervalFromScaled (87220015198562717/50000000000000000:ℚ) (22516091930582,22542590827382), powerIntervalFromScaled (224135010956960613/125000000000000000:ℚ) (23438500274657,23467450107783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91164220409/48371712000:ℚ) (39559931584684,39811437705760), powerIntervalFromScaled (258823680689/137053184000:ℚ) (39734640536475,39988069410414)⟩,⟨powerIntervalFromScaled (100028061064372717/50000000000000000:ℚ) (27497606637764,27537943139183), powerIntervalFromScaled (256581104146373113/125000000000000000:ℚ) (28548169108304,28591600148401)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (223/256:ℚ) (7401870405790,7412092458746)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37502557138327,37731695699709), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37662390690894,37893248471198)⟩,⟨powerIntervalFromScaled (893355729676186163/500000000000000000:ℚ) (23317163484823,23345787854839), powerIntervalFromScaled (1835071602699476241/1000000000000000000:ℚ) (24243469074611,24274600977333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (37166844079716,37392381955261), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37335778743549,37563126768065)⟩,⟨powerIntervalFromScaled (876570076745636163/500000000000000000:ℚ) (22680839785273,22707772470513), powerIntervalFromScaled (1802059432386176241/1000000000000000000:ℚ) (23609913168411,23639324338736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (39734640536475,39988069410414), powerIntervalFromScaled (311218484263/164463820800:ℚ) (39909764651057,40165124438664)⟩,⟨powerIntervalFromScaled (1004959899583586163/500000000000000000:ℚ) (27685446975166,27726332559725), powerIntervalFromScaled (2062259199446076241/1000000000000000000:ℚ) (28743351164689,28787363385941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7401870405790,7412092458746), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37662390690894,37893248471198), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37822590807166,38055174919647)⟩,⟨powerIntervalFromScaled (1794539823017633433/1000000000000000000:ℚ) (23466339423867,23495364059172), powerIntervalFromScaled (184312596817416749/100000000000000000:ℚ) (24398843787536,24430401384723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37335778743549,37563126768065), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37505126549775,37734292723481)⟩,⟨powerIntervalFromScaled (1761878628283133433/1000000000000000000:ℚ) (22845938817133,22873307959800), powerIntervalFromScaled (181103774855756749/100000000000000000:ℚ) (23781698607581,23811573931994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311218484263/164463820800:ℚ) (39909764651057,40165124438664), powerIntervalFromScaled (48726336203/25697472000:ℚ) (40085304071484,40342602944957)⟩,⟨powerIntervalFromScaled (2019277219033933433/1000000000000000000:ℚ) (27873665627313,27915103258775), powerIntervalFromScaled (207186877070516749/100000000000000000:ℚ) (28938934704689,28983531234932)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (225/256:ℚ) (7547354774177,7557102966478)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37822590807166,38055174919647), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37983157609057,38217475176644)⟩,⟨powerIntervalFromScaled (901181068144921209/500000000000000000:ℚ) (23615698532013,23645125304570), powerIntervalFromScaled (28924602136984867/15625000000000000:ℚ) (24554418109589,24586403388693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37505126549775,37734292723481), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37674887644894,37905879979633)⟩,⟨powerIntervalFromScaled (885307855275371209/500000000000000000:ℚ) (23011387497635,23039195761155), powerIntervalFromScaled (56875469283310359/31250000000000000:ℚ) (23953855037261,23984197327095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (40085304071484,40342602944957), powerIntervalFromScaled (520797698559/274106368000:ℚ) (40261258940572,40520505083488)⟩,⟨powerIntervalFromScaled (1014316731360821209/500000000000000000:ℚ) (28062261070495,28104253706766), powerIntervalFromScaled (32523086366428617/15625000000000000:ℚ) (29134918177141,29180102138374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7547354774177,7557102966478), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37983157609057,38217475176644), powerIntervalFromScaled (380994953893/205579776000:ℚ) (38144091218279,38380149373567)⟩,⟨powerIntervalFromScaled (452544594752166179/250000000000000000:ℚ) (23765239030104,23795069803402), powerIntervalFromScaled (1859217286827533887/1000000000000000000:ℚ) (24710190215730,24742605155574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37674887644894,37905879979633), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37845062175153,38077888694373)⟩,⟨powerIntervalFromScaled (444837845648091179/250000000000000000:ℚ) (23177184305692,23205434347926), powerIntervalFromScaled (1828991218908133887/1000000000000000000:ℚ) (24126380909923,24157192970960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (520797698559/274106368000:ℚ) (40261258940572,40520505083488), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40437629400897,40698831008193)⟩,⟨powerIntervalFromScaled (509497128040041179/250000000000000000:ℚ) (28251231787784,28293782380917), powerIntervalFromScaled (2091085450290133887/1000000000000000000:ℚ) (29331300037607,29377074545986)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (227/256:ℚ) (7694373151181,7703629461244)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (38144091218279,38380149373567), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38305391756348,38543197641585)⟩,⟨powerIntervalFromScaled (454497132778218841/250000000000000000:ℚ) (23914959146275,23945195775337), powerIntervalFromScaled (93362709840577827/50000000000000000:ℚ) (24866158288193,24899004858972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37845062175153,38077888694373), powerIntervalFromScaled (507204286141/274106368000:ℚ) (38015650286547,38250319025285)⟩,⟨powerIntervalFromScaled (447021406700068841/250000000000000000:ℚ) (23343327727580,23372022200831), powerIntervalFromScaled (91898316759077827/50000000000000000:ℚ) (24299274685348,24330559317817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40437629400897,40698831008193), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40614415594796,40877580872758)⟩,⟨powerIntervalFromScaled (511835587343668841/250000000000000000:ℚ) (28440576268968,28483687765163), powerIntervalFromScaled (105034625996442827/50000000000000000:ℚ) (29528078748327,29574446914171)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7694373151181,7703629461244), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38305391756348,38543197641585), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38467059344587,38706620111657)⟩,⟨powerIntervalFromScaled (912896286319859271/500000000000000000:ℚ) (24064857115895,24095501447288), powerIntervalFromScaled (1875285245280169811/1000000000000000000:ℚ) (25022320516412,25055600679703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (38015650286547,38250319025285), powerIntervalFromScaled (381190798901/205579776000:ℚ) (38186652124818,38423171129687)⟩,⟨powerIntervalFromScaled (898409212829809271/500000000000000000:ℚ) (23509816256855,23538957807863), powerIntervalFromScaled (1846940347083169811/1000000000000000000:ℚ) (24472534830545,24504294829123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40614415594796,40877580872758), powerIntervalFromScaled (26197401787/13705318400:ℚ) (40791617664368,41056754830611)⟩,⟨powerIntervalFromScaled (1028347478242259271/500000000000000000:ℚ) (28630293010472,28673968350079), powerIntervalFromScaled (2110298717175569811/1000000000000000000:ℚ) (29725252778132,29772217705918)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (229/256:ℚ) (7842927982345,7851674225489)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38467059344587,38706620111657), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38629094104120,38870416914532)⟩,⟨powerIntervalFromScaled (1833590483724530959/1000000000000000000:ℚ) (24214931181509,24245985053347), powerIntervalFromScaled (941655205449083289/500000000000000000:ℚ) (25178675096946,25212390805710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (38186652124818,38423171129687), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38358067835461,38596445164627)⟩,⟨powerIntervalFromScaled (1805549761747630959/1000000000000000000:ℚ) (23676648394268,23706239664216), powerIntervalFromScaled (927956617953833289/500000000000000000:ℚ) (24646159819655,24678397973462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (40791617664368,41056754830611), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (40969235751478,41236353034930)⟩,⟨powerIntervalFromScaled (2066046315702630959/1000000000000000000:ℚ) (28820380515306,28864622632822), powerIntervalFromScaled (1059952011468983289/500000000000000000:ℚ) (29922820602381,29970385390747)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7842927982345,7851674225489), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38629094104120,38870416914532), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38791496155878,39034588180754)⟩,⟨powerIntervalFromScaled (920691122299450697/500000000000000000:ℚ) (24365179592752,24396644834705), powerIntervalFromScaled (378265934486867339/200000000000000000:ℚ) (25335220233436,25369373432028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38358067835461,38596445164627), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38529897563719,38770141286889)⟩,⟨powerIntervalFromScaled (907139808866500697/500000000000000000:ℚ) (23843822647694,23873866272207), powerIntervalFromScaled (372976996609567339/200000000000000000:ℚ) (24820148133890,24852867226497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (40969235751478,41236353034930), powerIntervalFromScaled (789072390791/411159552000:ℚ) (41147269997753,41416375638643)⟩,⟨powerIntervalFromScaled (1037698204667350697/500000000000000000:ℚ) (29010837292988,29055649117065), powerIntervalFromScaled (425901683644647339/200000000000000000:ℚ) (30120780702909,30168948444654)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (231/256:ℚ) (7993021695606,8001239525025)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38791496155878,39034588180754), powerIntervalFromScaled (256468658737/137053184000:ℚ) (38954265620596,39199134040658)⟩,⟨powerIntervalFromScaled (73966713423610231/40000000000000000:ℚ) (24515600606295,24547479039596), powerIntervalFromScaled (1899343008759375457/1000000000000000000:ℚ) (25491954136520,25526546760689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38529897563719,38770141286889), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38702141454588,38944259652992)⟩,⟨powerIntervalFromScaled (72920319054974231/40000000000000000:ℚ) (24011337532039,24041836141187), powerIntervalFromScaled (1873855569992775457/1000000000000000000:ℚ) (24994498261449,25027701070869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (41147269997753,41416375638643), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41325720544585,41596822794424)⟩,⟨powerIntervalFromScaled (83389808791110231/40000000000000000:ℚ) (29201661859471,29247046312912), powerIntervalFromScaled (2139111884135975457/1000000000000000000:ℚ) (30319131567937,30367905350019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7993021695606,8001239525025), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (38954265620596,39199134040658), powerIntervalFromScaled (96361148737/51394944000:ℚ) (39117402618819,39364054624374)⟩,⟨powerIntervalFromScaled (232118404640152359/125000000000000000:ℚ) (24666192485783,24698485923237), powerIntervalFromScaled (953675199422803493/500000000000000000:ℚ) (25648875023779,25683909000680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38702141454588,38944259652992), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38874799652816,39118800419191)⟩,⟨powerIntervalFromScaled (228966852565052359/125000000000000000:ℚ) (24179191569179,24210147787476), powerIntervalFromScaled (941412489163653493/500000000000000000:ℚ) (25169208697437,25202897996132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41325720544585,41596822794424), powerIntervalFromScaled (198055681993/102789888000:ℚ) (41504587533132,41777694654700)⟩,⟨powerIntervalFromScaled (261761591190014859/125000000000000000:ℚ) (29392852737096,29438812736859), powerIntervalFromScaled (1074357200939103493/500000000000000000:ℚ) (30517871692030,30567254595568)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (233/256:ℚ) (8144656701574,8152327609301)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (39117402618819,39364054624374), powerIntervalFromScaled (772372403581/411159552000:ℚ) (39280907270896,39529350061826)⟩,⟨powerIntervalFromScaled (1864720429708635531/1000000000000000000:ℚ) (24816953501771,24849663747759), powerIntervalFromScaled (467615190860863/244140625000000:ℚ) (25805981119679,25841458367875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38874799652816,39118800419191), powerIntervalFromScaled (513504960503/274106368000:ℚ) (39047872302905,39293763741477)⟩,⟨powerIntervalFromScaled (1840460133108335531/1000000000000000000:ℚ) (24347383287873,24378799734280), powerIntervalFromScaled (59118537179099839/31250000000000000:ℚ) (25344277943798,25378456498678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (41504587533132,41777694654700), powerIntervalFromScaled (12700766345/6578552832:ℚ) (41683871104320,41958991371647)⟩,⟨powerIntervalFromScaled (2103438921139935531/1000000000000000000:ℚ) (29584408454511,29630946911709), powerIntervalFromScaled (67447373523381089/31250000000000000:ℚ) (30716999576022,30766994676294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8144656701574,8152327609301), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (39280907270896,39529350061826), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39444779696985,39695020482733)⟩,⟨powerIntervalFromScaled (1872487393962632367/1000000000000000000:ℚ) (24967881931658,25001010782147), powerIntervalFromScaled (961673628346750797/500000000000000000:ℚ) (25963270655500,25999193084971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (39047872302905,39293763741477), powerIntervalFromScaled (154366521869/82231910400:ℚ) (39221359549111,39469149775582)⟩,⟨powerIntervalFromScaled (1849183897163532367/1000000000000000000:ℚ) (24515911223696,24547790511622), powerIntervalFromScaled (950380092989200797/500000000000000000:ℚ) (25519704509243,25554375081662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (41683871104320,41958991371647), powerIntervalFromScaled (265124355051/137053184000:ℚ) (41863571398842,42140713097194)⟩,⟨powerIntervalFromScaled (2112783777305032367/1000000000000000000:ℚ) (29776327546624,29823447366527), powerIntervalFromScaled (1083958259069800797/500000000000000000:ℚ) (30916513726958,30967124093403)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (235/256:ℚ) (8297835393808,8304940711657)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39444779696985,39695020482733), powerIntervalFromScaled (775338830951/411159552000:ℚ) (39609020017054,39861066016610)⟩,⟨powerIntervalFromScaled (1880248110585651767/1000000000000000000:ℚ) (25118976059627,25152525302174), powerIntervalFromScaled (193133668289906107/100000000000000000:ℚ) (26120741869277,26157111381423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (39221359549111,39469149775582), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39395261535446,39644958676974)⟩,⟨powerIntervalFromScaled (1857906095798251767/1000000000000000000:ℚ) (24684773918957,24717118656262), powerIntervalFromScaled (190972594893546107/100000000000000000:ℚ) (25695486909162,25730652254922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (41863571398842,42140713097194), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42043688557159,42322859983025)⟩,⟨powerIntervalFromScaled (2122127280771351767/1000000000000000000:ℚ) (29968608554523,30016312636563), powerIntervalFromScaled (217751607954056107/100000000000000000:ℚ) (31116412658028,31167641354248)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8297835393808,8304940711657), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (39609020017054,39861066016610), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39773628350878,40027486792768)⟩,⟨powerIntervalFromScaled (1888002560372439121/1000000000000000000:ℚ) (25270234176594,25304205590359), powerIntervalFromScaled (121207504984529103/62500000000000000:ℚ) (26278393005754,26315211493403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39395261535446,39644958676974), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39569578405678,39821190600863)⟩,⟨powerIntervalFromScaled (1866626712211639121/1000000000000000000:ℚ) (24853969922640,24886782711633), powerIntervalFromScaled (119918153785122853/62500000000000000:ℚ) (25871623665577,25907286534926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (42043688557159,42322859983025), powerIntervalFromScaled (399261701167/205579776000:ℚ) (42224222719501,42505432180574)⟩,⟨powerIntervalFromScaled (2131469414382939121/1000000000000000000:ℚ) (30161250025434,30209541263201), powerIntervalFromScaled (136694663658316603/62500000000000000:ℚ) (31316694888517,31368544972273)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (237/256:ℚ) (8452560149075,8459081049577)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39773628350878,40027486792768), powerIntervalFromScaled (259435086107/137053184000:ℚ) (39938604818044,40194282940317)⟩,⟨powerIntervalFromScaled (1895750724208051287/1000000000000000000:ℚ) (25421654580130,25456049935878), powerIntervalFromScaled (30426522292502131/15625000000000000:ℚ) (26436222316306,26473491663719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39569578405678,39821190600863), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39744310303330,39997845702199)⟩,⟨powerIntervalFromScaled (1875345729688051287/1000000000000000000:ℚ) (25023497790320,25056781227762), powerIntervalFromScaled (7529897276985689/3906250000000000:ℚ) (26048113307045,26084276444682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (42224222719501,42505432180574), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42405174025870,42688429841032)⟩,⟨powerIntervalFromScaled (2140810161070351287/1000000000000000000:ℚ) (30354250512643,30403131793890), powerIntervalFromScaled (68647253649738637/31250000000000000:ℚ) (31517358943731,31569833466945)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8452560149075,8459081049577), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (39938604818044,40194282940317), powerIntervalFromScaled (22934955059/12092928000:ℚ) (40103949537949,40361454588163)⟩,⟨powerIntervalFromScaled (1903492583068131053/1000000000000000000:ℚ) (25573235574423,25608056634535), powerIntervalFromScaled (78210748134610453/40000000000000000:ℚ) (26594228058901,26631950141779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39744310303330,39997845702199), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39919457371687,40174924135674)⟩,⟨powerIntervalFromScaled (1884063131596731053/1000000000000000000:ℚ) (25193356084094,25227112761203), powerIntervalFromScaled (77464626324654453/40000000000000000:ℚ) (26224954368620,26261620513688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42405174025870,42688429841032), powerIntervalFromScaled (9431455759/4837171200:ℚ) (42586542616037,42871853115347)⟩,⟨powerIntervalFromScaled (2150149503850731053/1000000000000000000:ℚ) (30547608575453,30597082782097), powerIntervalFromScaled (88252342243346453/40000000000000000:ℚ) (31718403354960,31771505363718)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (239/256:ℚ) (8608833327614,8614750824938)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (40103949537949,40361454588163), powerIntervalFromScaled (781271685691/411159552000:ℚ) (40269662629800,40529001865013)⟩,⟨powerIntervalFromScaled (955614059008733339/500000000000000000:ℚ) (25724975470207,25760223988684), powerIntervalFromScaled (6135105904206023/3125000000000000:ℚ) (26752408498019,26790585183511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39919457371687,40174924135674), powerIntervalFromScaled (103961126973/54821273600:ℚ) (40095019753791,40352426055723)⟩,⟨powerIntervalFromScaled (946389450695633339/500000000000000000:ℚ) (25363543372525,25397775874972), powerIntervalFromScaled (3039962981901449/1562500000000000:ℚ) (26402145391749,26439317277840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (42586542616037,42871853115347), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42768328629545,43055702154221)⟩,⟨powerIntervalFromScaled (1079743712913133339/500000000000000000:ℚ) (30741322779110,30791392787234), powerIntervalFromScaled (6924699744583523/3125000000000000:ℚ) (31919826659389,31973559193938)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8608833327614,8614750824938), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (40269662629800,40529001865013), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40435744212617,40696924899370)⟩,⟨powerIntervalFromScaled (383791462041930717/200000000000000000:ℚ) (25876872584711,25912550307186), powerIntervalFromScaled (985596482207648417/500000000000000000:ℚ) (26910761904623,26949395051328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (40095019753791,40352426055723), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40270997592443,40530351616525)⟩,⟨powerIntervalFromScaled (380298604521750717/200000000000000000:ℚ) (25534058230566,25568769138480), powerIntervalFromScaled (977267818065398417/500000000000000000:ℚ) (26579684924243,26617365279397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42768328629545,43055702154221), powerIntervalFromScaled (33534336529/17131648000:ℚ) (42950532205711,43239977108114)⟩,⟨powerIntervalFromScaled (433764782036830717/200000000000000000:ℚ) (30935391694761,30986060374615), powerIntervalFromScaled (1112749092644848417/500000000000000000:ℚ) (32121627400075,32175993494824)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (241/256:ℚ) (8766657273385,8771952224245)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40435744212617,40696924899370), powerIntervalFromScaled (784238113061/411159552000:ℚ) (40602194405234,40865223819541)⟩,⟨powerIntervalFromScaled (385336028177163119/200000000000000000:ℚ) (26028925241597,26065033905340), powerIntervalFromScaled (1979145908420264937/1000000000000000000:ℚ) (27069286556085,27108378014061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40270997592443,40530351616525), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40447391030206,40708700972004)⟩,⟨powerIntervalFromScaled (382041095773683119/200000000000000000:ℚ) (25704899239485,25740091127456), powerIntervalFromScaled (1963493623666564937/1000000000000000000:ℚ) (26757571520180,26795763066888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (42950532205711,43239977108114), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43133153483625,43424678127245)⟩,⟨powerIntervalFromScaled (435631788039043119/200000000000000000:ℚ) (31129813899384,31181084115387), powerIntervalFromScaled (2235091339190664937/1000000000000000000:ℚ) (32323804125865,32378806809388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8766657273385,8771952224245), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (40602194405234,40865223819541), powerIntervalFromScaled (392860663373/205579776000:ℚ) (40769013326296,41033898753632)⟩,⟨powerIntervalFromScaled (1934396591374704927/1000000000000000000:ℚ) (26181131770920,26217673104844), powerIntervalFromScaled (397418540260169387/200000000000000000:ℚ) (27227980736140,27267532346911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40447391030206,40708700972004), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40624200209404,40887474275830)⟩,⟨powerIntervalFromScaled (1918916253871904927/1000000000000000000:ℚ) (25876064986819,25911740423894), powerIntervalFromScaled (394490050704129387/200000000000000000:ℚ) (26935803739862,26974509195062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (43133153483625,43424678127245), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43316192602149,43609805361592)⟩,⟨powerIntervalFromScaled (2187492499213804927/1000000000000000000:ℚ) (31324587975745,31376462586487), powerIntervalFromScaled (448936672419369387/200000000000000000:ℚ) (32526355391357,32581997686390)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (243/256:ℚ) (8926034314321,8930687418870)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (40769013326296,41033898753632), powerIntervalFromScaled (262401513477/137053184000:ℚ) (40936201094263,41202949829549)⟩,⟨powerIntervalFromScaled (194210664309104897/100000000000000000:ℚ) (26333490509053,26370466233725), powerIntervalFromScaled (1995033323089037711/1000000000000000000:ℚ) (27386842734823,27426856331383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40624200209404,40887474275830), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40801425272125,41066671681420)⟩,⟨powerIntervalFromScaled (192762533140184897/100000000000000000:ℚ) (26047554066291,26083715615983), powerIntervalFromScaled (1981405508276137711/1000000000000000000:ℚ) (27114380149739,27153602224820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43316192602149,43609805361592), powerIntervalFromScaled (107939944329/54821273600:ℚ) (43499649699924,43795358960891)⟩,⟨powerIntervalFromScaled (219682457067634897/100000000000000000:ℚ) (31519712512326,31572194370570), powerIntervalFromScaled (2254274236223237711/1000000000000000000:ℚ) (32729279756834,32785564680277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8926034314321,8930687418870), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (40936201094263,41202949829549), powerIntervalFromScaled (197171938529/102789888000:ℚ) (41103757827409,41372377175003)⟩,⟨powerIntervalFromScaled (974905138767693219/500000000000000000:ℚ) (26485999798651,26523411626297), powerIntervalFromScaled (2002967753908635151/1000000000000000000:ℚ) (27545870848430,27586348255253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40801425272125,41066671681420), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40979066360217,41246293341935)⟩,⟨powerIntervalFromScaled (968166347660793219/500000000000000000:ℚ) (26219365077762,26256015298045), powerIntervalFromScaled (1990359370601835151/1000000000000000000:ℚ) (27293299322345,27333040723146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (43499649699924,43795358960891), powerIntervalFromScaled (405562375529/205579776000:ℚ) (43683524915363,43981339074643)⟩,⟨powerIntervalFromScaled (1103077569050743219/500000000000000000:ℚ) (31715186103292,31768278055977), powerIntervalFromScaled (2263863943872635151/1000000000000000000:ℚ) (32932575788222,32989506351142)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (245/256:ℚ) (9086966762566,9090958565279)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (41103757827409,41372377175003), powerIntervalFromScaled (790170967801/411159552000:ℚ) (41271683643823,41542180917506)⟩,⟨powerIntervalFromScaled (1957507476292952449/1000000000000000000:ℚ) (26638657988582,26676507623097), powerIntervalFromScaled (2010895973974050761/1000000000000000000:ℚ) (27705063379457,27746006412499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40979066360217,41246293341935), powerIntervalFromScaled (526106309227/274106368000:ℚ) (41157123615297,41426339410290)⟩,⟨powerIntervalFromScaled (1945038329573752449/1000000000000000000:ℚ) (26391496627147,26428638070464), powerIntervalFromScaled (1999311823252450761/1000000000000000000:ℚ) (27472559836253,27512823263064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (43683524915363,43981339074643), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43867818386658,44167745852107)⟩,⟨powerIntervalFromScaled (2215484185088352449/1000000000000000000:ℚ) (31911007348415,31964712236654), powerIntervalFromScaled (2273452467434150761/1000000000000000000:ℚ) (33136242057028,33193821264656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9086966762566,9090958565279), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (41271683643823,41542180917506), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41439978661412,41712361184374)⟩,⟨powerIntervalFromScaled (982599110516720109/500000000000000000:ℚ) (26791463433893,26829752570847), powerIntervalFromScaled (1009408981794797373/500000000000000000:ℚ) (27864418636547,27905829103258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (41157123615297,41426339410290), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41335597178743,41606810039146)⟩,⟨powerIntervalFromScaled (976871109090420109/500000000000000000:ℚ) (26563947326386,26601582539645), powerIntervalFromScaled (1004131424533397373/500000000000000000:ℚ) (27652160275994,27692948423557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43867818386658,44167745852107), powerIntervalFromScaled (271425029413/137053184000:ℚ) (44052530251778,44354579442305)⟩,⟨powerIntervalFromScaled (1112405847658470109/500000000000000000:ℚ) (32107174853041,32161495512127), powerIntervalFromScaled (1141519894691347373/500000000000000000:ℚ) (33340277140290,33398507992022)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (247/256:ℚ) (9249456914710,9252767805257)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41439978661412,41712361184374), powerIntervalFromScaled (793137395171/411159552000:ℚ) (41608642997897,41882918102727)⟩,⟨powerIntervalFromScaled (1972882493510173367/1000000000000000000:ℚ) (26944414495750,26983144822395), powerIntervalFromScaled (1013366851574512467/500000000000000000:ℚ) (28023934934450,28065814633773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41335597178743,41606810039146), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41514487191700,41787705380915)⟩,⟨powerIntervalFromScaled (1962444345243273367/1000000000000000000:ℚ) (26736715793352,26774847317934), powerIntervalFromScaled (1008606215483912467/500000000000000000:ℚ) (27832099232012,27873414789521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (44052530251778,44354579442305), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44237660648470,44541839994024)⟩,⟨powerIntervalFromScaled (2234137652546773367/1000000000000000000:ℚ) (32303687228030,32358626487436), powerIntervalFromScaled (1146312946139362467/500000000000000000:ℚ) (33544679620534,33603565109935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9249456914710,9252767805257), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (41608642997897,41882918102727), powerIntervalFromScaled (99327576107/51394944000:ℚ) (41777676770816,42053851799490)⟩,⟨powerIntervalFromScaled (1980560275559029311/1000000000000000000:ℚ) (27097509541381,27136682736661), powerIntervalFromScaled (203464317313406801/100000000000000000:ℚ) (28183610593953,28225961316340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41514487191700,41787705380915), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41693793795082,41969025587760)⟩,⟨powerIntervalFromScaled (1971144694939329311/1000000000000000000:ℚ) (26909800651809,26948431023563), powerIntervalFromScaled (202616055196106801/100000000000000000:ℚ) (28012375300591,28054220951692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (44237660648470,44541839994024), powerIntervalFromScaled (40871271271/20557977600:ℚ) (44423209714260,44729527655814)⟩,⟨powerIntervalFromScaled (2243462040616329311/1000000000000000000:ℚ) (32500543089700,32556103773082), powerIntervalFromScaled (230221075876646801/100000000000000000:ℚ) (33749448085705,33808991200506)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (249/256:ℚ) (9413507052021,9416117266125)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (41777676770816,42053851799490), powerIntervalFromScaled (265367940847/137053184000:ℚ) (41947080097526,42225162401394)⟩,⟨powerIntervalFromScaled (15905852392783599/8000000000000000:ℚ) (27250746944034,27290364678592), powerIntervalFromScaled (2042546354114857823/1000000000000000000:ℚ) (28343443941859,28386267469268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41693793795082,41969025587760), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41873517129568,42150770811596)⟩,⟨powerIntervalFromScaled (15838746012196399/8000000000000000:ℚ) (27083200531348,27122332280598), powerIntervalFromScaled (2035107195135057823/1000000000000000000:ℚ) (28192987083814,28235365506609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (44423209714260,44729527655814), powerIntervalFromScaled (546000396007/274106368000:ℚ) (44609177586453,44917642575989)⟩,⟨powerIntervalFromScaled (18022278747538799/8000000000000000:ℚ) (32697741059784,32753925984980), powerIntervalFromScaled (2311794371574357823/1000000000000000000:ℚ) (33954581129138,34014784851239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9413507052021,9416117266125), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (41947080097526,42225162401394), powerIntervalFromScaled (398793518113/205579776000:ℚ) (42116853095203,42396850034975)⟩,⟨powerIntervalFromScaled (1995896296126577449/1000000000000000000:ℚ) (27404125082927,27444189019112), powerIntervalFromScaled (2050443226748143851/1000000000000000000:ℚ) (28503433310913,28546731416823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41873517129568,42150770811596), powerIntervalFromScaled (797035306793/411159552000:ℚ) (42053657335607,42332941204094)⟩,⟨powerIntervalFromScaled (1988539999330777449/1000000000000000000:ℚ) (27256914067329,27296549718876), powerIntervalFromScaled (2044052343660043851/1000000000000000000:ℚ) (28373933189500,28416847056543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (44609177586453,44917642575989), powerIntervalFromScaled (820575762601/411159552000:ℚ) (44795564402136,45106184902632)⟩,⟨powerIntervalFromScaled (2262106045019277449/1000000000000000000:ℚ) (32895279765375,32952091744412), powerIntervalFromScaled (2321376713513843851/1000000000000000000:ℚ) (34160077349500,34220944654970)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (251/256:ℚ) (9579119440673,9581009060955)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (42116853095203,42396850034975), powerIntervalFromScaled (799070249911/411159552000:ℚ) (42286995880839,42568914826577)⟩,⟨powerIntervalFromScaled (400710899745093121/200000000000000000:ℚ) (27557642343206,27598154135082), powerIntervalFromScaled (1029166885888400909/500000000000000000:ℚ) (28663577039762,28707351489173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (42053657335607,42332941204094), powerIntervalFromScaled (532406983589/274106368000:ℚ) (42234214553417,42515536916674)⟩,⟨powerIntervalFromScaled (399446984553173121/200000000000000000:ℚ) (27430939900832,27471081973952), powerIntervalFromScaled (1026497990393250909/500000000000000000:ℚ) (28555212231128,28598664209430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (44795564402136,45106184902632), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44982370298177,45295154783589)⟩,⟨powerIntervalFromScaled (454285125883753121/200000000000000000:ℚ) (33093157838885,33150599677979), powerIntervalFromScaled (1165478883739000909/500000000000000000:ℚ) (34365935350729,34427469209807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9579119440673,9581009060955), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (42286995880839,42568914826577), powerIntervalFromScaled (66712788633/34263296000:ℚ) (42457508571249,42741356902351)⟩,⟨powerIntervalFromScaled (125700383690922761/62500000000000000:ℚ) (27711297115876,27752258409229), powerIntervalFromScaled (2066217970029846463/1000000000000000000:ℚ) (28823873472918,28868126022363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (42234214553417,42515536916674), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42415188922985,42698558100514)⟩,⟨powerIntervalFromScaled (125370500394535261/62500000000000000:ℚ) (27605276678583,27645927687033), powerIntervalFromScaled (2061938089846146463/1000000000000000000:ℚ) (28736822827818,28780815578846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44982370298177,45295154783589), powerIntervalFromScaled (137287683297/68526592000:ℚ) (45169595411226,45484552366476)⟩,⟨powerIntervalFromScaled (142546473799285261/62500000000000000:ℚ) (33291373917988,33349448417542), powerIntervalFromScaled (2340537516442346463/1000000000000000000:ℚ) (34572153742014,34634357119109)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (253/256:ℚ) (9746296331958,9747445288778)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (42457508571249,42741356902351), powerIntervalFromScaled (802036677281/411159552000:ℚ) (42628391283066,42914176388257)⟩,⟨powerIntervalFromScaled (1009425599677346859/500000000000000000:ℚ) (27865087797780,27906500230127), powerIntervalFromScaled (414819160484188001/200000000000000000:ℚ) (28984320960701,29029053358249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42415188922985,42698558100514), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42596580584071,42882004906547)⟩,⟨powerIntervalFromScaled (1007309617264146859/500000000000000000:ℚ) (27779923052918,27821085504935), powerIntervalFromScaled (414175730849988001/200000000000000000:ℚ) (28918763604248,28963299783925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (45169595411226,45484552366476), powerIntervalFromScaled (330120507349/164463820800:ℚ) (45357239877715,45674377798676)⟩,⟨powerIntervalFromScaled (1145029941676196859/500000000000000000:ℚ) (33489926645577,33548636600189), powerIntervalFromScaled (470023188692568001/200000000000000000:ℚ) (34778731137724,34841606991418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9746296331958,9747445288778), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (802036677281/411159552000:ℚ) (42628391283066,42914176388257), powerIntervalFromScaled (401759945483/205579776000:ℚ) (42799644132744,43087373410061)⟩,⟨powerIntervalFromScaled (101324483097195891/50000000000000000:ℚ) (28019012791535,28060877992129), powerIntervalFromScaled (1040983624973764149/500000000000000000:ℚ) (29144917859184,29190131844449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42596580584071,42882004906547), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42778389676205,43065877485462)⟩,⟨powerIntervalFromScaled (101165429602220891/50000000000000000:ℚ) (27954877681718,27996554080023), powerIntervalFromScaled (1039908828743814149/500000000000000000:ℚ) (29101033190607,29146115449315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (45357239877715,45674377798676), powerIntervalFromScaled (826876436963/411159552000:ℚ) (45545303833861,45864631227342)⟩,⟨powerIntervalFromScaled (114968726070440891/50000000000000000:ℚ) (33688814669713,33748162868175), powerIntervalFromScaled (1179846515837814149/500000000000000000:ℚ) (34985666157366,35049217440413)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (255/256:ℚ) (9915039962508,9915428034788)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (42799644132744,43087373410061), powerIntervalFromScaled (15784374601/8061952000:ℚ) (42971267236559,43260948093342)⟩,⟨powerIntervalFromScaled (508530377304848007/250000000000000000:ℚ) (28173070505492,28215390095333), powerIntervalFromScaled (1044916146845714031/500000000000000000:ℚ) (29305662530177,29351359834324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42778389676205,43065877485462), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42960616338692,43250175987708)⟩,⟨powerIntervalFromScaled (507999015891373007/250000000000000000:ℚ) (28130139228356,28172332070156), powerIntervalFromScaled (1044377541564014031/500000000000000000:ℚ) (29283630222556,29329261205136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (45545303833861,45864631227342), powerIntervalFromScaled (32488298257/16123904000:ℚ) (45733787415664,46055312799395)⟩,⟨powerIntervalFromScaled (577171869832773007/250000000000000000:ℚ) (33888036643585,33948025868885), powerIntervalFromScaled (1184634382148364031/500000000000000000:ℚ) (35192957425551,35257187084878)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915039962508,9915428034788), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (15784374601/8061952000:ℚ) (42971267236559,43260948093342), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43143260710609,43434900563487)⟩,⟨powerIntervalFromScaled (1020873361827837231/500000000000000000:ℚ) (28327259353690,28370034945533), powerIntervalFromScaled (524422728704158837/250000000000000000:ℚ) (29466553341149,29512735686901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42960616338692,43250175987708), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43143260710609,43434900563487)⟩,⟨powerIntervalFromScaled (1020340816934487231/500000000000000000:ℚ) (28305706361653,28348418138642), powerIntervalFromScaled (524422728704158837/250000000000000000:ℚ) (29466553341149,29512735686901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (45733787415664,46055312799395), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45922690758910,46246422661530)⟩,⟨powerIntervalFromScaled (1158999370783087231/500000000000000000:ℚ) (34087591225456,34148224254784), powerIntervalFromScaled (594710781155233837/250000000000000000:ℚ) (35400603571938,35465514548648)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T1Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T1Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T1Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T1Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T1Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T1Pack4Fast.wy smallRowParametersB7T1Pack4Fast.wz smallRowParametersB7T1Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4493764273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4158460273129/8000000000000:ℚ)):ℝ)*|v|^p+(((311591/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5059140273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4047532273129/8000000000000:ℚ)):ℝ)*|v|^p+(((263893/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T0Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T1Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
