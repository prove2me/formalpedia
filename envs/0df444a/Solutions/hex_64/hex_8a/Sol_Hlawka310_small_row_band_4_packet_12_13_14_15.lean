-- Prove2me | solution 1 for Hlawka310.small_row_band_4_packet_12_13_14_15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:45:51.846737+00:00
-- url     : https://prove2.me/submissions/b4e08c41-e601-4d16-9551-881febae0fb3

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

def smallRowParametersB4T12Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7885804273129/8000000000000:ℚ),(3333780273129/8000000000000:ℚ),(12653/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (31885837/160609200:ℚ) (309263677613,314304531103)⟩,⟨powerIntervalFromScaled (15463183880537231/500000000000000000:ℚ) (60936167787,61398296078), powerIntervalFromScaled (14164449599582657/20000000000000000:ℚ) (6027754452338,6032275941234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (3978399/2141456000:ℚ) (13438419,14310615)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11256471111348657/20000000000000000:ℚ) (4302528852471,4307907231269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1005321169873,1016120634213), powerIntervalFromScaled (44982853/535364000:ℚ) (48691745125,49912734287)⟩,⟨powerIntervalFromScaled (2434587256137231/500000000000000000:ℚ) (4044147566,4091223194), powerIntervalFromScaled (12435337269668657/20000000000000000:ℚ) (4979570201856,4984715745607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (309263677613,314304531103), powerIntervalFromScaled (12240313/200761500:ℚ) (24433798991,25126955805)⟩,⟨powerIntervalFromScaled (103178363640893547/200000000000000000:ℚ) (3786519936744,3791970801014), powerIntervalFromScaled (452518834782509753/500000000000000000:ℚ) (8638084131343,8639957616187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (13438419,14310615), powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356)⟩,⟨powerIntervalFromScaled (94848118549873547/200000000000000000:ℚ) (3346541844688,3351972579312), powerIntervalFromScaled (436802936306409753/500000000000000000:ℚ) (8201492691139,8203901726697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (48691745125,49912734287), powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871)⟩,⟨powerIntervalFromScaled (98854077399573547/200000000000000000:ℚ) (3555964292656,3561414652068), powerIntervalFromScaled (439299244941709753/500000000000000000:ℚ) (8270357989562,8272684788943)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (24433798991,25126955805), powerIntervalFromScaled (306312941/1606092000:ℚ) (283693308011,288433129555)⟩,⟨powerIntervalFromScaled (421498308989736957/500000000000000000:ℚ) (7783322151248,7786211911101), powerIntervalFromScaled (247090318775486227/250000000000000000:ℚ) (9829691540185,9829941654328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943)⟩,⟨powerIntervalFromScaled (383632614520336957/500000000000000000:ℚ) (6779251412827,6783155987908), powerIntervalFromScaled (236819979263711227/250000000000000000:ℚ) (9236063189726,9237150476400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871), powerIntervalFromScaled (5106487/16730125:ℚ) (779721565918,789029636411)⟩,⟨powerIntervalFromScaled (396468483646936957/500000000000000000:ℚ) (7114656381250,7118244946112), powerIntervalFromScaled (241771722064061227/250000000000000000:ℚ) (9520805004966,9521497558203)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (283693308011,288433129555), powerIntervalFromScaled (1433642201/6424368000:ℚ) (397660347357,403669729724)⟩,⟨powerIntervalFromScaled (59318029036143091/62500000000000000:ℚ) (9261948178713,9263000112045), powerIntervalFromScaled (12322380387784617/12500000000000000:ℚ) (9792198415033,9792503007830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765)⟩,⟨powerIntervalFromScaled (54090709579636841/62500000000000000:ℚ) (8089409154580,8091950203217), powerIntervalFromScaled (11383532475144617/12500000000000000:ℚ) (8717253435309,8719026259910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (779721565918,789029636411), powerIntervalFromScaled (144618763/428291200:ℚ) (968821585401,979397410536)⟩,⟨powerIntervalFromScaled (55719731031068091/62500000000000000:ℚ) (8449378894890,8451487962818), powerIntervalFromScaled (11702345065400867/12500000000000000:ℚ) (9077809367726,9079110450329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (397660347357,403669729724), powerIntervalFromScaled (821016319/3212184000:ℚ) (532396824165,539709350641)⟩,⟨powerIntervalFromScaled (958970008813911193/1000000000000000000:ℚ) (9403785197910,9404641520481), powerIntervalFromScaled (995429174163600251/1000000000000000000:ℚ) (9933004425110,9933103330436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660)⟩,⟨powerIntervalFromScaled (867735117812011193/1000000000000000000:ℚ) (8120749869202,8123254234495), powerIntervalFromScaled (912394829334900251/1000000000000000000:ℚ) (8741312659707,8743054682889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (968821585401,979397410536), powerIntervalFromScaled (396278647/1070728000:ℚ) (1180025113638,1191812771621)⟩,⟨powerIntervalFromScaled (893759666715911193/1000000000000000000:ℚ) (8480602566498,8482673081005), powerIntervalFromScaled (938313050359200251/1000000000000000000:ℚ) (9108065552271,9109326073094)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (532396824165,539709350641), powerIntervalFromScaled (3492455713/12848736000:ℚ) (607689285059,615657073790)⟩,⟨powerIntervalFromScaled (243136841594175363/250000000000000000:ℚ) (9599786746708,9600367560745), powerIntervalFromScaled (19832271444328861/20000000000000000:ℚ) (9877188283565,9877369079881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1551267243709,1564771294225)⟩,⟨powerIntervalFromScaled (219408986083300363/250000000000000000:ℚ) (8257066923399,8259409660726), powerIntervalFromScaled (18019016812606861/20000000000000000:ℚ) (8580910695480,8582856206845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1180025113638,1191812771621), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1294012407664,1306378305024)⟩,⟨powerIntervalFromScaled (225868810813325363/250000000000000000:ℚ) (8616212008932,8618113114376), powerIntervalFromScaled (18537014865382861/20000000000000000:ℚ) (8945277595735,8946754587402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (3492455713/12848736000:ℚ) (607689285059,615657073790), powerIntervalFromScaled (74016923/256974720:ℚ) (688331024281,696952111465)⟩,⟨powerIntervalFromScaled (243536476005390583/250000000000000000:ℚ) (9622947691375,9623495555916), powerIntervalFromScaled (496587518587012091/500000000000000000:ℚ) (9900017904269,9900165262205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1551267243709,1564771294225), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283)⟩,⟨powerIntervalFromScaled (218910694384940583/250000000000000000:ℚ) (8229566440496,8231942054394), powerIntervalFromScaled (449408620654512091/500000000000000000:ℚ) (8551110400728,8553093231016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1294012407664,1306378305024), powerIntervalFromScaled (862020773/2141456000:ℚ) (1413638741239,1426561019667)⟩,⟨powerIntervalFromScaled (225296253300340583/250000000000000000:ℚ) (8584183428348,8586124831928), powerIntervalFromScaled (462271362456762091/500000000000000000:ℚ) (8912612323039,8914132226691)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (688331024281,696952111465), powerIntervalFromScaled (3909236587/12848736000:ℚ) (774368770621,783638048787)⟩,⟨powerIntervalFromScaled (974638725520811359/1000000000000000000:ℚ) (9630091683433,9630629368056), powerIntervalFromScaled (198727764805939383/200000000000000000:ℚ) (9906801998523,9906939404830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1789337504261,1803715821294)⟩,⟨powerIntervalFromScaled (872630948270111359/1000000000000000000:ℚ) (8188066560449,8190491529523), powerIntervalFromScaled (179133770982259383/200000000000000000:ℚ) (8507196782546,8509234325708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1413638741239,1426561019667), powerIntervalFromScaled (71740201/171316480:ℚ) (1538939016301,1552393357835)⟩,⟨powerIntervalFromScaled (897763194616011359/1000000000000000000:ℚ) (8536400565516,8538401760334), powerIntervalFromScaled (184221610466779383/200000000000000000:ℚ) (8864072088302,8865655431366)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (774368770621,783638048787), powerIntervalFromScaled (257351689/803046000:ℚ) (865847065289,875756407014)⟩,⟨powerIntervalFromScaled (487012976685012113/500000000000000000:ℚ) (9621209129678,9621759470417), powerIntervalFromScaled (993005066385150551/1000000000000000000:ℚ) (9897532008111,9897683010903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1789337504261,1803715821294), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556)⟩,⟨powerIntervalFromScaled (434301329857912113/500000000000000000:ℚ) (8132665491101,8135155862534), powerIntervalFromScaled (891508193021150551/1000000000000000000:ℚ) (8449274549491,8451383745973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71740201/171316480:ℚ) (1538939016301,1552393357835), powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961)⟩,⟨powerIntervalFromScaled (446605464237662113/500000000000000000:ℚ) (8472963773360,8475043735604), powerIntervalFromScaled (916548041817150551/1000000000000000000:ℚ) (8799758706316,8801425497416)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (865847065289,875756407014), powerIntervalFromScaled (4326017461/12848736000:ℚ) (962808473320,973346844028)⟩,⟨powerIntervalFromScaled (486154052977798207/500000000000000000:ℚ) (9596321672053,9596907408512), powerIntervalFromScaled (495637181756493633/500000000000000000:ℚ) (9872231054155,9872419100983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2045669672470,2060824092607)⟩,⟨powerIntervalFromScaled (431780190548848207/500000000000000000:ℚ) (8063488062030,8066059314803), powerIntervalFromScaled (443169039006193633/500000000000000000:ℚ) (8377475168973,8379672369778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961), powerIntervalFromScaled (1932431983/4282912000:ℚ) (1806695201174,1821131223072)⟩,⟨powerIntervalFromScaled (443764834025598207/500000000000000000:ℚ) (8394005929840,8396182949323), powerIntervalFromScaled (455432187086243633/500000000000000000:ℚ) (8719806640325,8721576200883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (4326017461/12848736000:ℚ) (962808473320,973346844028), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1065293765053,1076447326336)⟩,⟨powerIntervalFromScaled (969486103939039083/1000000000000000000:ℚ) (9555482274446,9556125886984), powerIntervalFromScaled (39537911545212969/40000000000000000:ℚ) (9830954044729,9831202320728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2045669672470,2060824092607), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2180737902590,2196239685513)⟩,⟨powerIntervalFromScaled (857506868021339083/1000000000000000000:ℚ) (7980686063126,7983352971724), powerIntervalFromScaled (35206466748612969/40000000000000000:ℚ) (8291957247746,8294258079051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1932431983/4282912000:ℚ) (1806695201174,1821131223072), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1949215357705,1964096410996)⟩,⟨powerIntervalFromScaled (880721195473039083/1000000000000000000:ℚ) (8299692880292,8301984391047), powerIntervalFromScaled (36162364633796969/40000000000000000:ℚ) (8624383468698,8626274264642)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1065293765053,1076447326336), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1286991029319,1299322709143)⟩,⟨powerIntervalFromScaled (477069220090716341/500000000000000000:ℚ) (9334348396894,9335300879767), powerIntervalFromScaled (990318628368597189/1000000000000000000:ℚ) (9858268109805,9858476559227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2180737902590,2196239685513), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525)⟩,⟨powerIntervalFromScaled (417990886371616341/500000000000000000:ℚ) (7688474474695,7691468707735), powerIntervalFromScaled (878774214614897189/1000000000000000000:ℚ) (8272785174749,8275109060164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1949215357705,1964096410996), powerIntervalFromScaled (107041121/214145600:ℚ) (2251693169081,2267361642927)⟩,⟨powerIntervalFromScaled (428667273401516341/500000000000000000:ℚ) (7978332982225,7981002590673), powerIntervalFromScaled (901926469103397189/1000000000000000000:ℚ) (8594548437625,8596476819339)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1286991029319,1299322709143), powerIntervalFromScaled (144618763/321218400:ℚ) (1798299775475,1812707984804)⟩,⟨powerIntervalFromScaled (457528286591038609/500000000000000000:ℚ) (8778755754778,8780449647299), powerIntervalFromScaled (493046093852660807/500000000000000000:ℚ) (9796596862769,9796895075466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702)⟩,⟨powerIntervalFromScaled (392865216496138609/500000000000000000:ℚ) (7019981904604,7023662088680), powerIntervalFromScaled (434156559640910807/500000000000000000:ℚ) (8128688056726,8131183102183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2251693169081,2267361642927), powerIntervalFromScaled (151167271/267682000:ℚ) (2927204064303,2943978360557)⟩,⟨powerIntervalFromScaled (400964767803388609/500000000000000000:ℚ) (7233359416402,7236830477683), powerIntervalFromScaled (444810986864560807/500000000000000000:ℚ) (8423057288404,8425198724349)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1798299775475,1812707984804), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (473930011226362769/500000000000000000:ℚ) (9244363483721,9245439445648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (409392740934912769/500000000000000000:ℚ) (7457537218102,7460778541632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2927204064303,2943978360557), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (417484796784962769/500000000000000000:ℚ) (7674819410726,7677828542531)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (674132563/803046000:ℚ) (6864525097300,6876547517645)⟩,⟨powerIntervalFromScaled (880070496471/2000000000000:ℚ) (2998422473660,3003776969306), powerIntervalFromScaled (437883141752751793/500000000000000000:ℚ) (8231269650142,8233643231814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8463658298199,8470227211579)⟩,⟨powerIntervalFromScaled (2806672788421/10000000000000:ℚ) (1550020626659,1554306989141), powerIntervalFromScaled (364553570625051793/500000000000000000:ℚ) (6290355079328,6294675929609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895)⟩,⟨powerIntervalFromScaled (447202017221/2000000000000:ℚ) (1110425772679,1114046742800), powerIntervalFromScaled (364553570625051793/500000000000000000:ℚ) (6290355079328,6294675929609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6864525097300,6876547517645), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (348543779667513043/500000000000000000:ℚ) (5889210984705,5893831548675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8463658298199,8470227211579), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268587119622563043/500000000000000000:ℚ) (4017915272788,4023345725225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (239938472354113043/500000000000000000:ℚ) (3405063054508,3410501177193)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (275225038268209753/500000000000000000:ℚ) (4164454233717,4169861475899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (319527355434709753/500000000000000000:ℚ) (5184035491497,5189083004217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458831720979909753/500000000000000000:ℚ) (8815476281324,8817122742531)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23415709025314,23508990603833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12313477208908657/20000000000000000:ℚ) (4908134664937,4913311553918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678)⟩,⟨powerIntervalFromScaled (4892352460310593/125000000000000000:ℚ) (86089023670,86697518289), powerIntervalFromScaled (13291111106598657/20000000000000000:ℚ) (5490374773031,5495253203335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051), powerIntervalFromScaled (429021187/267682000:ℚ) (27440971536607,27570718180468)⟩,⟨powerIntervalFromScaled (39432623006823093/125000000000000000:ℚ) (1839958843483,1844578407798), powerIntervalFromScaled (20436932362178657/20000000000000000:ℚ) (10321698269564,10322183102414)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23415709025314,23508990603833), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25654492119495,25767684834848)⟩,⟨powerIntervalFromScaled (115831030525398461/500000000000000000:ℚ) (1169655985440,1173379773476), powerIntervalFromScaled (301406095144061971/500000000000000000:ℚ) (4758426295983,4763663854708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131)⟩,⟨powerIntervalFromScaled (140060507965098461/500000000000000000:ℚ) (1545596111597,1549876801323), powerIntervalFromScaled (314204326608211971/500000000000000000:ℚ) (5057813259332,5062922730420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27440971536607,27570718180468), powerIntervalFromScaled (1785548227/1070728000:ℚ) (29872927819992,30026085281559)⟩,⟨powerIntervalFromScaled (317094156090048461/500000000000000000:ℚ) (5126215363325,5131291829600), powerIntervalFromScaled (514326117479611971/500000000000000000:ℚ) (10422571605549,10423211555139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25654492119495,25767684834848), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (155034605974637231/500000000000000000:ℚ) (1794000247071,1798571813019), powerIntervalFromScaled (8805989146895387/12500000000000000:ℚ) (5981064354519,5985619764424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (167717059968187231/500000000000000000:ℚ) (2013392168083,2018177868632), powerIntervalFromScaled (8805989146895387/12500000000000000:ℚ) (5981064354519,5985619764424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (29872927819992,30026085281559), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (365956390999487231/500000000000000000:ℚ) (6325903619210,6330196046550), powerIntervalFromScaled (14376321806141637/12500000000000000:ℚ) (12274050320811,12277781758755)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T12Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T12Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (322836769/535364000:ℚ) (3370681599601,3387773698405)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (169388684920362769/500000000000000000:ℚ) (2042905228773,2047716940301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1005321169873,1016120634213), powerIntervalFromScaled (221487453/428291200:ℚ) (2422486984621,2438514557532)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8392453661496657/20000000000000000:ℚ) (2796564393219,2801847653286)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3370681599601,3387773698405), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4302500454452,4319411184348)⟩,⟨powerIntervalFromScaled (17292679070033547/200000000000000000:ℚ) (275438689202,276908109575), powerIntervalFromScaled (380104253916656177/1000000000000000000:ℚ) (2418775686904,2423866246401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2152096934477,2167528402941)⟩,⟨powerIntervalFromScaled (60330334698173547/200000000000000000:ℚ) (1722995414902,1727489375675), powerIntervalFromScaled (575736811242256177/1000000000000000000:ℚ) (4448147064044,4453487895869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2422486984621,2438514557532), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3381854761113,3398951199154)⟩,⟨powerIntervalFromScaled (35701878773913547/200000000000000000:ℚ) (797939545535,800933500541), powerIntervalFromScaled (474923715414656177/1000000000000000000:ℚ) (3353617362144,3359049070070)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4302500454452,4319411184348), powerIntervalFromScaled (1524218139/2141456000:ℚ) (4814227794226,4830624238529)⟩,⟨powerIntervalFromScaled (232176001121288077/1000000000000000000:ℚ) (1173465385208,1177195631204), powerIntervalFromScaled (370134561083596429/1000000000000000000:ℚ) (2326261513789,2331292037441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2152096934477,2167528402941), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2583443349375,2599757866750)⟩,⟨powerIntervalFromScaled (455262638299188077/1000000000000000000:ℚ) (3151892245282,3157287345340), powerIntervalFromScaled (585174913081096429/1000000000000000000:ℚ) (4555548755084,4560857356845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3381854761113,3398951199154), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3926076597087,3943186626566)⟩,⟨powerIntervalFromScaled (320919762317588077/1000000000000000000:ℚ) (1886864019163,1891530815433), powerIntervalFromScaled (462199130417496429/1000000000000000000:ℚ) (3222606059859,3228016109341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524218139/2141456000:ℚ) (4814227794226,4830624238529), powerIntervalFromScaled (120138137/160609200:ℚ) (5356825747003,5372400917878)⟩,⟨powerIntervalFromScaled (261255888834276459/1000000000000000000:ℚ) (1395298297576,1399374760351), powerIntervalFromScaled (196092218516059753/500000000000000000:ℚ) (2532401592375,2537558730037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2583443349375,2599757866750), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046)⟩,⟨powerIntervalFromScaled (491089108217476459/1000000000000000000:ℚ) (3522432554571,3527881029119), powerIntervalFromScaled (307631440758609753/500000000000000000:ℚ) (4903328115241,4908507058263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3926076597087,3943186626566), powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141)⟩,⟨powerIntervalFromScaled (345429284407976459/1000000000000000000:ℚ) (2102031069451,2106892998166), powerIntervalFromScaled (240499778373009753/500000000000000000:ℚ) (3416757457553,3422196877157)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5356825747003,5372400917878), powerIntervalFromScaled (3281307341/4282912000:ℚ) (5639773750404,5654817641950)⟩,⟨powerIntervalFromScaled (153179083369986957/500000000000000000:ℚ) (1762583788631,1767121541789), powerIntervalFromScaled (185421955356888939/500000000000000000:ℚ) (2332805908325,2337840855624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3310085410186,3327150959105)⟩,⟨powerIntervalFromScaled (269562417512236957/500000000000000000:ℚ) (4039341061631,4044768607740), powerIntervalFromScaled (300404699989188939/500000000000000000:ℚ) (4735247268028,4740493602076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4824364619076,4840748229547)⟩,⟨powerIntervalFromScaled (193882553990136957/500000000000000000:ℚ) (2490640946927,2495774511930), powerIntervalFromScaled (227566430615138939/500000000000000000:ℚ) (3150574005970,3155968805186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (3281307341/4282912000:ℚ) (5639773750404,5654817641950), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5930525266138,5944954583094)⟩,⟨powerIntervalFromScaled (310348938351186107/1000000000000000000:ℚ) (1796375471786,1800949560780), powerIntervalFromScaled (373038152900836511/1000000000000000000:ℚ) (2353086808961,2358135292519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3310085410186,3327150959105), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611)⟩,⟨powerIntervalFromScaled (545751868599486107/1000000000000000000:ℚ) (4112404320687,4117820695742), powerIntervalFromScaled (606006986922636511/1000000000000000000:ℚ) (4795475369569,4800698555088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4824364619076,4840748229547), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5145860821932,5161787142357)⟩,⟨powerIntervalFromScaled (388665682424886107/1000000000000000000:ℚ) (2499133013533,2504271455557), powerIntervalFromScaled (454579066033636511/1000000000000000000:ℚ) (3144950682837,3150344189549)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5930525266138,5944954583094), powerIntervalFromScaled (1359097149/1713164800:ℚ) (6078835930388,6092926065448)⟩,⟨powerIntervalFromScaled (163070061538875717/500000000000000000:ℚ) (1932070769967,1936781451182), powerIntervalFromScaled (358303952947727877/1000000000000000000:ℚ) (2217981678688,2222934990838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3709689169851,3726838758655)⟩,⟨powerIntervalFromScaled (281374426878525717/500000000000000000:ℚ) (4301690966230,4307069540187), powerIntervalFromScaled (593978414123027877/1000000000000000000:ℚ) (4656461524393,4661736424861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5145860821932,5161787142357), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5310775011679,5326430178857)⟩,⟨powerIntervalFromScaled (201394855868425717/500000000000000000:ℚ) (2633513511243,2638723528579), powerIntervalFromScaled (436770397368327877/1000000000000000000:ℚ) (2965836547621,2971180943441)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1359097149/1713164800:ℚ) (6078835930388,6092926065448), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6229107712298,6242837055441)⟩,⟨powerIntervalFromScaled (162772174107759127/500000000000000000:ℚ) (1926894327538,1931600063874), powerIntervalFromScaled (357215788385314249/1000000000000000000:ℚ) (2208105058181,2213050943238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3709689169851,3726838758655), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719)⟩,⟨powerIntervalFromScaled (281641766993859127/500000000000000000:ℚ) (4307689304758,4313066476263), powerIntervalFromScaled (594130464439014249/1000000000000000000:ℚ) (4658210623956,4663484911531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5310775011679,5326430178857), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5478474784807,5493829835194)⟩,⟨powerIntervalFromScaled (200222535120109127/500000000000000000:ℚ) (2611051024831,2616249799735), powerIntervalFromScaled (434021880256214249/1000000000000000000:ℚ) (2938492134050,2943827645492)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6229107712298,6242837055441), powerIntervalFromScaled (20852199361/25697472000:ℚ) (6381343955955,6394690639657)⟩,⟨powerIntervalFromScaled (40519888344487189/125000000000000000:ℚ) (1914875647347,1919569823043), powerIntervalFromScaled (355336839003160039/1000000000000000000:ℚ) (2191084042194,2196016973816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3989663318073,4006751039060)⟩,⟨powerIntervalFromScaled (70369133351949689/125000000000000000:ℚ) (4303981627069,4309359666915), powerIntervalFromScaled (593416169885660039/1000000000000000000:ℚ) (4649995606764,4655272764474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5478474784807,5493829835194), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5648966189974,5663991697681)⟩,⟨powerIntervalFromScaled (49653625119187189/125000000000000000:ℚ) (2580339823151,2585522763212), powerIntervalFromScaled (430400131752260039/1000000000000000000:ℚ) (2902583552466,2907906823744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (20852199361/25697472000:ℚ) (6381343955955,6394690639657), powerIntervalFromScaled (878544601/1070728000:ℚ) (6535547973500,6548489874842)⟩,⟨powerIntervalFromScaled (16099361511698109/50000000000000000:ℚ) (1896080222247,1900756094333), powerIntervalFromScaled (88167564851386227/250000000000000000:ℚ) (2167000183717,2171914451650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3989663318073,4006751039060), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874)⟩,⟨powerIntervalFromScaled (28087997731538109/50000000000000000:ℚ) (4290603966089,4295985099642), powerIntervalFromScaled (147959580798436227/250000000000000000:ℚ) (4631865355171,4637148771061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5648966189974,5663991697681), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5822255202470,5836921284079)⟩,⟨powerIntervalFromScaled (19657204465513109/50000000000000000:ℚ) (2541499051432,2546661188363), powerIntervalFromScaled (106477009000911227/250000000000000000:ℚ) (2858241591712,2863548838921)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (47/128:ℚ) (1160136150373,1171817773691)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6535547973500,6548489874842), powerIntervalFromScaled (42403011911/51394944000:ℚ) (6613388923949,6626120058775)⟩,⟨powerIntervalFromScaled (20427714479574341/62500000000000000:ℚ) (1938187217829,1942903715379), powerIntervalFromScaled (343307809108587163/1000000000000000000:ℚ) (2083115931451,2087962066609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874), powerIntervalFromScaled (137427830719/205579776000:ℚ) (4206808579026,4223785042281)⟩,⟨powerIntervalFromScaled (35442308332661841/62500000000000000:ℚ) (4350322094441,4355688942741), powerIntervalFromScaled (583488328754887163/1000000000000000000:ℚ) (4536296295146,4541610952771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5822255202470,5836921284079), powerIntervalFromScaled (53656095509/68526592000:ℚ) (5909950659156,5924425679743)⟩,⟨powerIntervalFromScaled (24813304348524341/62500000000000000:ℚ) (2578280073520,2583461932251), powerIntervalFromScaled (414637086211587163/1000000000000000000:ℚ) (2747947290456,2753210224083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/128:ℚ) (1160136150373,1171817773691), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (42403011911/51394944000:ℚ) (6613388923949,6626120058775), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6691723045776,6704237788524)⟩,⟨powerIntervalFromScaled (325121502626239621/1000000000000000000:ℚ) (1923223080845,1927925297670), powerIntervalFromScaled (170717616559952453/500000000000000000:ℚ) (2066465299569,2071297321310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137427830719/205579776000:ℚ) (4206808579026,4223785042281), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4280559547359,4297486231160)⟩,⟨powerIntervalFromScaled (565796658362639621/1000000000000000000:ℚ) (4335918551989,4341288957507), powerIntervalFromScaled (291046633806102453/500000000000000000:ℚ) (4520391225324,4525710794645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53656095509/68526592000:ℚ) (5909950659156,5924425679743), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5998347726129,6012624045390)⟩,⟨powerIntervalFromScaled (394282876939639621/1000000000000000000:ℚ) (2552308175160,2557476189236), powerIntervalFromScaled (205889529799602453/500000000000000000:ℚ) (2720199937872,2725450700629)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (45/128:ℚ) (1056587503479,1067690662058)⟩ ![
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6691723045776,6704237788524), powerIntervalFromScaled (14289584679/17131648000:ℚ) (6770550744302,6782843438063)⟩,⟨powerIntervalFromScaled (161602421404362809/500000000000000000:ℚ) (1906610173235,1911296333593), powerIntervalFromScaled (339367379242576649/1000000000000000000:ℚ) (2048127810732,2052944059031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4280559547359,4297486231160), powerIntervalFromScaled (27931723769/41115955200:ℚ) (4354996513325,4371866966115)⟩,⟨powerIntervalFromScaled (282151245001762809/500000000000000000:ℚ) (4319127884043,4324502346862), powerIntervalFromScaled (580483729084276649/1000000000000000000:ℚ) (4502063021974,4507388148500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5998347726129,6012624045390), powerIntervalFromScaled (54399691551/68526592000:ℚ) (6087447130504,6101517052247)⟩,⟨powerIntervalFromScaled (195668740695162809/500000000000000000:ℚ) (2524381128477,2529533818534), powerIntervalFromScaled (408704911207276649/1000000000000000000:ℚ) (2690454657383,2695691906966)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/128:ℚ) (1056587503479,1067690662058), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (14289584679/17131648000:ℚ) (6770550744302,6782843438063), powerIntervalFromScaled (431016251/513949440:ℚ) (6849872422971,6861937379611)⟩,⟨powerIntervalFromScaled (160546926884640699/500000000000000000:ℚ) (1888366097211,1893034377223), powerIntervalFromScaled (4213808592420867/12500000000000000:ℚ) (2028122266443,2032921028776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27931723769/41115955200:ℚ) (4354996513325,4371866966115), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445)⟩,⟨powerIntervalFromScaled (281297395342940699/500000000000000000:ℚ) (4299963095561,4305342071208), powerIntervalFromScaled (7233251381142117/12500000000000000:ℚ) (4481325716034,4486656996960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54399691551/68526592000:ℚ) (6087447130504,6101517052247), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6177249595156,6191105367580)⟩,⟨powerIntervalFromScaled (194088527486190699/500000000000000000:ℚ) (2494524304414,2499660104958), powerIntervalFromScaled (5067688109668367/12500000000000000:ℚ) (2658737759412,2663960063100)⟩⟩]))

private theorem secondLRLRLLChecked : secondLRLRLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (43/128:ℚ) (958199069435,968708610175)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6849872422971,6861937379611), powerIntervalFromScaled (43334496163/51394944000:ℚ) (6929688483365,6941519983655)⟩,⟨powerIntervalFromScaled (318788945512511193/1000000000000000000:ℚ) (1868510004614,1873158527306), powerIntervalFromScaled (66929521368356897/200000000000000000:ℚ) (2006468999902,2011248506271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445), powerIntervalFromScaled (141889406971/205579776000:ℚ) (4505931735043,4522670122227)⟩,⟨powerIntervalFromScaled (560673931655311193/1000000000000000000:ℚ) (4278438569801,4283822463091), powerIntervalFromScaled (115324563776936897/200000000000000000:ℚ) (4458194715599,4463532693641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6177249595156,6191105367580), powerIntervalFromScaled (55143287593/68526592000:ℚ) (6267755838769,6281389654745)⟩,⟨powerIntervalFromScaled (384801978403511193/1000000000000000000:ℚ) (2462764862569,2467882115816), powerIntervalFromScaled (80381977924656897/200000000000000000:ℚ) (2625077325315,2630283153782)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/128:ℚ) (958199069435,968708610175), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (43334496163/51394944000:ℚ) (6929688483365,6941519983655), powerIntervalFromScaled (7261227871/8565824000:ℚ) (7009999325230,7021591618964)⟩,⟨powerIntervalFromScaled (12651621473711017/40000000000000000:ℚ) (1847062614982,1851689445383), powerIntervalFromScaled (66399319318989861/200000000000000000:ℚ) (1983189893752,1987948311765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (141889406971/205579776000:ℚ) (4505931735043,4522670122227), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4582431625356,4599094054387)⟩,⟨powerIntervalFromScaled (22341611732019017/40000000000000000:ℚ) (4254570074458,4259959233361), powerIntervalFromScaled (114874454285429861/200000000000000000:ℚ) (4432686812168,4438031969420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55143287593/68526592000:ℚ) (6267755838769,6281389654745), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6358966575896,6372370573235)⟩,⟨powerIntervalFromScaled (15248505656627017/40000000000000000:ℚ) (2429131781145,2434228730909), powerIntervalFromScaled (79637972210909861/200000000000000000:ℚ) (2589503236244,2594690957418)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (41/128:ℚ) (864935768376,874838965452)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (7009999325230,7021591618964), powerIntervalFromScaled (43800238289/51394944000:ℚ) (7090805346488,7102152652606)⟩,⟨powerIntervalFromScaled (313599055731583643/1000000000000000000:ℚ) (1824046236377,1828649376680), powerIntervalFromScaled (41144015726625857/125000000000000000:ℚ) (1958308400412,1963043830425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4582431625356,4599094054387), powerIntervalFromScaled (144120195097/205579776000:ℚ) (4659620782587,4676200554779)⟩,⟨powerIntervalFromScaled (556194265514283643/1000000000000000000:ℚ) (4228374769124,4233769478669), powerIntervalFromScaled (71488611975050857/125000000000000000:ℚ) (4404820188181,4410172940014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6358966575896,6372370573235), powerIntervalFromScaled (11177376727/13705318400:ℚ) (6450882517003,6464048778732)⟩,⟨powerIntervalFromScaled (377409443118983643/1000000000000000000:ℚ) (2393655890269,2398730675901), powerIntervalFromScaled (49281925093300857/125000000000000000:ℚ) (2552047205175,2557215078156)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/128:ℚ) (864935768376,874838965452), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (43800238289/51394944000:ℚ) (7090805346488,7102152652606), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7172106943258,7183203449966)⟩,⟨powerIntervalFromScaled (77678734927085853/250000000000000000:ℚ) (1799484789119,1804062173901), powerIntervalFromScaled (326114674250500251/1000000000000000000:ℚ) (1931849565175,1936560035502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144120195097/205579776000:ℚ) (4659620782587,4676200554779), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258)⟩,⟨powerIntervalFromScaled (138409062019785853/250000000000000000:ℚ) (4199871214104,4205271690311), powerIntervalFromScaled (569233130640600251/1000000000000000000:ℚ) (4374614425886,4379975114877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11177376727/13705318400:ℚ) (6450882517003,6464048778732), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6543504368526,6556424923150)⟩,⟨powerIntervalFromScaled (93348198097485853/250000000000000000:ℚ) (2356369908904,2361420559305), powerIntervalFromScaled (390106957199000251/1000000000000000000:ℚ) (2512742812360,2517888981400)⟩⟩]))

private theorem secondLRLRLRChecked : secondLRLRLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) true)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split secondLRLRLL secondLRLRLR

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLRLLChecked secondLRLRLRChecked

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7172106943258,7183203449966), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7336198438895,7346775789061)⟩,⟨powerIntervalFromScaled (74858873712400363/250000000000000000:ℚ) (1704453613771,1708926601763), powerIntervalFromScaled (6552851206142861/20000000000000000:ℚ) (1945144449204,1949867527833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4895331867079,4911622869321)⟩,⟨powerIntervalFromScaled (135737696705900363/250000000000000000:ℚ) (4081471419854,4086892761082), powerIntervalFromScaled (11422065071674861/20000000000000000:ℚ) (4395718615886,4401073791721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6543504368526,6556424923150), powerIntervalFromScaled (28501138849/34263296000:ℚ) (6730868608689,6743273617862)⟩,⟨powerIntervalFromScaled (89946427992375363/250000000000000000:ℚ) (2231453270950,2236416608515), powerIntervalFromScaled (7810056355606861/20000000000000000:ℚ) (2516484998734,2521633273239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7336198438895,7346775789061), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7502276945680,7512311526282)⟩,⟨powerIntervalFromScaled (73152490634965583/250000000000000000:ℚ) (1647750665450,1652157646069), powerIntervalFromScaled (160162060895212091/500000000000000000:ℚ) (1881727654869,1886389364071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4895331867079,4911622869321), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103)⟩,⟨powerIntervalFromScaled (134160343564440583/250000000000000000:ℚ) (4012068476388,4017499692571), powerIntervalFromScaled (282205389486012091/500000000000000000:ℚ) (4320344080291,4325718252471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28501138849/34263296000:ℚ) (6730868608689,6743273617862), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6921064869058,6932921799122)⟩,⟨powerIntervalFromScaled (87637233813965583/250000000000000000:ℚ) (2147901581281,2152800766947), powerIntervalFromScaled (190428552405512091/500000000000000000:ℚ) (2425808329876,2430903236035)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7502276945680,7512311526282), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7840407388604,7849284626244)⟩,⟨powerIntervalFromScaled (268074067775111359/1000000000000000000:ℚ) (1449052606000,1453204742354), powerIntervalFromScaled (320214248879250551/1000000000000000000:ℚ) (1880780679198,1885441448245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176)⟩,⟨powerIntervalFromScaled (512902969881911359/1000000000000000000:ℚ) (3754375007277,3759827078420), powerIntervalFromScaled (564848591337050551/1000000000000000000:ℚ) (4325262273971,4330635265662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6921064869058,6932921799122), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7309975435289,7320636902828)⟩,⟨powerIntervalFromScaled (320938840116711359/1000000000000000000:ℚ) (1887028605705,1891695564639), powerIntervalFromScaled (378335456541450551/1000000000000000000:ℚ) (2402278344547,2407358588446)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7840407388604,7849284626244), powerIntervalFromScaled (397992053/428291200:ℚ) (8540647266980,8546915950365)⟩,⟨powerIntervalFromScaled (107475597660948207/500000000000000000:ℚ) (1047970715806,1051478184560), powerIntervalFromScaled (312807266013497189/1000000000000000000:ℚ) (1817292712488,1821888820105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6078053533446,6092145502244)⟩,⟨powerIntervalFromScaled (230214120066998207/500000000000000000:ℚ) (3204505316672,3209911760473), powerIntervalFromScaled (558300892527497189/1000000000000000000:ℚ) (4251894610545,4257284347341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7309975435289,7320636902828), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8122019361104,8129880982198)⟩,⟨powerIntervalFromScaled (128327346069298207/500000000000000000:ℚ) (1359390296662,1363414504866), powerIntervalFromScaled (365850461344997189/1000000000000000000:ℚ) (2286861546944,2291864858943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8540647266980,8546915950365), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9273017816366,9276273700998)⟩,⟨powerIntervalFromScaled (84350000781338609/500000000000000000:ℚ) (734435924770,737282170411), powerIntervalFromScaled (130363281969610807/500000000000000000:ℚ) (1391152257836,1395222757830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6078053533446,6092145502244), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742)⟩,⟨powerIntervalFromScaled (206774218294138609/500000000000000000:ℚ) (2737367486185,2742625828377), powerIntervalFromScaled (253492968646310807/500000000000000000:ℚ) (3690995672786,3696448925833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8122019361104,8129880982198), powerIntervalFromScaled (814772927/856582400:ℚ) (8979972419841,8984467217883)⟩,⟨powerIntervalFromScaled (98940324937088609/500000000000000000:ℚ) (928153563464,931427512434), powerIntervalFromScaled (151294677263410807/500000000000000000:ℚ) (1730859795489,1735362562173)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9273017816366,9276273700998), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (31031751568971281/1000000000000000000:ℚ) (61241084625,61705069125), powerIntervalFromScaled (100194109181812769/500000000000000000:ℚ) (945462335786,948771372008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (223063722807862769/500000000000000000:ℚ) (3059529949846,3064901975201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8979972419841,8984467217883), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (31031751568971281/1000000000000000000:ℚ) (61241084625,61705069125), powerIntervalFromScaled (114846379008062769/500000000000000000:ℚ) (1155095799796,1158794734223)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3075058422747/10000000000000:ℚ) (1772280735535,1776829013199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15080078612305,15109053785835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (766430757167/2000000000000:ℚ) (2447879821427,2452988173463)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16272687586654,16309754132959)⟩,⟨powerIntervalFromScaled (10428843740424341/62500000000000000:ℚ) (722721813575,725539941608), powerIntervalFromScaled (446037356743150551/1000000000000000000:ℚ) (3058623461339,3063995239957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519), powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (252681787428250551/1000000000000000000:ℚ) (1328626420698,1332604742406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15080078612305,15109053785835), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17486983136181,17532710950453)⟩,⟨powerIntervalFromScaled (15130206173824341/62500000000000000:ℚ) (1247664810276,1251517255922), powerIntervalFromScaled (568333038492550551/1000000000000000000:ℚ) (4364468494155,4369831780001)⟩⟩]

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16272687586654,16309754132959), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16779534435667,16820166099002)⟩,⟨powerIntervalFromScaled (41939616173374689/125000000000000000:ℚ) (2014121528122,2018907879175), powerIntervalFromScaled (104360316225311227/250000000000000000:ℚ) (2775258862231,2780533370085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810), powerIntervalFromScaled (61962960739/51394944000:ℚ) (14920836621920,14948764242134)⟩,⟨powerIntervalFromScaled (17930362465987189/125000000000000000:ℚ) (578900398489,581348768025), powerIntervalFromScaled (57575269803611227/250000000000000000:ℚ) (1159587265154,1163293895207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17486983136181,17532710950453), powerIntervalFromScaled (22616024897/17131648000:ℚ) (18118434093984,18168824582542)⟩,⟨powerIntervalFromScaled (57118310542462189/125000000000000000:ℚ) (3169012195586,3174411128594), powerIntervalFromScaled (138076778313811227/250000000000000000:ℚ) (4185085149775,4190488504675)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16779534435667,16820166099002), powerIntervalFromScaled (331943657/256974720:ℚ) (17294670877700,17338999792958)⟩,⟨powerIntervalFromScaled (179003086594625717/500000000000000000:ℚ) (2215277514531,2220228799678), powerIntervalFromScaled (443619360719914249/1000000000000000000:ℚ) (3034325195442,3039690211592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (14920836621920,14948764242134), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15501521083517,15533306613771)⟩,⟨powerIntervalFromScaled (86068195907275717/500000000000000000:ℚ) (756491167026,759389602879), powerIntervalFromScaled (263050042801214249/1000000000000000000:ℚ) (1409380545870,1413477125428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22616024897/17131648000:ℚ) (18118434093984,18168824582542), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18761830974701,18817078907858)⟩,⟨powerIntervalFromScaled (245948069510475717/500000000000000000:ℚ) (3530929347640,3536378344356), powerIntervalFromScaled (591427272209914249/1000000000000000000:ℚ) (4627145877666,4632430905400)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17294670877700,17338999792958), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17818113328069,17866273084269)⟩,⟨powerIntervalFromScaled (378931484430586107/1000000000000000000:ℚ) (2407833401564,2412917137671), powerIntervalFromScaled (468262836368136511/1000000000000000000:ℚ) (3284830100517,3290251401357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15501521083517,15533306613771), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16094030173996,16129857649976)⟩,⟨powerIntervalFromScaled (199616505012286107/1000000000000000000:ℚ) (940124653488,943422920058), powerIntervalFromScaled (294621292938836511/1000000000000000000:ℚ) (1664396200408,1668822853619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18761830974701,18817078907858), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19417201081016,19477503658636)⟩,⟨powerIntervalFromScaled (525647494130686107/1000000000000000000:ℚ) (3892046815787,3897490894655), powerIntervalFromScaled (629385893804836511/1000000000000000000:ℚ) (5069358307001,5074462303041)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (31/64:ℚ) (2104460107865,2119770678265)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17818113328069,17866273084269), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18082954382183,18133080105049)⟩,⟨powerIntervalFromScaled (83015382637926843/200000000000000000:ℚ) (2752225337884,2757490110950), powerIntervalFromScaled (232227247959488939/500000000000000000:ℚ) (3245705706357,3251120138649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16094030173996,16129857649976), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16394728051397,16432646315694)⟩,⟨powerIntervalFromScaled (48533719556466843/200000000000000000:ℚ) (1252093465919,1255952994133), powerIntervalFromScaled (147205558491738939/500000000000000000:ℚ) (1662654316979,1667078923147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19417201081016,19477503658636), powerIntervalFromScaled (47091039899/34263296000:ℚ) (19749384522417,19812289123550)⟩,⟨powerIntervalFromScaled (114997137696866843/200000000000000000:ℚ) (4439634713452,4444977936702), powerIntervalFromScaled (316187698884538939/500000000000000000:ℚ) (5104728081617,5109815062188)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2104460107865,2119770678265), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18082954382183,18133080105049), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (212377684576636957/500000000000000000:ℚ) (2846898591463,2852201576492), powerIntervalFromScaled (95038500229294363/200000000000000000:ℚ) (3356402644042,3361834729041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16394728051397,16432646315694), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (127966368037336957/500000000000000000:ℚ) (1353783227254,1357799149777), powerIntervalFromScaled (61767406961854363/200000000000000000:ℚ) (1783549455883,1788109865156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47091039899/34263296000:ℚ) (19749384522417,19812289123550), powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102)⟩,⟨powerIntervalFromScaled (295699191588336957/500000000000000000:ℚ) (4626814246169,4632099386897), powerIntervalFromScaled (130000990841274363/200000000000000000:ℚ) (5314893278290,5319871754387)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (33/64:ℚ) (2407232436250,2423230279072)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18618886194418,18673045835605)⟩,⟨powerIntervalFromScaled (13563517036791551/31250000000000000:ℚ) (2938598081113,2943933627704), powerIntervalFromScaled (242765900007609753/500000000000000000:ℚ) (3464100049740,3469544115860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17005028425972,17047269484020)⟩,⟨powerIntervalFromScaled (8402626230672801/31250000000000000:ℚ) (1455481278968,1459642265179), powerIntervalFromScaled (161477082428359753/500000000000000000:ℚ) (1904440784701,1909124832529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20422764837607,20491024375580)⟩,⟨powerIntervalFromScaled (9492216851587963/15625000000000000:ℚ) (4812842566493,4818058868297), powerIntervalFromScaled (333664827006359753/500000000000000000:ℚ) (5524036123430,5528894405237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2407232436250,2423230279072), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18618886194418,18673045835605), powerIntervalFromScaled (1017399767/755808000:ℚ) (18889980935573,18946208882752)⟩,⟨powerIntervalFromScaled (442906009070859007/1000000000000000000:ℚ) (3027168575883,3032531545410), powerIntervalFromScaled (396375754937379/800000000000000:ℚ) (3568631619008,3574082568333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17005028425972,17047269484020), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17314638026068,17359111718030)⟩,⟨powerIntervalFromScaled (281520232226259007/1000000000000000000:ℚ) (1556937263295,1561232456218), powerIntervalFromScaled (269407981759619/800000000000000:ℚ) (2025080011872,2029876089548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20422764837607,20491024375580), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20763968306322,20834981347351)⟩,⟨powerIntervalFromScaled (623293873389759007/1000000000000000000:ℚ) (4997524607773,5002662033838), powerIntervalFromScaled (547477552105299/800000000000000:ℚ) (5731953414586,5736680583695)⟩⟩])

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (69/128:ℚ) (2648647177124,2665064468268)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18889980935573,18946208882752), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19026311380483,19083586394441)⟩,⟨powerIntervalFromScaled (115192859633796477/250000000000000000:ℚ) (3208010702228,3213417856105), powerIntervalFromScaled (245606352862679293/500000000000000000:ℚ) (3523733423406,3529181979865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17314638026068,17359111718030), powerIntervalFromScaled (266813542027/205579776000:ℚ) (17470559220345,17516167175038)⟩,⟨powerIntervalFromScaled (75809286896171477/250000000000000000:ℚ) (1736299527497,1740808354147), powerIntervalFromScaled (167235391892529293/500000000000000000:ℚ) (2004913586361,2009691696230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20763968306322,20834981347351), powerIntervalFromScaled (19356933189/13705318400:ℚ) (20935699800246,21008108729630)⟩,⟨powerIntervalFromScaled (162042543902521477/250000000000000000:ℚ) (5292894895214,5297885313761), powerIntervalFromScaled (341832469622129293/500000000000000000:ℚ) (5723573762564,5728306434559)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2648647177124,2665064468268), powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595)⟩ ![
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19026311380483,19083586394441), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19163164202777,19221494921920)⟩,⟨powerIntervalFromScaled (93001287940580089/200000000000000000:ℚ) (3251366759498,3256782228664), powerIntervalFromScaled (123943549668725911/250000000000000000:ℚ) (3571850146935,3577301235524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (266813542027/205579776000:ℚ) (17470559220345,17516167175038), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17627225260256,17673979493211)⟩,⟨powerIntervalFromScaled (61886244737820089/200000000000000000:ℚ) (1788586680202,1793152478234), powerIntervalFromScaled (85255663951000911/250000000000000000:ℚ) (2062802456211,2067631346617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19356933189/13705318400:ℚ) (20935699800246,21008108729630), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21108185009032,21182002633206)⟩,⟨powerIntervalFromScaled (131189056335840089/200000000000000000:ℚ) (5386314781777,5391253558271), powerIntervalFromScaled (172956242450875911/250000000000000000:ℚ) (5824090533168,5828756006077)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595), powerIntervalFromScaled (71/128:ℚ) (2816462771334,2833110614453)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19163164202777,19221494921920), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19300539647444,19359934732019)⟩,⟨powerIntervalFromScaled (469139369396449643/1000000000000000000:ℚ) (3293856139748,3299278926861), powerIntervalFromScaled (125058426472364297/250000000000000000:ℚ) (3619091505597,3624544146017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17627225260256,17673979493211), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17784636580946,17832549146309)⟩,⟨powerIntervalFromScaled (315545475144349643/1000000000000000000:ℚ) (1840681973545,1845302279369), powerIntervalFromScaled (86873786829614297/250000000000000000:ℚ) (2120502610857,2125379719194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21108185009032,21182002633206), powerIntervalFromScaled (97528261987/68526592000:ℚ) (21281424337369,21356663499047)⟩,⟨powerIntervalFromScaled (663641450021949643/1000000000000000000:ℚ) (5479297236976,5484182231180), powerIntervalFromScaled (174976645648064297/250000000000000000:ℚ) (5924188920388,5928784921798)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2816462771334,2833110614453), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19300539647444,19359934732019), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19438437958766,19498906090814)⟩,⟨powerIntervalFromScaled (473169945366476459/1000000000000000000:ℚ) (3335462077462,3340891243420), powerIntervalFromScaled (252295459410418077/500000000000000000:ℚ) (3665439704171,3670892979271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17784636580946,17832549146309), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418)⟩,⟨powerIntervalFromScaled (321579638716676459/1000000000000000000:ℚ) (1892559509637,1897231922498), powerIntervalFromScaled (176943985190618077/500000000000000000:ℚ) (2177987717203,2182910548835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528261987/68526592000:ℚ) (21281424337369,21356663499047), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21455418188615,21532091766693)⟩,⟨powerIntervalFromScaled (671258414358976459/1000000000000000000:ℚ) (5571820272052,5576649430917), powerIntervalFromScaled (353954743204368077/500000000000000000:ℚ) (6023846112804,6028370461751)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (73/128:ℚ) (2989803971958,3006641070594)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19438437958766,19498906090814), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19576859380329,19638409263626)⟩,⟨powerIntervalFromScaled (238548944493392607/500000000000000000:ℚ) (3376168249828,3381602912495), powerIntervalFromScaled (508845532891396429/1000000000000000000:ℚ) (3710877385530,3716330440056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18101696797494,18151962343965)⟩,⟨powerIntervalFromScaled (163766727355542607/500000000000000000:ℚ) (1944194105603,1948916287449), powerIntervalFromScaled (360200840925296429/1000000000000000000:ℚ) (2235232122450,2240198250512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21455418188615,21532091766693), powerIntervalFromScaled (98271858029/68526592000:ℚ) (21630166964808,21708287874259)⟩,⟨powerIntervalFromScaled (339397955985842607/500000000000000000:ℚ) (5663862278009,5668633634963), powerIntervalFromScaled (715833393954696429/1000000000000000000:ℚ) (6123039675093,6127490281372)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2989803971958,3006641070594), powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19576859380329,19638409263626), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19715804155022,19778444515027)⟩,⟨powerIntervalFromScaled (384738340127941/800000000000000:ℚ) (3415958769851,3421398102769), powerIntervalFromScaled (256498623694484149/500000000000000000:ℚ) (3755387623898,3760839663223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18101696797494,18151962343965), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18261346555918,18312806827728)⟩,⟨powerIntervalFromScaled (266725333501141/800000000000000:ℚ) (1995561262046,2000330937324), powerIntervalFromScaled (183216739329534149/500000000000000000:ℚ) (2292210825569,2297217890706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (21630166964808,21708287874259), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21805671066676,21885252258449)⟩,⟨powerIntervalFromScaled (549002946886261/800000000000000:ℚ) (5755402016546,5760113690757), powerIntervalFromScaled (361839010865584149/500000000000000000:ℚ) (6221747539232,6226122402694)⟩⟩])

private theorem secondRRLLRLLChecked : secondRRLLRLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750), powerIntervalFromScaled (149/256:ℚ) (3123449953166,3140400867346)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19715804155022,19778444515027), powerIntervalFromScaled (141393692131/102789888000:ℚ) (19785472875506,19848661752674)⟩,⟨powerIntervalFromScaled (244875275046229463/500000000000000000:ℚ) (3508353979747,3513801522234), powerIntervalFromScaled (127502682437529393/250000000000000000:ℚ) (3723352312670,3728805162019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18261346555918,18312806827728), powerIntervalFromScaled (545896418747/411159552000:ℚ) (18341451535604,18393513745486)⟩,⟨powerIntervalFromScaled (172152395091029463/500000000000000000:ℚ) (2091998262804,2096851846004), powerIntervalFromScaled (91123982257829393/250000000000000000:ℚ) (2274448871144,2279443402687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21805671066676,21885252258449), powerIntervalFromScaled (197659110121/137053184000:ℚ) (21893706489608,21974022690364)⟩,⟨powerIntervalFromScaled (349368620628929463/500000000000000000:ℚ) (5909671936786,5914278169671), powerIntervalFromScaled (180636705879779393/250000000000000000:ℚ) (6207482830707,6211868784252)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (149/256:ℚ) (3123449953166,3140400867346), powerIntervalFromScaled (75/128:ℚ) (3168693854405,3185677209834)⟩ ![
    ⟨⟨powerIntervalFromScaled (141393692131/102789888000:ℚ) (19785472875506,19848661752674), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19855272525044,19919012108848)⟩,⟨powerIntervalFromScaled (245805827137414827/500000000000000000:ℚ) (3527933416835,3533382232898), powerIntervalFromScaled (255991441558111673/500000000000000000:ℚ) (3744497099377,3749949459661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (545896418747/411159552000:ℚ) (18341451535604,18393513745486), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18421743320280,18474410524850)⟩,⟨powerIntervalFromScaled (173604760142314827/500000000000000000:ℚ) (2117945663263,2122820684613), powerIntervalFromScaled (183761362358211673/500000000000000000:ℚ) (2302215492831,2307229527767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197659110121/137053184000:ℚ) (21893706489608,21974022690364), powerIntervalFromScaled (99015454071/68526592000:ℚ) (21981930893642,22062985354565)⟩,⟨powerIntervalFromScaled (351217507842514827/500000000000000000:ℚ) (5955617325217,5960190995866), powerIntervalFromScaled (363190103843961673/500000000000000000:ℚ) (6255864990557,6260213133313)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3168693854405,3185677209834), powerIntervalFromScaled (151/256:ℚ) (3214285959727,3231298964528)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19855272525044,19919012108848), powerIntervalFromScaled (141859434257/102789888000:ℚ) (19925203133803,19989495616410)⟩,⟨powerIntervalFromScaled (30840431223346373/62500000000000000:ℚ) (3547274758274,3552724674377), powerIntervalFromScaled (102785824874720511/200000000000000000:ℚ) (3765401412590,3770853115509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18421743320280,18474410524850), powerIntervalFromScaled (548127206873/411159552000:ℚ) (18502221963337,18555497223958)⟩,⟨powerIntervalFromScaled (21880873693571373/62500000000000000:ℚ) (2143812559673,2148708483573), powerIntervalFromScaled (74105857025680511/200000000000000000:ℚ) (2329902479020,2334935467125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (21981930893642,22062985354565), powerIntervalFromScaled (198402706163/137053184000:ℚ) (22070344328505,22152140305245)⟩,⟨powerIntervalFromScaled (44132046027083873/62500000000000000:ℚ) (6001425786822,6005966469951), powerIntervalFromScaled (146038718651420511/200000000000000000:ℚ) (6304113271366,6308423156421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (151/256:ℚ) (3214285959727,3231298964528), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (141859434257/102789888000:ℚ) (19925203133803,19989495616410), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19995264731908,20060112308179)⟩,⟨powerIntervalFromScaled (7738378949276109/15625000000000000:ℚ) (3566376162478,3571827011648), powerIntervalFromScaled (515849417425445937/1000000000000000000:ℚ) (3786063308282,3791514192534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548127206873/411159552000:ℚ) (18502221963337,18555497223958), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850)⟩,⟨powerIntervalFromScaled (689371358802873/1953125000000000:ℚ) (2169596124063,2174512422711), powerIntervalFromScaled (373515576692545937/1000000000000000000:ℚ) (2357506932884,2362558332138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198402706163/137053184000:ℚ) (22070344328505,22152140305245), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22158946843842,22241487596515)⟩,⟨powerIntervalFromScaled (346567564562437/488281250000000:ℚ) (6047094791051,6051602071885), powerIntervalFromScaled (733986946259045937/1000000000000000000:ℚ) (6352225055154,6356496246507)⟩⟩]))

private theorem secondRRLLRLRChecked : secondRRLLRLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split secondRRLLRLL secondRRLLRLR

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLRLLChecked secondRRLLRLRChecked

private def secondRRLLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (153/256:ℚ) (3306516169564,3323579994578)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19995264731908,20060112308179), powerIntervalFromScaled (2790689733/2015488000:ℚ) (20065457349442,20130862216927)⟩,⟨powerIntervalFromScaled (248519840391116759/500000000000000000:ℚ) (3585235813605,3590687435344), powerIntervalFromScaled (103548745278592601/200000000000000000:ℚ) (3806480868114,3811930779309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850), powerIntervalFromScaled (550357994999/411159552000:ℚ) (18663740037682,18718240613463)⟩,⟨powerIntervalFromScaled (177900979699216759/500000000000000000:ℚ) (2195293564634,2200229717997), powerIntervalFromScaled (75296313209312601/200000000000000000:ℚ) (2385025993077,2390095269634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22158946843842,22241487596515), powerIntervalFromScaled (2342897673/1612390400:ℚ) (22247738489219,22331027282397)⟩,⟨powerIntervalFromScaled (356703945987816759/500000000000000000:ℚ) (6092621828572,6097095302801), powerIntervalFromScaled (147552046587992601/200000000000000000:ℚ) (6400197745116,6404429817627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (153/256:ℚ) (3306516169564,3323579994578), powerIntervalFromScaled (77/128:ℚ) (3353154962703,3370239907412)⟩ ![
    ⟨⟨powerIntervalFromScaled (2790689733/2015488000:ℚ) (20065457349442,20130862216927), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20135781016445,20201745375379)⟩,⟨powerIntervalFromScaled (124699287706314043/250000000000000000:ℚ) (3603851921388,3609304161589), powerIntervalFromScaled (129903003903084321/250000000000000000:ℚ) (3826652199273,3832100989846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550357994999/411159552000:ℚ) (18663740037682,18718240613463), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18744779575282,18799897419637)⟩,⟨powerIntervalFromScaled (89656354912314043/250000000000000000:ℚ) (2220902125076,2225857620863), powerIntervalFromScaled (94856805009534321/250000000000000000:ℚ) (2412456833091,2417543461250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2342897673/1612390400:ℚ) (22247738489219,22331027282397), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22336719314122,22420759416827)⟩,⟨powerIntervalFromScaled (179256316200739043/250000000000000000:ℚ) (6138004411048,6142443684776), powerIntervalFromScaled (185378354939284321/250000000000000000:ℚ) (6448028765399,6452221304743)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3353154962703,3370239907412), powerIntervalFromScaled (155/256:ℚ) (3400143337218,3417246507452)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20135781016445,20201745375379), powerIntervalFromScaled (142790918509/102789888000:ℚ) (20206235762915,20272761816216)⟩,⟨powerIntervalFromScaled (125132157561411353/250000000000000000:ℚ) (3622222720977,3627675431843), powerIntervalFromScaled (521454249632545393/1000000000000000000:ℚ) (3846575434314,3852022963448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18744779575282,18799897419637), powerIntervalFromScaled (4420710265/3289276416:ℚ) (18826006183887,18881744377109)⟩,⟨powerIntervalFromScaled (90357121532336353/250000000000000000:ℚ) (2246419083919,2251393417552), powerIntervalFromScaled (382352505721845393/1000000000000000000:ℚ) (2439796660627,2444900122801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22336719314122,22420759416827), powerIntervalFromScaled (199889898247/137053184000:ℚ) (22425889367959,22510684053658)⟩,⟨powerIntervalFromScaled (180155615003336353/250000000000000000:ℚ) (6183240070922,6187644760617), powerIntervalFromScaled (745246473376745393/1000000000000000000:ℚ) (6495715560894,6499868163514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (155/256:ℚ) (3400143337218,3417246507452), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (142790918509/102789888000:ℚ) (20206235762915,20272761816216), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20276821618809,20343911572073)⟩,⟨powerIntervalFromScaled (100446817320048569/200000000000000000:ℚ) (3640346472791,3645799512747), powerIntervalFromScaled (261635196606281679/500000000000000000:ℚ) (3866248731017,3871694864552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4420710265/3289276416:ℚ) (18826006183887,18881744377109), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18907419916422,18963781543520)⟩,⟨powerIntervalFromScaled (72842225739488569/200000000000000000:ℚ) (2271841753899,2276834428482), powerIntervalFromScaled (192628695178631679/500000000000000000:ℚ) (2467042716994,2472162503683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (199889898247/137053184000:ℚ) (22425889367959,22510684053658), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22515248700058,22600801246654)⟩,⟨powerIntervalFromScaled (144839889420928569/200000000000000000:ℚ) (6228326361191,6232696093639), powerIntervalFromScaled (374479680335331679/500000000000000000:ℚ) (6543255597012,6547367870072)⟩⟩]))

private theorem secondRRLLRRLChecked : secondRRLLRRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (157/256:ℚ) (3495170186792,3512301024596)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20276821618809,20343911572073), powerIntervalFromScaled (28651332127/20557977600:ℚ) (20347538614039,20415194675540)⟩,⟨powerIntervalFromScaled (125978371909558419/250000000000000000:ℚ) (3658221462372,3663674695978), powerIntervalFromScaled (262530205659267309/500000000000000000:ℚ) (3885670272233,3891114882586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18907419916422,18963781543520), powerIntervalFromScaled (554819571251/411159552000:ℚ) (18989020825721,19046008976411)⟩,⟨powerIntervalFromScaled (91743329349883419/250000000000000000:ℚ) (2297167481354,2302178007642), powerIntervalFromScaled (194070920702817309/500000000000000000:ℚ) (2494192276524,2499327886280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22515248700058,22600801246654), powerIntervalFromScaled (200633494289/137053184000:ℚ) (22604797359668,22691111049499)⟩,⟨powerIntervalFromScaled (181939048940783419/250000000000000000:ℚ) (6273260855209,6277595267462), powerIntervalFromScaled (376326024357217309/500000000000000000:ℚ) (6590646359488,6594717920823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (157/256:ℚ) (3495170186792,3512301024596), powerIntervalFromScaled (79/128:ℚ) (3543209335436,3560349565095)⟩ ![
    ⟨⟨powerIntervalFromScaled (28651332127/20557977600:ℚ) (20347538614039,20415194675540), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20418386778477,20486611159162)⟩,⟨powerIntervalFromScaled (101113360259540389/200000000000000000:ℚ) (3675846000233,3681299298104), powerIntervalFromScaled (65853033640231619/125000000000000000:ℚ) (3904838265754,3910281231829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (554819571251/411159552000:ℚ) (18989020825721,19046008976411), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19070808964526,19128426733224)⟩,⟨powerIntervalFromScaled (73943004493180389/200000000000000000:ℚ) (2322393645637,2327421541999), powerIntervalFromScaled (48875728316006619/125000000000000000:ℚ) (2521242646018,2526393585411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (200633494289/137053184000:ℚ) (22604797359668,22691111049499), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22694535395959,22781613515787)⟩,⟨powerIntervalFromScaled (146258535172120389/200000000000000000:ℚ) (6318041146470,6322339885798), powerIntervalFromScaled (94540563098044119/125000000000000000:ℚ) (6637885354176,6641915832246)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3543209335436,3560349565095), powerIntervalFromScaled (159/256:ℚ) (3591599412671,3608746039632)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20418386778477,20486611159162), powerIntervalFromScaled (47907467587/34263296000:ℚ) (20489366141955,20558161055439)⟩,⟨powerIntervalFromScaled (31699624731527437/62500000000000000:ℚ) (3693218421735,3698671660448), powerIntervalFromScaled (132140482999029429/250000000000000000:ℚ) (3923750944165,3929192151272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19070808964526,19128426733224), powerIntervalFromScaled (557050359377/411159552000:ℚ) (19152784385486,19211034871303)⟩,⟨powerIntervalFromScaled (23277263394333687/62500000000000000:ℚ) (2347517658548,2352562450939), powerIntervalFromScaled (98462328395629429/250000000000000000:ℚ) (2548191164191,2553356947778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22694535395959,22781613515787), powerIntervalFromScaled (201377090331/137053184000:ℚ) (22784462858023,22872308699031)⟩,⟨powerIntervalFromScaled (45925553590789937/62500000000000000:ℚ) (6362664848417,6366927572256), powerIntervalFromScaled (189994174088829429/250000000000000000:ℚ) (6684970106852,6688959140691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (159/256:ℚ) (3591599412671,3608746039632), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (47907467587/34263296000:ℚ) (20489366141955,20558161055439), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20560476734261,20629844396827)⟩,⟨powerIntervalFromScaled (508795039169688077/1000000000000000000:ℚ) (3710337086950,3715790148961), powerIntervalFromScaled (530273365515204001/1000000000000000000:ℚ) (3942406564725,3947845904488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (557050359377/411159552000:ℚ) (19152784385486,19211034871303), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894)⟩,⟨powerIntervalFromScaled (375136863522788077/1000000000000000000:ℚ) (2372536963788,2377598185711), powerIntervalFromScaled (396672270621904001/1000000000000000000:ℚ) (2575035201160,2580215351446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201377090331/137053184000:ℚ) (22784462858023,22872308699031), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22874579794876,22963196652659)⟩,⟨powerIntervalFromScaled (738304710776488077/1000000000000000000:ℚ) (6407129594246,6411355970151), powerIntervalFromScaled (763608591098404001/1000000000000000000:ℚ) (6731898163025,6735845402192)⟩⟩]))

private theorem secondRRLLRRRChecked : secondRRLLRRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split secondRRLLRRL secondRRLLRRR

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLLRRLChecked secondRRLLRRRChecked

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (161/256:ℚ) (3689433680221,3706584019006)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20560476734261,20629844396827), powerIntervalFromScaled (144188144887/102789888000:ℚ) (20631718585142,20701661215736)⟩,⟨powerIntervalFromScaled (255184950093406193/500000000000000000:ℚ) (3727200380525,3732653154080), powerIntervalFromScaled (531958535450356177/1000000000000000000:ℚ) (3960803409225,3966240779501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894), powerIntervalFromScaled (559281147503/411159552000:ℚ) (19317297284025,19376822520149)⟩,⟨powerIntervalFromScaled (188908470438506193/500000000000000000:ℚ) (2397449036435,2402526228902), powerIntervalFromScaled (399474665891656177/1000000000000000000:ℚ) (2601772157931,2606966205335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22874579794876,22963196652659), powerIntervalFromScaled (202120686373/137053184000:ℚ) (22964886255452,23054277430016)⟩,⟨powerIntervalFromScaled (370890103124156193/500000000000000000:ℚ) (6451433036710,6455622742301), powerIntervalFromScaled (767220156878356177/1000000000000000000:ℚ) (6778667087743,6782572192276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (161/256:ℚ) (3689433680221,3706584019006), powerIntervalFromScaled (81/128:ℚ) (3738878529780,3756026133811)⟩ ![
    ⟨⟨powerIntervalFromScaled (144188144887/102789888000:ℚ) (20631718585142,20701661215736), powerIntervalFromScaled (962806773/685265920:ℚ) (20703091724303,20773611544532)⟩,⟨powerIntervalFromScaled (511918547430467341/1000000000000000000:ℚ) (3743806711567,3749259090617), powerIntervalFromScaled (533617407768358051/1000000000000000000:ℚ) (3978939783880,3984375088667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559281147503/411159552000:ℚ) (19317297284025,19376822520149), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19399834866452,19460002145117)⟩,⟨powerIntervalFromScaled (380476417318767341/1000000000000000000:ℚ) (2422251382428,2427344093929), powerIntervalFromScaled (402256467826858051/1000000000000000000:ℚ) (2628399465907,2633606948725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (202120686373/137053184000:ℚ) (22964886255452,23054277430016), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23055382288611,23145551084363)⟩,⟨powerIntervalFromScaled (745235314461467341/1000000000000000000:ℚ) (6495572847937,6499725570851), powerIntervalFromScaled (770811361751458051/1000000000000000000:ℚ) (6825274465417,6829137105781)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3738878529780,3756026133811), powerIntervalFromScaled (163/256:ℚ) (3788675626458,3805817402627)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20703091724303,20773611544532), powerIntervalFromScaled (144653887013/102789888000:ℚ) (20774596181410,20845695415536)⟩,⟨powerIntervalFromScaled (513440949753455837/1000000000000000000:ℚ) (3760154513516,3765606397627), powerIntervalFromScaled (26762497431441959/50000000000000000:ℚ) (3996814019196,4002247168551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19399834866452,19460002145117), powerIntervalFromScaled (561511935629/411159552000:ℚ) (19482559940733,19543372379756)⟩,⟨powerIntervalFromScaled (383115263968355837/1000000000000000000:ℚ) (2446941538079,2452049324537), powerIntervalFromScaled (20250882252541959/50000000000000000:ℚ) (2654914586421,2660135050785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23055382288611,23145551084363), powerIntervalFromScaled (40572856483/27410636800:ℚ) (23146067943134,23237017668876)⟩,⟨powerIntervalFromScaled (748670006184255837/1000000000000000000:ℚ) (6539546719244,6543662157084), powerIntervalFromScaled (38719108698141959/50000000000000000:ℚ) (6871717899633,6875537756670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (163/256:ℚ) (3788675626458,3805817402627), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (144653887013/102789888000:ℚ) (20774596181410,20845695415536), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20846231986086,20917912861026)⟩,⟨powerIntervalFromScaled (102987415237112449/200000000000000000:ℚ) (3776242244039,3781693538305), powerIntervalFromScaled (268428062191278899/500000000000000000:ℚ) (4014424469870,4019855379815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561511935629/411159552000:ℚ) (19482559940733,19543372379756), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19565472559070,19626933280925)⟩,⟨powerIntervalFromScaled (77146690423572449/200000000000000000:ℚ) (2471517069593,2476639494332), powerIntervalFromScaled (203879083186228899/500000000000000000:ℚ) (2681315010272,2686548010116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40572856483/27410636800:ℚ) (23146067943134,23237017668876), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23236943267728,23328677236651)⟩,⟨powerIntervalFromScaled (150416850471592449/200000000000000000:ℚ) (6583352360966,6587430221246), powerIntervalFromScaled (388966280972528899/500000000000000000:ℚ) (6917995012989,6921771777868)⟩⟩]))

private theorem secondRRLRLLLChecked : secondRRLRLLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (165/256:ℚ) (3889327860701,3906448604474)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20846231986086,20917912861026), powerIntervalFromScaled (48373209713/34263296000:ℚ) (20917999167914,20990263913235)⟩,⟨powerIntervalFromScaled (258203447965335747/500000000000000000:ℚ) (3792068384907,3797518999860), powerIntervalFromScaled (538435901568381591/1000000000000000000:ℚ) (4031769514660,4037198107099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19565472559070,19626933280925), powerIntervalFromScaled (112748544751/82231910400:ℚ) (19648572773572,19710684905386)⟩,⟨powerIntervalFromScaled (194165476614535747/500000000000000000:ℚ) (2495975572612,2501112206311), powerIntervalFromScaled (410478000783481591/1000000000000000000:ℚ) (2707598257281,2712843354294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23236943267728,23328677236651), powerIntervalFromScaled (203607878457/137053184000:ℚ) (23328008311018,23420529840700)⟩,⟨powerIntervalFromScaled (377739012047435747/500000000000000000:ℚ) (6626987502274,6631027502373), powerIntervalFromScaled (781462494314881591/1000000000000000000:ℚ) (6964103446907,6967836821075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (165/256:ℚ) (3889327860701,3906448604474), powerIntervalFromScaled (83/128:ℚ) (3940183643816,3957289134655)⟩ ![
    ⟨⟨powerIntervalFromScaled (48373209713/34263296000:ℚ) (20917999167914,20990263913235), powerIntervalFromScaled (72676250101/51394944000:ℚ) (20989897756434,21062748604352)⟩,⟨powerIntervalFromScaled (103570075673098061/200000000000000000:ℚ) (3807631441898,3813081293422), powerIntervalFromScaled (539989246911808931/1000000000000000000:ℚ) (4048847556297,4054273758924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112748544751/82231910400:ℚ) (19648572773572,19710684905386), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19731860636262,19794627309809)⟩,⟨powerIntervalFromScaled (78181547786258061/200000000000000000:ℚ) (2520314671763,2525465092418), powerIntervalFromScaled (413177117457508931/1000000000000000000:ℚ) (2733761875867,2739018639459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203607878457/137053184000:ℚ) (23328008311018,23420529840700), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23419263121557,23512575533952)⟩,⟨powerIntervalFromScaled (151770258535178061/200000000000000000:ℚ) (6670449891009,6674451758115), powerIntervalFromScaled (784971939871808931/1000000000000000000:ℚ) (7010040861479,7013730556610)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3940183643816,3957289134655), powerIntervalFromScaled (167/256:ℚ) (3991392965191,4008480013184)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (20989897756434,21062748604352), powerIntervalFromScaled (29117074253/20557977600:ℚ) (21061927781149,21135366966523)⟩,⟨powerIntervalFromScaled (8113554578697711/15625000000000000:ℚ) (3822929944682,3828378953920), powerIntervalFromScaled (67689515915351687/125000000000000000:ℚ) (4065657021371,4071080767582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19731860636262,19794627309809), powerIntervalFromScaled (565973511881/411159552000:ℚ) (19815336199074,19878760550765)⟩,⟨powerIntervalFromScaled (6147871578428961/15625000000000000:ℚ) (2544532020229,2549695813113), powerIntervalFromScaled (51981935718376687/125000000000000000:ℚ) (2759803442628,2765071449886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23419263121557,23512575533952), powerIntervalFromScaled (204351474499/137053184000:ℚ) (23510707747821,23604814369256)⟩,⟨powerIntervalFromScaled (23818875923404797/31250000000000000:ℚ) (6713737293511,6717700764571), powerIntervalFromScaled (98557608449514187/125000000000000000:ℚ) (7055804935301,7059450673244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (167/256:ℚ) (3991392965191,4008480013184), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (29117074253/20557977600:ℚ) (21061927781149,21135366966523), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21134089271518,21208119031848)⟩,⟨powerIntervalFromScaled (260329104829985397/500000000000000000:ℚ) (3837962446734,3843410540001), powerIntervalFromScaled (543016509893176121/1000000000000000000:ℚ) (4082196360230,4087617589035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (565973511881/411159552000:ℚ) (19815336199074,19878760550765), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733)⟩,⟨powerIntervalFromScaled (197999525726235397/500000000000000000:ℚ) (2568625299336,2573802056954), powerIntervalFromScaled (418513075181676121/1000000000000000000:ℚ) (2785720561941,2790999397585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (204351474499/137053184000:ℚ) (23510707747821,23604814369256), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23602342238209,23697246399376)⟩,⟨powerIntervalFromScaled (382768103163585397/500000000000000000:ℚ) (6756847494465,6760772316135), powerIntervalFromScaled (791929246645976121/1000000000000000000:ℚ) (7101393365305,7104994878034)⟩⟩]))

private theorem secondRRLRLLRChecked : secondRRLRLLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLRLL : SmallRowFastTree := .split secondRRLRLLL secondRRLRLLR

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLLChecked secondRRLRLLRChecked

private def secondRRLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (169/256:ℚ) (4094873495701,4111913992624)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21134089271518,21208119031848), powerIntervalFromScaled (146051113391/102789888000:ℚ) (21206382256961,21281004832387)⟩,⟨powerIntervalFromScaled (32626406132349009/62500000000000000:ℚ) (3852727525229,3858174633921), powerIntervalFromScaled (136122590473763739/250000000000000000:ℚ) (4098464046892,4103882702822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733), powerIntervalFromScaled (568204300007/411159552000:ℚ) (19982850632360,20047599768095)⟩,⟨powerIntervalFromScaled (24907095146949009/62500000000000000:ℚ) (2592592218145,2597781540191), powerIntervalFromScaled (105287463866463739/250000000000000000:ℚ) (2811510865566,2816800121909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23602342238209,23697246399376), powerIntervalFromScaled (205095070541/137053184000:ℚ) (23694166641044,23789871676997)⟩,⟨powerIntervalFromScaled (48052987174167759/62500000000000000:ℚ) (6799778296736,6803664225323), powerIntervalFromScaled (198844261589013739/250000000000000000:ℚ) (7146803866609,7150360896173)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (169/256:ℚ) (4094873495701,4111913992624), powerIntervalFromScaled (85/128:ℚ) (4147145337299,4164157678438)⟩ ![
    ⟨⟨powerIntervalFromScaled (146051113391/102789888000:ℚ) (21206382256961,21281004832387), powerIntervalFromScaled (4302470131/3023232000:ℚ) (21278806766858,21354024400154)⟩,⟨powerIntervalFromScaled (261680164228162589/500000000000000000:ℚ) (3867223780951,3872669841455), powerIntervalFromScaled (545937650778693931/1000000000000000000:ℚ) (4114458578945,4119874611966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (568204300007/411159552000:ℚ) (19982850632360,20047599768095), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20066889606262,20132305857141)⟩,⟨powerIntervalFromScaled (200503582998112589/500000000000000000:ℚ) (2616430513059,2621632006375), powerIntervalFromScaled (423765796477393931/1000000000000000000:ℚ) (2837172012281,2842471289182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (205095070541/137053184000:ℚ) (23694166641044,23789871676997), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23786181004575,23882690254722)⟩,⟨powerIntervalFromScaled (386069383432312589/500000000000000000:ℚ) (6842527521209,6846374322624), powerIntervalFromScaled (798804236235493931/1000000000000000000:ℚ) (7192034172365,7195546470833)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4147145337299,4164157678438), powerIntervalFromScaled (171/256:ℚ) (4199771982117,4216752882436)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (21278806766858,21354024400154), powerIntervalFromScaled (48838951839/34263296000:ℚ) (21351362830548,21427177767119)⟩,⟨powerIntervalFromScaled (131167917721593679/250000000000000000:ℚ) (3881449838208,3886894791811), powerIntervalFromScaled (547358344170029069/1000000000000000000:ℚ) (4130178477459,4135591842878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20066889606262,20132305857141), powerIntervalFromScaled (570435088133/411159552000:ℚ) (20151116487144,20217203008067)⟩,⟨powerIntervalFromScaled (100869988706693679/250000000000000000:ℚ) (2640137947451,2645351225980), powerIntervalFromScaled (426360868264829069/1000000000000000000:ℚ) (2862701687501,2868010592325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23786181004575,23882690254722), powerIntervalFromScaled (205838666583/137053184000:ℚ) (23878385376975,23975702185073)⟩,⟨powerIntervalFromScaled (193852273664518679/250000000000000000:ℚ) (6885093006649,6888900456351), powerIntervalFromScaled (802210785965429069/1000000000000000000:ℚ) (7237082033601,7240549363014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (171/256:ℚ) (4199771982117,4216752882436), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (48838951839/34263296000:ℚ) (21351362830548,21427177767119), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21424050477329,21500464965211)⟩,⟨powerIntervalFromScaled (513629390408869/976562500000000:ℚ) (3895404344742,3900848137541), powerIntervalFromScaled (548752409869748027/1000000000000000000:ℚ) (4145622286909,4151032945283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (570435088133/411159552000:ℚ) (20151116487144,20217203008067), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973)⟩,⟨powerIntervalFromScaled (3171342667486577/7812500000000000:ℚ) (2663712311289,2668936996032), powerIntervalFromScaled (428935041045948027/1000000000000000000:ℚ) (2888097602937,2893415750506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (205838666583/137053184000:ℚ) (23878385376975,23975702185073), powerIntervalFromScaled (51552616151/34263296000:ℚ) (23970779806343,24068907520492)⟩,⟨powerIntervalFromScaled (24333085950668183/31250000000000000:ℚ) (6927472609541,6931240492486), powerIntervalFromScaled (805596665397848027/1000000000000000000:ℚ) (7281945219087,7285367351403)⟩⟩]))

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (173/256:ℚ) (4306090929000,4322998998568)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21424050477329,21500464965211), powerIntervalFromScaled (146982597643/102789888000:ℚ) (21496869736461,21573886026314)⟩,⟨powerIntervalFromScaled (65901846707923151/125000000000000000:ℚ) (3909085971647,3914528554456), powerIntervalFromScaled (550119815850296409/1000000000000000000:ℚ) (4160788575078,4166196492128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973), powerIntervalFromScaled (572665876259/411159552000:ℚ) (20320134175746,20387570719869)⟩,⟨powerIntervalFromScaled (51045357322585651/125000000000000000:ℚ) (2687151420786,2692387139752), powerIntervalFromScaled (431488285205796409/1000000000000000000:ℚ) (2913357496246,2918684508793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (23970779806343,24068907520492), powerIntervalFromScaled (1652658101/1096425472:ℚ) (24063364340702,24162306313338)⟩,⟨powerIntervalFromScaled (97735963320598151/125000000000000000:ℚ) (6969664203949,6973392314535), powerIntervalFromScaled (808961844552696409/1000000000000000000:ℚ) (7326621515175,7329998232220)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (173/256:ℚ) (4306090929000,4322998998568), powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887)⟩ ![
    ⟨⟨powerIntervalFromScaled (146982597643/102789888000:ℚ) (21496869736461,21573886026314), powerIntervalFromScaled (24535911451/17131648000:ℚ) (21569820637163,21647440982270)⟩,⟨powerIntervalFromScaled (528446475228646897/1000000000000000000:ℚ) (3922493413297,3927934741557), powerIntervalFromScaled (551460530254599/1000000000000000:ℚ) (4175675932991,4181081079505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (572665876259/411159552000:ℚ) (20320134175746,20387570719869), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20404925086200,20473041392669)⟩,⟨powerIntervalFromScaled (410772919157146897/1000000000000000000:ℚ) (2710453118054,2715699506219), powerIntervalFromScaled (434020571294499/1000000000000000:ℚ) (2938479130695,2943814637823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1652658101/1096425472:ℚ) (24063364340702,24162306313338), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24156139028001,24255898615893)⟩,⟨powerIntervalFromScaled (785095935652746897/1000000000000000000:ℚ) (7011665681372,7015353823389), powerIntervalFromScaled (812306293616899/1000000000000000:ℚ) (7371108725674,7374439819086)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (24535911451/17131648000:ℚ) (21569820637163,21647440982270), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21716117479955,21794952705894)⟩,⟨powerIntervalFromScaled (65440221973158827/125000000000000000:ℚ) (3868974339104,3874420267577), powerIntervalFromScaled (280078402747877731/500000000000000000:ℚ) (4272649701036,4278034889560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20404925086200,20473041392669), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187)⟩,⟨powerIntervalFromScaled (50879027586121327/125000000000000000:ℚ) (2674313617735,2679543330860), powerIntervalFromScaled (222558600012527731/500000000000000000:ℚ) (3049369599718,3054738836731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24156139028001,24255898615893), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24342259052846,24443663958852)⟩,⟨powerIntervalFromScaled (97769201858633827/125000000000000000:ℚ) (6973142365500,6976867180465), powerIntervalFromScaled (412513965395777731/500000000000000000:ℚ) (7541110614764,7544263724152)⟩⟩])

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21716117479955,21794952705894), powerIntervalFromScaled (74073476479/51394944000:ℚ) (21862941238663,21943000389964)⟩,⟨powerIntervalFromScaled (65721542180242461/125000000000000000:ℚ) (3893403218684,3898847182501), powerIntervalFromScaled (112546258649692027/200000000000000000:ℚ) (4301494007884,4306872627682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20745970363590,20816837498008)⟩,⟨powerIntervalFromScaled (51458464875842461/125000000000000000:ℚ) (2719120796028,2724371076993), powerIntervalFromScaled (90023000810572027/200000000000000000:ℚ) (3099738951143,3105121522391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24342259052846,24443663958852), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24529140262995,24632203966020)⟩,⟨powerIntervalFromScaled (98548311841379961/125000000000000000:ℚ) (7054828401596,7058475082113), powerIntervalFromScaled (166330330170812027/200000000000000000:ℚ) (7630112097197,7633169756388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (74073476479/51394944000:ℚ) (21862941238663,21943000389964), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22010292145616,22091584287678)⟩,⟨powerIntervalFromScaled (527916005322188487/1000000000000000000:ℚ) (3916717296660,3922159173733), powerIntervalFromScaled (565198524461594797/1000000000000000000:ℚ) (4329194551648,4334566593536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20745970363590,20816837498008), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150)⟩,⟨powerIntervalFromScaled (416218917814888487/1000000000000000000:ℚ) (2763343118483,2768612625837), powerIntervalFromScaled (455028533408794797/1000000000000000000:ℚ) (3149514400370,3154908957178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24529140262995,24632203966020), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24716783039387,24821519052782)⟩,⟨powerIntervalFromScaled (794535907755388487/1000000000000000000:ℚ) (7135716844685,7139284774363), powerIntervalFromScaled (838192000971994797/1000000000000000000:ℚ) (7718318983217,7721280528683)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22010292145616,22091584287678), powerIntervalFromScaled (14907843721/10278988800:ℚ) (22158170432514,22240704651561)⟩,⟨powerIntervalFromScaled (529952552825512577/1000000000000000000:ℚ) (3938907374050,3944347074047), powerIntervalFromScaled (567558251473936551/1000000000000000000:ℚ) (4355741025794,4361106517495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21090028704035,21163697731178)⟩,⟨powerIntervalFromScaled (420685608031612577/1000000000000000000:ℚ) (2806964581102,2812252026040), powerIntervalFromScaled (459857559435636551/1000000000000000000:ℚ) (3198679158274,3204084409315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24716783039387,24821519052782), powerIntervalFromScaled (104964222407/68526592000:ℚ) (24905187761795,25011609633267)⟩,⟨powerIntervalFromScaled (800601642202612577/1000000000000000000:ℚ) (7215791719901,7219280354253), powerIntervalFromScaled (844648749644536551/1000000000000000000:ℚ) (7805714438390,7808579283185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (14907843721/10278988800:ℚ) (22158170432514,22240704651561), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22306576330436,22390361733466)⟩,⟨powerIntervalFromScaled (531881755665114197/1000000000000000000:ℚ) (3959964618486,3965402081317), powerIntervalFromScaled (142452557287912913/250000000000000000:ℚ) (4381123485997,4386482490639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21090028704035,21163697731178), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213)⟩,⟨powerIntervalFromScaled (425067582817214197/1000000000000000000:ℚ) (2849969560729,2855273706288), powerIntervalFromScaled (116150463981587913/250000000000000000:ℚ) (3247216807967,3252631518461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (24905187761795,25011609633267), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25094354808835,25202476120351)⟩,⟨powerIntervalFromScaled (806583488593214197/1000000000000000000:ℚ) (7295037316379,7298446181949), powerIntervalFromScaled (212755416960037913/250000000000000000:ℚ) (7892281891545,7895049524448)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22306576330436,22390361733466), powerIntervalFromScaled (25001653577/17131648000:ℚ) (22455510069838,22540555784577)⟩,⟨powerIntervalFromScaled (1042389437147309/1953125000000000:ℚ) (3979880562642,3985315756943), powerIntervalFromScaled (571954214835143001/1000000000000000000:ℚ) (4405332348466,4410684963069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21437103351542,21513625626942)⟩,⟨powerIntervalFromScaled (13417644922653819/31250000000000000:ℚ) (2892342806545,2897662466779), powerIntervalFromScaled (469261199071643001/1000000000000000000:ℚ) (3295111296762,3300534287651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25094354808835,25202476120351), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25284284557968,25394118925673)⟩,⟨powerIntervalFromScaled (25390038739353819/31250000000000000:ℚ) (7373438183481,7376766876962), powerIntervalFromScaled (857310528944743001/1000000000000000000:ℚ) (7978005031086,7980675015733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (25001653577/17131648000:ℚ) (22455510069838,22540555784577), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22604971880561,22691287055414)⟩,⟨powerIntervalFromScaled (267708620742772017/500000000000000000:ℚ) (3998647102871,4004080024473), powerIntervalFromScaled (573989968288127481/1000000000000000000:ℚ) (4428358388447,4433704742398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21437103351542,21513625626942), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630)⟩,⟨powerIntervalFromScaled (216788284827972017/500000000000000000:ℚ) (2934069432077,2939403471223), powerIntervalFromScaled (473835367409727481/1000000000000000000:ℚ) (3342346928590,3347777075703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25284284557968,25394118925673), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25474977385514,25586538459636)⟩,⟨powerIntervalFromScaled (409147345149272017/500000000000000000:ℚ) (7450979127191,7454227314537), powerIntervalFromScaled (863515108710327481/1000000000000000000:ℚ) (8062867801437,8065439775450)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22604971880561,22691287055414), powerIntervalFromScaled (75470702857/51394944000:ℚ) (22754961991834,22842555795838)⟩,⟨powerIntervalFromScaled (134255771758683131/250000000000000000:ℚ) (4016256498023,4021687168422), powerIntervalFromScaled (575917251648066521/1000000000000000000:ℚ) (4450192738904,4455532992429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21787197528823,21866624697129)⟩,⟨powerIntervalFromScaled (109425794703758131/250000000000000000:ℚ) (2975134907669,2980482239301), powerIntervalFromScaled (478324141777166521/1000000000000000000:ℚ) (3388908356841,3394344590046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25474977385514,25586538459636), powerIntervalFromScaled (106451414491/68526592000:ℚ) (25666433666654,25779735131419)⟩,⟨powerIntervalFromScaled (206005909382508131/250000000000000000:ℚ) (7527645206667,7530812622201), powerIntervalFromScaled (869635185206166521/1000000000000000000:ℚ) (8146854399645,8149328073753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (75470702857/51394944000:ℚ) (22754961991834,22842555795838), powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051)⟩,⟨powerIntervalFromScaled (107704142593673547/200000000000000000:ℚ) (4032701368451,4038129833250), powerIntervalFromScaled (288867914689288789/500000000000000000:ℚ) (4470826889374,4476161231992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21787197528823,21866624697129), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888)⟩,⟨powerIntervalFromScaled (88348853333453547/200000000000000000:ℚ) (3015525053384,3020884639544), powerIntervalFromScaled (241363652631138789/500000000000000000:ℚ) (3434780577610,3440221879954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (25666433666654,25779735131419), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25858653775441,25973709348983)⟩,⟨powerIntervalFromScaled (165933576090073547/200000000000000000:ℚ) (7603421730915,7606508176436), powerIntervalFromScaled (437835269385888789/500000000000000000:ℚ) (8229949272127,8232324429285)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051), powerIntervalFromScaled (38084658023/25697472000:ℚ) (23208104412108,23299589323404)⟩,⟨powerIntervalFromScaled (105217142925882991/200000000000000000:ℚ) (3896808675467,3902252347342), powerIntervalFromScaled (11894674648050657/20000000000000000:ℚ) (4665152333498,4670424179078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020)⟩,⟨powerIntervalFromScaled (86375089130002991/200000000000000000:ℚ) (2917193885335,2922522215809), powerIntervalFromScaled (10099274763282657/20000000000000000:ℚ) (3669414143917,3674867432872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25858653775441,25973709348983), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26245386966567,26363992047262)⟩,⟨powerIntervalFromScaled (164280605789222991/200000000000000000:ℚ) (7492544609897,7495749149893), powerIntervalFromScaled (18023480095766657/20000000000000000:ℚ) (8584029568826,8585971165564)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (38084658023/25697472000:ℚ) (23208104412108,23299589323404), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23512845036956,23606970241113)⟩,⟨powerIntervalFromScaled (528214223428816793/1000000000000000000:ℚ) (3919964164346,3925405734473), powerIntervalFromScaled (298966494346435851/500000000000000000:ℚ) (4702020636216,4707279256261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923)⟩,⟨powerIntervalFromScaled (439204523335516793/1000000000000000000:ℚ) (2990120395993,2995472368498), powerIntervalFromScaled (256747062486935851/500000000000000000:ℚ) (3760725927508,3766177792412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26245386966567,26363992047262), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26635179929007,26757389794118)⟩,⟨powerIntervalFromScaled (831942478874716793/1000000000000000000:ℚ) (7634027505589,7637080930268), powerIntervalFromScaled (456487471996685851/500000000000000000:ℚ) (8749468863295,8751200422386)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23512845036956,23606970241113), powerIntervalFromScaled (755890199/503872000:ℚ) (23819704314184,23916506978552)⟩,⟨powerIntervalFromScaled (264952788625100657/500000000000000000:ℚ) (3938395081822,3943834834172), powerIntervalFromScaled (600693843781158931/1000000000000000000:ℚ) (4733910993955,4739157828787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23036351985168,23126357116653)⟩,⟨powerIntervalFromScaled (223093755538950657/500000000000000000:ℚ) (3060134385572,3065506575227), powerIntervalFromScaled (521678857591258931/1000000000000000000:ℚ) (3849006757879,3854454122594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26635179929007,26757389794118), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27028035615271,27153905810214)⟩,⟨powerIntervalFromScaled (421069533227650657/500000000000000000:ℚ) (7771707343696,7774609989383), powerIntervalFromScaled (924433726947358931/1000000000000000000:ℚ) (8911070621392,8912592545987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (755890199/503872000:ℚ) (23819704314184,23916506978552), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24128684041734,24228201495941)⟩,⟨powerIntervalFromScaled (265579077705625307/500000000000000000:ℚ) (3952062333356,3957500655230), powerIntervalFromScaled (603014508733741759/1000000000000000000:ℚ) (4760769805533,4766006467713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23036351985168,23126357116653), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731)⟩,⟨powerIntervalFromScaled (226411461254825307/500000000000000000:ℚ) (3127139701951,3132529016413), powerIntervalFromScaled (529516292312741759/1000000000000000000:ℚ) (3934150550869,3939590733187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27028035615271,27153905810214), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27423956960488,27553543297475)⟩,⟨powerIntervalFromScaled (425995642759975307/500000000000000000:ℚ) (7905479460627,7908232149368), powerIntervalFromScaled (935548688887141759/1000000000000000000:ℚ) (9068720520980,9070033759079)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24128684041734,24228201495941), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24753011993096,24858071661368)⟩,⟨powerIntervalFromScaled (125307612561457193/250000000000000000:ℚ) (3629677419085,3635130281537), powerIntervalFromScaled (636494818870336307/1000000000000000000:ℚ) (5153594380606,5158657256472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069)⟩,⟨powerIntervalFromScaled (107092345805682193/250000000000000000:ℚ) (2882510892711,2887827035510), powerIntervalFromScaled (574309394040436307/1000000000000000000:ℚ) (4431974823910,4437320178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27423956960488,27553543297475), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28225008282702,28362195400890)⟩,⟨powerIntervalFromScaled (207689435530307193/250000000000000000:ℚ) (7618081438176,7621152089910), powerIntervalFromScaled (986907192822536307/1000000000000000000:ℚ) (9808479635042,9808760596765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24753011993096,24858071661368), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25385843090116,25496596220365)⟩,⟨powerIntervalFromScaled (62526765017098093/125000000000000000:ℚ) (3618883593968,3624336229569), powerIntervalFromScaled (319676228656392407/500000000000000000:ℚ) (5187579866403,5192625573103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284)⟩,⟨powerIntervalFromScaled (54821988817610593/125000000000000000:ℚ) (2983843055723,2989193097767), powerIntervalFromScaled (294426554052342407/500000000000000000:ℚ) (4597625511837,4602920459641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28225008282702,28362195400890), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29038357037296,29183371353794)⟩,⟨powerIntervalFromScaled (105926718637173093/125000000000000000:ℚ) (7843235860444,7846058743635), powerIntervalFromScaled (504014985327842407/500000000000000000:ℚ) (10117867794457,10118043674526)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25385843090116,25496596220365), powerIntervalFromScaled (4018049759/2569747200:ℚ) (26027191387691,26143790500505)⟩,⟨powerIntervalFromScaled (31088203966012179/62500000000000000:ℚ) (3589169265441,3594621029762), powerIntervalFromScaled (320211378426911971/500000000000000000:ℚ) (5200327085582,5205366267377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25646283851770,25759401831181)⟩,⟨powerIntervalFromScaled (27960175944693429/62500000000000000:ℚ) (3071969058740,3077344429751), powerIntervalFromScaled (300991944960711971/500000000000000000:ℚ) (4748835700671,4754076910612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29038357037296,29183371353794), powerIntervalFromScaled (28564793233/17131648000:ℚ) (29864026101448,30017096120392)⟩,⟨powerIntervalFromScaled (53916416135887179/62500000000000000:ℚ) (8051191522488,8053777060516), powerIntervalFromScaled (513876659421261971/500000000000000000:ℚ) (10409229963298,10409849313398)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (4018049759/2569747200:ℚ) (26027191387691,26143790500505), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26677070799672,26799669677325)⟩,⟨powerIntervalFromScaled (246405148644248461/500000000000000000:ℚ) (3540561899454,3546011451507), powerIntervalFromScaled (639692713094907253/1000000000000000000:ℚ) (5191631217105,5196674855066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25646283851770,25759401831181), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536)⟩,⟨powerIntervalFromScaled (227359771848198461/500000000000000000:ℚ) (3146376812160,3151770648072), powerIntervalFromScaled (613689841116007253/1000000000000000000:ℚ) (4884944692797,4890131427408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (29864026101448,30017096120392), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30702038094322,30863394386596)⟩,⟨powerIntervalFromScaled (438246884332098461/500000000000000000:ℚ) (8241304315408,8243665913390), powerIntervalFromScaled (1046065184022007253/1000000000000000000:ℚ) (10682080335637,10683125974216)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26677070799672,26799669677325), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (206163539983487231/500000000000000000:ℚ) (2725513480069,2730766605854), powerIntervalFromScaled (8805989146895387/12500000000000000:ℚ) (5981064354519,5985619764424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (193281484441437231/500000000000000000:ℚ) (2479319599225,2484446595575), powerIntervalFromScaled (8805989146895387/12500000000000000:ℚ) (5981064354519,5985619764424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30702038094322,30863394386596), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (407411904715987231/500000000000000000:ℚ) (7404652758523,7407949188164), powerIntervalFromScaled (14376321806141637/12500000000000000:ℚ) (12274050320811,12277781758755)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T12Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T12Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T12Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T12Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T12Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T12Pack4Fast.wy smallRowParametersB4T12Pack4Fast.wz smallRowParametersB4T12Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T13Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(6760792273129/8000000000000:ℚ),(6487488273129/8000000000000:ℚ),(-254819/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (441643947346759753/500000000000000000:ℚ) (8335207722669,8337456305353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121), powerIntervalFromScaled (51477517/151161600:ℚ) (986685253902,997371322088)⟩,⟨powerIntervalFromScaled (386051399363086957/500000000000000000:ℚ) (6842059839587,6845907071200), powerIntervalFromScaled (867175167797336511/1000000000000000000:ℚ) (8113061953664,8115575334018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1325341930900,1337858351186)⟩,⟨powerIntervalFromScaled (369027047908186957/500000000000000000:ℚ) (6403938671511,6408167671101), powerIntervalFromScaled (834131012846436511/1000000000000000000:ℚ) (7663512178416,7666533620108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758)⟩,⟨powerIntervalFromScaled (343189063379586957/500000000000000000:ℚ) (5756933443373,5761644100688), powerIntervalFromScaled (794173112495836511/1000000000000000000:ℚ) (7130936543961,7134509165490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (986685253902,997371322088), powerIntervalFromScaled (837540147/2141456000:ℚ) (1328732104743,1341264604142)⟩,⟨powerIntervalFromScaled (400653134604175717/500000000000000000:ℚ) (7225112064177,7228591383205), powerIntervalFromScaled (223034032402711227/250000000000000000:ℚ) (8458008228067,8460106657970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1325341930900,1337858351186), powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815)⟩,⟨powerIntervalFromScaled (383905336720525717/500000000000000000:ℚ) (6786323941310,6790222102122), powerIntervalFromScaled (214567615477761227/250000000000000000:ℚ) (7991115750083,7993770679632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758), powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526)⟩,⟨powerIntervalFromScaled (351532581484975717/500000000000000000:ℚ) (5963458291393,5968026352501), powerIntervalFromScaled (201699332831836227/250000000000000000:ℚ) (7297875336457,7301281321560)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1328732104743,1341264604142), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1520275952885,1533654163765)⟩,⟨powerIntervalFromScaled (52255626323386841/62500000000000000:ℚ) (7689935285565,7692927922618), powerIntervalFromScaled (11016081891869617/12500000000000000:ℚ) (8307511435076,8309793514528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1846135340299,1860699597793)⟩,⟨powerIntervalFromScaled (50211592360711841/62500000000000000:ℚ) (7252636794294,7256088499653), powerIntervalFromScaled (10599135715309617/12500000000000000:ℚ) (7850259446626,7853074445530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391)⟩,⟨powerIntervalFromScaled (45719643775724341/62500000000000000:ℚ) (6320850819084,6325147304470), powerIntervalFromScaled (9792143769143367/12500000000000000:ℚ) (6989079753700,6992789434884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1520275952885,1533654163765), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1725675382997,1739835272686)⟩,⟨powerIntervalFromScaled (838957416609411193/1000000000000000000:ℚ) (7728662900812,7731613077092), powerIntervalFromScaled (883167613610800251/1000000000000000000:ℚ) (8333542341943,8335792942644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1846135340299,1860699597793), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2040331883158,2055471739033)⟩,⟨powerIntervalFromScaled (807393769974711193/1000000000000000000:ℚ) (7305792846744,7309190787288), powerIntervalFromScaled (850581674869400251/1000000000000000000:ℚ) (7886295417362,7889069818240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000)⟩,⟨powerIntervalFromScaled (727999345378011193/1000000000000000000:ℚ) (6276336461885,6280668439138), powerIntervalFromScaled (778882166062700251/1000000000000000000:ℚ) (6930389272258,6934154417989)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1725675382997,1739835272686), powerIntervalFromScaled (159992501/342632960:ℚ) (1945053501830,1959922266437)⟩,⟨powerIntervalFromScaled (209530211778000363/250000000000000000:ℚ) (7717357625677,7720320226747), powerIntervalFromScaled (440688213690112091/500000000000000000:ℚ) (8308754586155,8311035165026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2040331883158,2055471739033), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2244951173531,2260604262225)⟩,⟨powerIntervalFromScaled (202013161883300363/250000000000000000:ℚ) (7314542389061,7317931424893), powerIntervalFromScaled (424955388682062091/500000000000000000:ℚ) (7877170078144,7879954782684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264)⟩,⟨powerIntervalFromScaled (180183699182325363/250000000000000000:ℚ) (6184654436670,6189058037124), powerIntervalFromScaled (385334568195112091/500000000000000000:ℚ) (6823426702660,6827291035516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1945053501830,1959922266437), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2178527559714,2194023978927)⟩,⟨powerIntervalFromScaled (833600132506811359/1000000000000000000:ℚ) (7656356653349,7659385872322), powerIntervalFromScaled (875936593264250551/1000000000000000000:ℚ) (8233618491840,8235989270079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2244951173531,2260604262225), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020)⟩,⟨powerIntervalFromScaled (805386344197511359/1000000000000000000:ℚ) (7279155874426,7282580828798), powerIntervalFromScaled (845946826094150551/1000000000000000000:ℚ) (7823322377723,7826167564058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264), powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715)⟩,⟨powerIntervalFromScaled (709742389328011359/1000000000000000000:ℚ) (6046744980068,6051252518699), powerIntervalFromScaled (758758258211950551/1000000000000000000:ℚ) (6669249989107,6673252914620)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2178527559714,2194023978927), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2426209525217,2442244285052)⟩,⟨powerIntervalFromScaled (412709180926598207/500000000000000000:ℚ) (7546347522333,7549495058225), powerIntervalFromScaled (34675035199636969/40000000000000000:ℚ) (8108953789090,8111471982372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020), powerIntervalFromScaled (371798021/685265920:ℚ) (2685734456612,2702206856296)⟩,⟨powerIntervalFromScaled (399711052364398207/500000000000000000:ℚ) (7200198149438,7203702329114), powerIntervalFromScaled (33548893599852969/40000000000000000:ℚ) (7725485578206,7728439248920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715), powerIntervalFromScaled (649651937/1027898880:ℚ) (3728809886245,3745958295068)⟩,⟨powerIntervalFromScaled (347523480425798207/500000000000000000:ℚ) (5863932797711,5868570921470), powerIntervalFromScaled (29727173664356969/40000000000000000:ℚ) (6469295767264,6473470560180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2426209525217,2442244285052), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2688206577242,2704682565114)⟩,⟨powerIntervalFromScaled (406801227292166341/500000000000000000:ℚ) (7388373052505,7391686333433), powerIntervalFromScaled (854227052352197189/1000000000000000000:ℚ) (7935937470018,7938655545537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2685734456612,2702206856296), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353)⟩,⟨powerIntervalFromScaled (395095387180216341/500000000000000000:ℚ) (7078531169604,7082154915198), powerIntervalFromScaled (828274559212697189/1000000000000000000:ℚ) (7584693297869,7587799859806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3728809886245,3745958295068), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396)⟩,⟨powerIntervalFromScaled (338338517128066341/500000000000000000:ℚ) (5637939699407,5642727561164), powerIntervalFromScaled (723967016249397189/1000000000000000000:ℚ) (6225393508451,6229765529587)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2688206577242,2704682565114), powerIntervalFromScaled (762384863/1284873600:ℚ) (3255553201673,3272590447063)⟩,⟨powerIntervalFromScaled (384534163478088609/500000000000000000:ℚ) (6802640307794,6806523629257), powerIntervalFromScaled (422985316456510807/500000000000000000:ℚ) (7823645426618,7826490251735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392)⟩,⟨powerIntervalFromScaled (375970815911638609/500000000000000000:ℚ) (6581520640082,6585600080320), powerIntervalFromScaled (411294118398510807/500000000000000000:ℚ) (7508412887235,7511600674072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238)⟩,⟨powerIntervalFromScaled (309459787969338609/500000000000000000:ℚ) (4946147143119,4951307542807), powerIntervalFromScaled (354551757817360807/500000000000000000:ℚ) (6038760246561,6043273661475)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3255553201673,3272590447063), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (401067339916462769/500000000000000000:ℚ) (7236074636030,7239542975624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (392507737392562769/500000000000000000:ℚ) (7010611322012,7014300471921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (325964416861912769/500000000000000000:ℚ) (5337991135812,5342956927515)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832)⟩,⟨powerIntervalFromScaled (419694891771/1250000000000:ℚ) (2016226897242,2021015123841), powerIntervalFromScaled (364553570625051793/500000000000000000:ℚ) (6290355079328,6294675929609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603)⟩,⟨powerIntervalFromScaled (3888755950397/10000000000000:ℚ) (2501113730323,2506253303723), powerIntervalFromScaled (364553570625051793/500000000000000000:ℚ) (6290355079328,6294675929609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292)⟩,⟨powerIntervalFromScaled (258468918677/2500000000000:ℚ) (358046550126,359816842415), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296234391812413043/500000000000000000:ℚ) (4639106956477,4644387885301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621)⟩,⟨powerIntervalFromScaled (93093752790649449/1000000000000000000:ℚ) (306978320115,308566443623), powerIntervalFromScaled (322884998695463043/500000000000000000:ℚ) (5264161467716,5269167281073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179676013616213043/500000000000000000:ℚ) (2227507684703,2232468098522)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (453519761/377904000:ℚ) (14774728677992,14801702175507)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (316345082401611923/1000000000000000000:ℚ) (1847530014422,1852157321481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453)⟩,⟨powerIntervalFromScaled (42447215399990247/500000000000000000:ℚ) (268136207763,269577399954), powerIntervalFromScaled (448743405627111923/1000000000000000000:ℚ) (3085889422191,3091268448787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (209391148895659753/500000000000000000:ℚ) (2788350352643,2793630267012)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14774728677992,14801702175507), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16138887724446,16175025434587)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19498427516478673/125000000000000000:ℚ) (654679329964,657328407027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905)⟩,⟨powerIntervalFromScaled (131711150332743823/1000000000000000000:ℚ) (510776852572,513032237390), powerIntervalFromScaled (42268633120441173/125000000000000000:ℚ) (2037348338249,2042155200862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838)⟩,⟨powerIntervalFromScaled (20272052351196327/125000000000000000:ℚ) (693143384716,695889249793), powerIntervalFromScaled (414538636360556177/1000000000000000000:ℚ) (2746989992575,2752252513240)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16138887724446,16175025434587), powerIntervalFromScaled (32788299559/25697472000:ℚ) (16845075985585,16886173970040)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (70046515141685803/1000000000000000000:ℚ) (202230907532,203402840986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14605052704883,14630926707371)⟩,⟨powerIntervalFromScaled (33695215002167973/200000000000000000:ℚ) (733005959297,735848787518), powerIntervalFromScaled (279668517446185803/1000000000000000000:ℚ) (1541934103194,1546210083584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20246384247862,20313230899300)⟩,⟨powerIntervalFromScaled (262742015759214197/1000000000000000000:ℚ) (1406959651980,1411052788155), powerIntervalFromScaled (79950868836412027/200000000000000000:ℚ) (2604445322383,2609640736762)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (32788299559/25697472000:ℚ) (16845075985585,16886173970040), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17567397188826,17613712901055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (79269926482943001/1000000000000000000:ℚ) (242478453902,243818062904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14605052704883,14630926707371), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370)⟩,⟨powerIntervalFromScaled (161216595485556999/1000000000000000000:ℚ) (687132464569,689863417786), powerIntervalFromScaled (55294043145346453/200000000000000000:ℚ) (1516129737348,1520372165909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20246384247862,20313230899300), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838)⟩,⟨powerIntervalFromScaled (57532587714233547/200000000000000000:ℚ) (1607037191944,1611394999061), powerIntervalFromScaled (429458900761243001/1000000000000000000:ℚ) (2893274566386,2898594557392)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17567397188826,17613712901055), powerIntervalFromScaled (34087603433/25697472000:ℚ) (18305895711043,18357690537753)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2010877076748657/20000000000000000:ℚ) (343689703891,345409949232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15765188365953,15798759646594)⟩,⟨powerIntervalFromScaled (3106984705569343/20000000000000000:ℚ) (650753009193,653392020820), powerIntervalFromScaled (274674583527583207/1000000000000000000:ℚ) (1501703237563,1505926625042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595)⟩,⟨powerIntervalFromScaled (311636152087016793/1000000000000000000:ℚ) (1807318404851,1811904057754), powerIntervalFromScaled (9164740792432657/20000000000000000:ℚ) (3182153467556,3187555249737)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (34087603433/25697472000:ℚ) (18305895711043,18357690537753), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19060615193643,19118154398837)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120858585809658931/1000000000000000000:ℚ) (450230821551,452303384563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15765188365953,15798759646594), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078)⟩,⟨powerIntervalFromScaled (150887405866241069/1000000000000000000:ℚ) (623513669206,626081870110), powerIntervalFromScaled (137146719705924693/500000000000000000:ℚ) (1498646699024,1502866025950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668)⟩,⟨powerIntervalFromScaled (167325493462175307/500000000000000000:ℚ) (2006498736339,2011278269390), powerIntervalFromScaled (486076587392758931/1000000000000000000:ℚ) (3469804705933,3475249266978)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19060615193643,19118154398837), powerIntervalFromScaled (70124162677/51394944000:ℚ) (19444071238317,19504583303559)⟩,⟨powerIntervalFromScaled (25163481606866057/1000000000000000000:ℚ) (45026411113,45388221137), powerIntervalFromScaled (101145983089436307/1000000000000000000:ℚ) (346713992309,348444852996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16666351093525,16706180308907)⟩,⟨powerIntervalFromScaled (178694316375763693/1000000000000000000:ℚ) (799152709895,802149411698), powerIntervalFromScaled (244598230438433943/1000000000000000000:ℚ) (1266729340107,1270612110011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23103877477721,23194463675989)⟩,⟨powerIntervalFromScaled (387437127688966057/1000000000000000000:ℚ) (2487550507964,2492682287476), powerIntervalFromScaled (470134020332436307/1000000000000000000:ℚ) (3304108038724,3309532469525)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (70124162677/51394944000:ℚ) (19444071238317,19504583303559), powerIntervalFromScaled (11795635769/8565824000:ℚ) (19831598568435,19895151239279)⟩,⟨powerIntervalFromScaled (8192292476032193/250000000000000000:ℚ) (66337286344,66831967930), powerIntervalFromScaled (6877264463019773/62500000000000000:ℚ) (392333323900,394219736074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16666351093525,16706180308907), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16972674323541,17014683594918)⟩,⟨powerIntervalFromScaled (11125658314236477/62500000000000000:ℚ) (794669751471,797656289493), powerIntervalFromScaled (61250711143767807/250000000000000000:ℚ) (1269805119742,1273692741968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23103877477721,23194463675989), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921)⟩,⟨powerIntervalFromScaled (99687448461132193/250000000000000000:ℚ) (2594847903404,2600038391017), powerIntervalFromScaled (30174958629532273/62500000000000000:ℚ) (3435532648029,3440974025886)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (19831598568435,19895151239279), powerIntervalFromScaled (71423466551/51394944000:ℚ) (20223202443615,20289863935338)⟩,⟨powerIntervalFromScaled (40126118142412799/1000000000000000000:ℚ) (89294150674,89920430803), powerIntervalFromScaled (59339614405042407/500000000000000000:ℚ) (438368698417,440404073649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16972674323541,17014683594918), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17281971304378,17326208194710)⟩,⟨powerIntervalFromScaled (88843172626357593/500000000000000000:ℚ) (792547149343,795528861908), powerIntervalFromScaled (245766306346987201/1000000000000000000:ℚ) (1275615238699,1279511996777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23957286471961,24055295656097)⟩,⟨powerIntervalFromScaled (409818339356312799/1000000000000000000:ℚ) (2701216090371,2706458284817), powerIntervalFromScaled (247611200442992407/500000000000000000:ℚ) (3566018487339,3571469320432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (71423466551/51394944000:ℚ) (20223202443615,20289863935338), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20618888082119,20688727076544)⟩,⟨powerIntervalFromScaled (5904145648585593/125000000000000000:ℚ) (113432192089,114187291104), powerIntervalFromScaled (31768421429175489/250000000000000000:ℚ) (484607388865,486785141454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17281971304378,17326208194710), powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214)⟩,⟨powerIntervalFromScaled (44430807104074511/250000000000000000:ℚ) (792788548725,795770810505), powerIntervalFromScaled (30861243591876907/125000000000000000:ℚ) (1284181762885,1288091919428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23957286471961,24055295656097), powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738)⟩,⟨powerIntervalFromScaled (52580196002910593/125000000000000000:ℚ) (2806533427595,2811820700181), powerIntervalFromScaled (126850470509025489/250000000000000000:ℚ) (3695439757890,3700892980298)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20618888082119,20688727076544), powerIntervalFromScaled (57037467/40309760:ℚ) (21018660661546,21091746303925)⟩,⟨powerIntervalFromScaled (5408917195397287/100000000000000000:ℚ) (138390352515,139270560996), powerIntervalFromScaled (67609168597911971/500000000000000000:ℚ) (530856887017,533170483229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17909500554904,17958336616122)⟩,⟨powerIntervalFromScaled (89061315792238029/500000000000000000:ℚ) (795404131342,798392336919), powerIntervalFromScaled (24837508111162713/100000000000000000:ℚ) (1295532222139,1299460000870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244)⟩,⟨powerIntervalFromScaled (43121830625897287/100000000000000000:ℚ) (2910683215219,2916009304635), powerIntervalFromScaled (259668240013861971/500000000000000000:ℚ) (3823675194299,3829124160187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (57037467/40309760:ℚ) (21018660661546,21091746303925), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21422525319511,21498927215448)⟩,⟨powerIntervalFromScaled (3793313787449679/62500000000000000:ℚ) (163874734429,164875747105), powerIntervalFromScaled (71555971031726601/500000000000000000:ℚ) (576941649282,579384643356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17909500554904,17958336616122), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304)⟩,⟨powerIntervalFromScaled (89442989225473399/500000000000000000:ℚ) (800410707742,803410254966), powerIntervalFromScaled (15638936879062821/62500000000000000:ℚ) (1309699614918,1313649182427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781)⟩,⟨powerIntervalFromScaled (27596712642762179/62500000000000000:ℚ) (3013553403408,3018912410059), powerIntervalFromScaled (265512458848376601/500000000000000000:ℚ) (3950607820629,3956046298072)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21422525319511,21498927215448), powerIntervalFromScaled (74022074299/51394944000:ℚ) (21830487154310,21910275366736)⟩,⟨powerIntervalFromScaled (33521806891782757/500000000000000000:ℚ) (189638408252,190755532973), powerIntervalFromScaled (150753282036007253/1000000000000000000:ℚ) (622700605476,625266665971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18548966667060,18602595864222)⟩,⟨powerIntervalFromScaled (180014668215392747/1000000000000000000:ℚ) (807831770403,810848043485), powerIntervalFromScaled (126217470089317243/500000000000000000:ℚ) (1326722389959,1330697837194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845)⟩,⟨powerIntervalFromScaled (225813862680582757/500000000000000000:ℚ) (3115036333078,3120422712998), powerIntervalFromScaled (542465941346907253/1000000000000000000:ℚ) (4076124731380,4081546895881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (74022074299/51394944000:ℚ) (21830487154310,21910275366736), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22242551225563,22325796271752)⟩,⟨powerIntervalFromScaled (36569936975198461/500000000000000000:ℚ) (215469173424,216697469055), powerIntervalFromScaled (158141160923856797/1000000000000000000:ℚ) (667985213617,670668142548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18548966667060,18602595864222), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321)⟩,⟨powerIntervalFromScaled (181510076419243203/1000000000000000000:ℚ) (817697507679,820735859958), powerIntervalFromScaled (127506087387301539/500000000000000000:ℚ) (1346644405934,1350649729403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816)⟩,⟨powerIntervalFromScaled (230729082532898461/500000000000000000:ℚ) (3215028504411,3220437062817), powerIntervalFromScaled (553658319930256797/1000000000000000000:ℚ) (4200116894291,4205517322015)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22242551225563,22325796271752), powerIntervalFromScaled (149993104409/102789888000:ℚ) (22450123170570,22535123218798)⟩,⟨powerIntervalFromScaled (48373405324806533/500000000000000000:ℚ) (324814265575,326467349463), powerIntervalFromScaled (1802964817502887/12500000000000000:ℚ) (583609937029,586071190886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19036416331437,19093769138562)⟩,⟨powerIntervalFromScaled (2498727782792113/12500000000000000:ℚ) (942072084185,945374285215), powerIntervalFromScaled (120094924308693467/500000000000000000:ℚ) (1233372337740,1237201766508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26389401499365,26509335259956)⟩,⟨powerIntervalFromScaled (244401849298956533/500000000000000000:ℚ) (3498406113706,3503852947162), powerIntervalFromScaled (6770729868950387/12500000000000000:ℚ) (4067224318628,4072647830552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (149993104409/102789888000:ℚ) (22450123170570,22535123218798), powerIntervalFromScaled (75321378173/51394944000:ℚ) (22658722554842,22745495403479)⟩,⟨powerIntervalFromScaled (99737937150191253/1000000000000000000:ℚ) (339655092172,341361114251), powerIntervalFromScaled (147603365357024009/1000000000000000000:ℚ) (603703207920,606218804099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19036416331437,19093769138562), powerIntervalFromScaled (371798021/274106368:ℚ) (19200397070057,19259015807426)⟩,⟨powerIntervalFromScaled (201044594248275991/1000000000000000000:ℚ) (950009834545,953328010800), powerIntervalFromScaled (241632746763108747/1000000000000000000:ℚ) (1244259121513,1248106104721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26389401499365,26509335259956), powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500)⟩,⟨powerIntervalFromScaled (493665770029691253/1000000000000000000:ℚ) (3549583643919,3555033680886), powerIntervalFromScaled (546929805759124009/1000000000000000000:ℚ) (4125434711614,4130848891381)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (75321378173/51394944000:ℚ) (22658722554842,22745495403479), powerIntervalFromScaled (50430802761/34263296000:ℚ) (22868350000232,22956913503621)⟩,⟨powerIntervalFromScaled (102665017925372549/1000000000000000000:ℚ) (354380958609,356138555648), powerIntervalFromScaled (75452693759525611/500000000000000000:ℚ) (623622700348,626191188159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19200397070057,19259015807426), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19365127269176,19425024362827)⟩,⟨powerIntervalFromScaled (101141763280174389/500000000000000000:ℚ) (958612307869,961947686021), powerIntervalFromScaled (243167530553127451/1000000000000000000:ℚ) (1255872576269,1259738129879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26845079961224,26969242140202)⟩,⟨powerIntervalFromScaled (498464888156372549/1000000000000000000:ℚ) (3600330055678,3605782189824), powerIntervalFromScaled (276069125588575611/500000000000000000:ℚ) (4183207819690,4188611534558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (50430802761/34263296000:ℚ) (22868350000232,22956913503621), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23079006126288,23169378194572)⟩,⟨powerIntervalFromScaled (1648873819246349/15625000000000000:ℚ) (368975067433,370782880222), powerIntervalFromScaled (6165724438271611/40000000000000000:ℚ) (643353116964,645973062572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19365127269176,19425024362827), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121)⟩,⟨powerIntervalFromScaled (8144607295532389/40000000000000000:ℚ) (967886093558,971239887682), powerIntervalFromScaled (3824911698028651/15625000000000000:ℚ) (1268219887230,1272105009989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26845079961224,26969242140202), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659)⟩,⟨powerIntervalFromScaled (7862514383296349/15625000000000000:ℚ) (3650633728148,3656086895393), powerIntervalFromScaled (22291343226619611/40000000000000000:ℚ) (4240531449608,4245923613015)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23079006126288,23169378194572), powerIntervalFromScaled (152591712157/102789888000:ℚ) (23290691550280,23382890149218)⟩,⟨powerIntervalFromScaled (10832652922457743/100000000000000000:ℚ) (383421390006,385278064730), powerIntervalFromScaled (15731639594179619/100000000000000000:ℚ) (662879716999,665549703865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19696837723391,19759328957124)⟩,⟨powerIntervalFromScaled (20503972326760381/100000000000000000:ℚ) (977838161657,981211572024), powerIntervalFromScaled (24651334862702257/100000000000000000:ℚ) (1281308571517,1285214243725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27304916529485,27433382693324)⟩,⟨powerIntervalFromScaled (50787373583507743/100000000000000000:ℚ) (3700483254343,3705936432391), powerIntervalFromScaled (56236565035239619/100000000000000000:ℚ) (4297393616374,4302773187466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (152591712157/102789888000:ℚ) (23290691550280,23382890149218), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23503406887206,23597450038005)⟩,⟨powerIntervalFromScaled (111060705940233199/1000000000000000000:ℚ) (397704614856,399608804263), powerIntervalFromScaled (80212551963793997/500000000000000000:ℚ) (682188287762,684906916993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19696837723391,19759328957124), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19863818812157,19927625904118)⟩,⟨powerIntervalFromScaled (103278654730556003/500000000000000000:ℚ) (988475858591,991870070440), powerIntervalFromScaled (248324676748666801/1000000000000000000:ℚ) (1295146474205,1299073656471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27304916529485,27433382693324), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526)⟩,⟨powerIntervalFromScaled (512483203860733199/1000000000000000000:ℚ) (3749867436787,3755319644654), powerIntervalFromScaled (283692158789843997/500000000000000000:ℚ) (4353782539194,4359148522345)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23503406887206,23597450038005), powerIntervalFromScaled (153891016031/102789888000:ℚ) (23717152749822,23813058528954)⟩,⟨powerIntervalFromScaled (22746065855517459/200000000000000000:ℚ) (411810101889,413760466264), powerIntervalFromScaled (163469097529497071/1000000000000000000:ℚ) (701265118758,704031009366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19863818812157,19927625904118), powerIntervalFromScaled (1115394063/806195200:ℚ) (20031551028780,20096686553867)⟩,⟨powerIntervalFromScaled (208168099979202929/1000000000000000000:ℚ) (999806902537,1003223084835), powerIntervalFromScaled (50045695645462541/200000000000000000:ℚ) (1309741764137,1313691396129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526), powerIntervalFromScaled (649651937/403097600:ℚ) (27768915826900,27901761962481)⟩,⟨powerIntervalFromScaled (103405839098497459/200000000000000000:ℚ) (3798775283378,3804225580909), powerIntervalFromScaled (572339440882197071/1000000000000000000:ℚ) (4409686637583,4415038081915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (153891016031/102789888000:ℚ) (23717152749822,23813058528954), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23931929748649,24029716287688)⟩,⟨powerIntervalFromScaled (58167637490987231/500000000000000000:ℚ) (425723841625,427719049612), powerIntervalFromScaled (83224120253534371/500000000000000000:ℚ) (720096978140,722908767227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20031551028780,20096686553867), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (104936126299615629/500000000000000000:ℚ) (1011839378451,1015278682642), powerIntervalFromScaled (126112448561112769/500000000000000000:ℚ) (1325102929516,1329075928697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27768915826900,27901761962481), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (260755791344887231/500000000000000000:ℚ) (3847196003453,3852643490837), powerIntervalFromScaled (288615439984734371/500000000000000000:ℚ) (4465094527674,4470430526572)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T13Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T13Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (432067036322409753/500000000000000000:ℚ) (8071349318421,8073911423998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2303327044785,2319110246930)⟩,⟨powerIntervalFromScaled (319964453120986957/500000000000000000:ℚ) (5194444109125,5199486307987), powerIntervalFromScaled (747140821647336511/1000000000000000000:ℚ) (6519957117687,6524089219614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1325341930900,1337858351186)⟩,⟨powerIntervalFromScaled (369027047908186957/500000000000000000:ℚ) (6403938671511,6408167671101), powerIntervalFromScaled (834131012846436511/1000000000000000000:ℚ) (7663512178416,7666533620108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758)⟩,⟨powerIntervalFromScaled (343189063379586957/500000000000000000:ℚ) (5756933443373,5761644100688), powerIntervalFromScaled (794173112495836511/1000000000000000000:ℚ) (7130936543961,7134509165490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2303327044785,2319110246930), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2749949787003,2766511982845)⟩,⟨powerIntervalFromScaled (329390765669025717/500000000000000000:ℚ) (5420522384687,5425441649189), powerIntervalFromScaled (190117987630636227/250000000000000000:ℚ) (6691363174797,6695346543504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1325341930900,1337858351186), powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815)⟩,⟨powerIntervalFromScaled (383905336720525717/500000000000000000:ℚ) (6786323941310,6790222102122), powerIntervalFromScaled (214567615477761227/250000000000000000:ℚ) (7991115750083,7993770679632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758), powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526)⟩,⟨powerIntervalFromScaled (351532581484975717/500000000000000000:ℚ) (5963458291393,5968026352501), powerIntervalFromScaled (201699332831836227/250000000000000000:ℚ) (7297875336457,7301281321560)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2749949787003,2766511982845), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2989192205709,3006028720337)⟩,⟨powerIntervalFromScaled (43053285344811841/62500000000000000:ℚ) (5787411395219,5792101689377), powerIntervalFromScaled (9239559789044617/12500000000000000:ℚ) (6418084203567,6422301554328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1846135340299,1860699597793)⟩,⟨powerIntervalFromScaled (50211592360711841/62500000000000000:ℚ) (7252636794294,7256088499653), powerIntervalFromScaled (10599135715309617/12500000000000000:ℚ) (7850259446626,7853074445530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391)⟩,⟨powerIntervalFromScaled (45719643775724341/62500000000000000:ℚ) (6320850819084,6325147304470), powerIntervalFromScaled (9792143769143367/12500000000000000:ℚ) (6989079753700,6992789434884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2989192205709,3006028720337), powerIntervalFromScaled (894817157/1511616000:ℚ) (3239138873614,3256166770460)⟩,⟨powerIntervalFromScaled (687324266832011193/1000000000000000000:ℚ) (5768581109167,5773284012486), powerIntervalFromScaled (736275988328400251/1000000000000000000:ℚ) (6381313690672,6385561225730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1846135340299,1860699597793), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2040331883158,2055471739033)⟩,⟨powerIntervalFromScaled (807393769974711193/1000000000000000000:ℚ) (7305792846744,7309190787288), powerIntervalFromScaled (850581674869400251/1000000000000000000:ℚ) (7886295417362,7889069818240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000)⟩,⟨powerIntervalFromScaled (727999345378011193/1000000000000000000:ℚ) (6276336461885,6280668439138), powerIntervalFromScaled (778882166062700251/1000000000000000000:ℚ) (6930389272258,6934154417989)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3239138873614,3256166770460), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3499849942882,3516981829963)⟩,⟨powerIntervalFromScaled (170603722689850363/250000000000000000:ℚ) (5708224727634,5712967432167), powerIntervalFromScaled (365015039159262091/500000000000000000:ℚ) (6302042002029,6306353540722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2040331883158,2055471739033), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2244951173531,2260604262225)⟩,⟨powerIntervalFromScaled (202013161883300363/250000000000000000:ℚ) (7314542389061,7317931424893), powerIntervalFromScaled (424955388682062091/500000000000000000:ℚ) (7877170078144,7879954782684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264)⟩,⟨powerIntervalFromScaled (180183699182325363/250000000000000000:ℚ) (6184654436670,6189058037124), powerIntervalFromScaled (385334568195112091/500000000000000000:ℚ) (6823426702660,6827291035516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3499849942882,3516981829963), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3771383718752,3788527865656)⟩,⟨powerIntervalFromScaled (674149743833911359/1000000000000000000:ℚ) (5607070126564,5611877412630), powerIntervalFromScaled (720456949159050551/1000000000000000000:ℚ) (6181156408484,6185562701991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2244951173531,2260604262225), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020)⟩,⟨powerIntervalFromScaled (805386344197511359/1000000000000000000:ℚ) (7279155874426,7282580828798), powerIntervalFromScaled (845946826094150551/1000000000000000000:ℚ) (7823322377723,7826167564058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264), powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715)⟩,⟨powerIntervalFromScaled (709742389328011359/1000000000000000000:ℚ) (6046744980068,6051252518699), powerIntervalFromScaled (758758258211950551/1000000000000000000:ℚ) (6669249989107,6673252914620)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3771383718752,3788527865656), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4053796778691,4070857226610)⟩,⟨powerIntervalFromScaled (331278533848698207/500000000000000000:ℚ) (5466165451488,5471058183866), powerIntervalFromScaled (28303610563484969/40000000000000000:ℚ) (6019860826744,6024388088185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020), powerIntervalFromScaled (371798021/685265920:ℚ) (2685734456612,2702206856296)⟩,⟨powerIntervalFromScaled (399711052364398207/500000000000000000:ℚ) (7200198149438,7203702329114), powerIntervalFromScaled (33548893599852969/40000000000000000:ℚ) (7725485578206,7728439248920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715), powerIntervalFromScaled (649651937/1027898880:ℚ) (3728809886245,3745958295068)⟩,⟨powerIntervalFromScaled (347523480425798207/500000000000000000:ℚ) (5863932797711,5868570921470), powerIntervalFromScaled (29727173664356969/40000000000000000:ℚ) (6469295767264,6473470560180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4053796778691,4070857226610), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4347144080111,4364020745531)⟩,⟨powerIntervalFromScaled (323834318271316341/500000000000000000:ℚ) (5286886668175,5291880324951), powerIntervalFromScaled (691468327004797189/1000000000000000000:ℚ) (5819685705710,5824354177531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2685734456612,2702206856296), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353)⟩,⟨powerIntervalFromScaled (395095387180216341/500000000000000000:ℚ) (7078531169604,7082154915198), powerIntervalFromScaled (828274559212697189/1000000000000000000:ℚ) (7584693297869,7587799859806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3728809886245,3745958295068), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396)⟩,⟨powerIntervalFromScaled (338338517128066341/500000000000000000:ℚ) (5637939699407,5642727561164), powerIntervalFromScaled (723967016249397189/1000000000000000000:ℚ) (6225393508451,6229765529587)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4347144080111,4364020745531), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4966853714170,4983046549570)⟩,⟨powerIntervalFromScaled (299011358352738609/500000000000000000:ℚ) (4703055995700,4708314238142), powerIntervalFromScaled (340038441313060807/500000000000000000:ℚ) (5679552168162,5684313450053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392)⟩,⟨powerIntervalFromScaled (375970815911638609/500000000000000000:ℚ) (6581520640082,6585600080320), powerIntervalFromScaled (411294118398510807/500000000000000000:ℚ) (7508412887235,7511600674072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238)⟩,⟨powerIntervalFromScaled (309459787969338609/500000000000000000:ℚ) (4946147143119,4951307542807), powerIntervalFromScaled (354551757817360807/500000000000000000:ℚ) (6038760246561,6043273661475)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4966853714170,4983046549570), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (315502314291612769/500000000000000000:ℚ) (5088500352042,5093595184547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (392507737392562769/500000000000000000:ℚ) (7010611322012,7014300471921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (325964416861912769/500000000000000000:ℚ) (5337991135812,5342956927515)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9629723440016,9631413519057)⟩,⟨powerIntervalFromScaled (1645486480943/10000000000000:ℚ) (708070841458,710853405117), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603)⟩,⟨powerIntervalFromScaled (3888755950397/10000000000000:ℚ) (2501113730323,2506253303723), powerIntervalFromScaled (364553570625051793/500000000000000000:ℚ) (6290355079328,6294675929609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292)⟩,⟨powerIntervalFromScaled (258468918677/2500000000000:ℚ) (358046550126,359816842415), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9629723440016,9631413519057), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (210283862531713043/500000000000000000:ℚ) (2805810549294,2811097532689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621)⟩,⟨powerIntervalFromScaled (93093752790649449/1000000000000000000:ℚ) (306978320115,308566443623), powerIntervalFromScaled (322884998695463043/500000000000000000:ℚ) (5264161467716,5269167281073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179676013616213043/500000000000000000:ℚ) (2227507684703,2232468098522)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15929157224935,15963849509264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (107306083690559753/500000000000000000:ℚ) (1045546336703,1049049290263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453)⟩,⟨powerIntervalFromScaled (42447215399990247/500000000000000000:ℚ) (268136207763,269577399954), powerIntervalFromScaled (448743405627111923/1000000000000000000:ℚ) (3085889422191,3091268448787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (209391148895659753/500000000000000000:ℚ) (2788350352643,2793630267012)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15929157224935,15963849509264), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17143201952376,17186436147519)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (180436028628656177/1000000000000000000:ℚ) (810607773778,813630277455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905)⟩,⟨powerIntervalFromScaled (131711150332743823/1000000000000000000:ℚ) (510776852572,513032237390), powerIntervalFromScaled (42268633120441173/125000000000000000:ℚ) (2037348338249,2042155200862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838)⟩,⟨powerIntervalFromScaled (20272052351196327/125000000000000000:ℚ) (693143384716,695889249793), powerIntervalFromScaled (414538636360556177/1000000000000000000:ℚ) (2746989992575,2752252513240)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17143201952376,17186436147519), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17768064296214,17815854602286)⟩,⟨powerIntervalFromScaled (30384907651314197/1000000000000000000:ℚ) (59377179744,59829781772), powerIntervalFromScaled (30003342896132027/200000000000000000:ℚ) (618241533524,620795827324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14605052704883,14630926707371)⟩,⟨powerIntervalFromScaled (33695215002167973/200000000000000000:ℚ) (733005959297,735848787518), powerIntervalFromScaled (279668517446185803/1000000000000000000:ℚ) (1541934103194,1546210083584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20246384247862,20313230899300)⟩,⟨powerIntervalFromScaled (262742015759214197/1000000000000000000:ℚ) (1406959651980,1411052788155), powerIntervalFromScaled (79950868836412027/200000000000000000:ℚ) (2604445322383,2609640736762)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17768064296214,17815854602286), powerIntervalFromScaled (100510561/75580800:ℚ) (18404857311453,18457397143710)⟩,⟨powerIntervalFromScaled (7966188681273547/200000000000000000:ℚ) (88332000497,88952959861), powerIntervalFromScaled (163638350748443001/1000000000000000000:ℚ) (702330743789,705099251478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14605052704883,14630926707371), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370)⟩,⟨powerIntervalFromScaled (161216595485556999/1000000000000000000:ℚ) (687132464569,689863417786), powerIntervalFromScaled (55294043145346453/200000000000000000:ℚ) (1516129737348,1520372165909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20246384247862,20313230899300), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838)⟩,⟨powerIntervalFromScaled (57532587714233547/200000000000000000:ℚ) (1607037191944,1611394999061), powerIntervalFromScaled (429458900761243001/1000000000000000000:ℚ) (2893274566386,2898594557392)⟩⟩])))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18404857311453,18457397143710), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19053608514131,19111093733654)⟩,⟨powerIntervalFromScaled (47889513363316793/1000000000000000000:ℚ) (115752489879,116519539782), powerIntervalFromScaled (3517683468550657/20000000000000000:ℚ) (780780552378,783735361437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15765188365953,15798759646594)⟩,⟨powerIntervalFromScaled (3106984705569343/20000000000000000:ℚ) (650753009193,653392020820), powerIntervalFromScaled (274674583527583207/1000000000000000000:ℚ) (1501703237563,1505926625042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595)⟩,⟨powerIntervalFromScaled (311636152087016793/1000000000000000000:ℚ) (1807318404851,1811904057754), powerIntervalFromScaled (9164740792432657/20000000000000000:ℚ) (3182153467556,3187555249737)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19053608514131,19111093733654), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19714345036747,19776973921175)⟩,⟨powerIntervalFromScaled (27274287702975307/500000000000000000:ℚ) (140118438310,141007045967), powerIntervalFromScaled (186740538043458931/1000000000000000000:ℚ) (852502965108,855617813496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15765188365953,15798759646594), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078)⟩,⟨powerIntervalFromScaled (150887405866241069/1000000000000000000:ℚ) (623513669206,626081870110), powerIntervalFromScaled (137146719705924693/500000000000000000:ℚ) (1498646699024,1502866025950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668)⟩,⟨powerIntervalFromScaled (167325493462175307/500000000000000000:ℚ) (2006498736339,2011278269390), powerIntervalFromScaled (486076587392758931/1000000000000000000:ℚ) (3469804705933,3475249266978)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19714345036747,19776973921175), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20049216169874,20114491988237)⟩,⟨powerIntervalFromScaled (90536465917266057/1000000000000000000:ℚ) (294684912661,296227370390), powerIntervalFromScaled (162136851557236307/1000000000000000000:ℚ) (692895264365,695640515443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16666351093525,16706180308907)⟩,⟨powerIntervalFromScaled (178694316375763693/1000000000000000000:ℚ) (799152709895,802149411698), powerIntervalFromScaled (244598230438433943/1000000000000000000:ℚ) (1266729340107,1270612110011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23103877477721,23194463675989)⟩,⟨powerIntervalFromScaled (387437127688966057/1000000000000000000:ℚ) (2487550507964,2492682287476), powerIntervalFromScaled (470134020332436307/1000000000000000000:ℚ) (3304108038724,3309532469525)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20049216169874,20114491988237), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20387093639637,20455066854698)⟩,⟨powerIntervalFromScaled (23320915764957193/250000000000000000:ℚ) (307897622456,309489131072), powerIntervalFromScaled (10376737059388523/62500000000000000:ℚ) (717429609860,720234942731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16666351093525,16706180308907), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16972674323541,17014683594918)⟩,⟨powerIntervalFromScaled (11125658314236477/62500000000000000:ℚ) (794669751471,797656289493), powerIntervalFromScaled (61250711143767807/250000000000000000:ℚ) (1269805119742,1273692741968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23103877477721,23194463675989), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921)⟩,⟨powerIntervalFromScaled (99687448461132193/250000000000000000:ℚ) (2594847903404,2600038391017), powerIntervalFromScaled (30174958629532273/62500000000000000:ℚ) (3435532648029,3440974025886)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20387093639637,20455066854698), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20727980734711,20798702103422)⟩,⟨powerIntervalFromScaled (95675625262612799/1000000000000000000:ℚ) (319551042420,321185112231), powerIntervalFromScaled (84781522809242407/500000000000000000:ℚ) (739955504292,742814902258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16972674323541,17014683594918), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17281971304378,17326208194710)⟩,⟨powerIntervalFromScaled (88843172626357593/500000000000000000:ℚ) (792547149343,795528861908), powerIntervalFromScaled (245766306346987201/1000000000000000000:ℚ) (1275615238699,1279511996777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23957286471961,24055295656097)⟩,⟨powerIntervalFromScaled (409818339356312799/1000000000000000000:ℚ) (2701216090371,2706458284817), powerIntervalFromScaled (247611200442992407/500000000000000000:ℚ) (3566018487339,3571469320432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20727980734711,20798702103422), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21071880721844,21145401293661)⟩,⟨powerIntervalFromScaled (12213874287285593/125000000000000000:ℚ) (329575092380,331245266103), powerIntervalFromScaled (43185276857100489/250000000000000000:ℚ) (760393769556,763301340075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17281971304378,17326208194710), powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214)⟩,⟨powerIntervalFromScaled (44430807104074511/250000000000000000:ℚ) (792788548725,795770810505), powerIntervalFromScaled (30861243591876907/125000000000000000:ℚ) (1284181762885,1288091919428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23957286471961,24055295656097), powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738)⟩,⟨powerIntervalFromScaled (52580196002910593/125000000000000000:ℚ) (2806533427595,2811820700181), powerIntervalFromScaled (126850470509025489/250000000000000000:ℚ) (3695439757890,3700892980298)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21071880721844,21145401293661), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21418796846166,21495167961390)⟩,⟨powerIntervalFromScaled (9938843592647287/100000000000000000:ℚ) (337910128526,339609977045), powerIntervalFromScaled (87780251471161971/500000000000000000:ℚ) (778673213564,781623176655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17909500554904,17958336616122)⟩,⟨powerIntervalFromScaled (89061315792238029/500000000000000000:ℚ) (795404131342,798392336919), powerIntervalFromScaled (24837508111162713/100000000000000000:ℚ) (1295532222139,1299460000870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244)⟩,⟨powerIntervalFromScaled (43121830625897287/100000000000000000:ℚ) (2910683215219,2916009304635), powerIntervalFromScaled (259668240013861971/500000000000000000:ℚ) (3823675194299,3829124160187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21418796846166,21495167961390), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21768732331503,21848005619636)⟩,⟨powerIntervalFromScaled (6294164941324679/62500000000000000:ℚ) (344506485701,346229601856), powerIntervalFromScaled (89009891241126601/500000000000000000:ℚ) (794730338304,797717013938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17909500554904,17958336616122), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304)⟩,⟨powerIntervalFromScaled (89442989225473399/500000000000000000:ℚ) (800410707742,803410254966), powerIntervalFromScaled (15638936879062821/62500000000000000:ℚ) (1309699614918,1313649182427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781)⟩,⟨powerIntervalFromScaled (27596712642762179/62500000000000000:ℚ) (3013553403408,3018912410059), powerIntervalFromScaled (265512458848376601/500000000000000000:ℚ) (3950607820629,3956046298072)⟩⟩])

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21768732331503,21848005619636), powerIntervalFromScaled (296812001243/205579776000:ℚ) (21944833336245,22025577161828)⟩,⟨powerIntervalFromScaled (118765158961776539/1000000000000000000:ℚ) (438834498679,440871343109), powerIntervalFromScaled (162283461545207253/1000000000000000000:ℚ) (693814775557,696562301399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18387979551609,18440392146663)⟩,⟨powerIntervalFromScaled (196235039971292747/1000000000000000000:ℚ) (916850052650,920100829800), powerIntervalFromScaled (235334096199623461/1000000000000000000:ℚ) (1196960023204,1200729695623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25490500244428,25602202173571)⟩,⟨powerIntervalFromScaled (468728569340176539/1000000000000000000:ℚ) (3289624972022,3295047066979), powerIntervalFromScaled (519945962719507253/1000000000000000000:ℚ) (3830261296385,3835709869820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (296812001243/205579776000:ℚ) (21944833336245,22025577161828), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22121690380673,22203917758800)⟩,⟨powerIntervalFromScaled (59637207728482757/500000000000000000:ℚ) (441598248388,443643794982), powerIntervalFromScaled (163119365714042337/1000000000000000000:ℚ) (699064826542,701825305813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18387979551609,18440392146663), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18548966667060,18602595864222)⟩,⟨powerIntervalFromScaled (197012823743757663/1000000000000000000:ℚ) (922187065181,925448808649), powerIntervalFromScaled (118205481503317243/500000000000000000:ℚ) (1205005214092,1208788229217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25490500244428,25602202173571), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845)⟩,⟨powerIntervalFromScaled (236920553137632757/500000000000000000:ℚ) (3342406325959,3347836481445), powerIntervalFromScaled (525467785818542337/1000000000000000000:ℚ) (3890094577603,3895538820835)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22121690380673,22203917758800), powerIntervalFromScaled (299042789369/205579776000:ℚ) (22299303861904,22383027843367)⟩,⟨powerIntervalFromScaled (119693262886519567/1000000000000000000:ℚ) (443875482780,445928180335), powerIntervalFromScaled (163864318085356797/1000000000000000000:ℚ) (703754246149,706526246089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18548966667060,18602595864222), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18710701552548,18765559627226)⟩,⟨powerIntervalFromScaled (197882503528743203/1000000000000000000:ℚ) (928166320863,931440295869), powerIntervalFromScaled (237579108474780433/1000000000000000000:ℚ) (1213751723604,1217549154148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25937876489367,26053656975152)⟩,⟨powerIntervalFromScaled (478891231365619567/1000000000000000000:ℚ) (3394805278140,3400242214251), powerIntervalFromScaled (530927231263856797/1000000000000000000:ℚ) (3949541518006,3954980108993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (299042789369/205579776000:ℚ) (22299303861904,22383027843367), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22477674175781,22562907846971)⟩,⟨powerIntervalFromScaled (60010772354898461/500000000000000000:ℚ) (445662925944,447721224255), powerIntervalFromScaled (164518147321900007/1000000000000000000:ℚ) (707878270721,710660363948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18710701552548,18765559627226), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321)⟩,⟨powerIntervalFromScaled (198844247543099993/1000000000000000000:ℚ) (934792851917,938080315792), powerIntervalFromScaled (119419343112901539/500000000000000000:ℚ) (1223205375315,1227018281601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25937876489367,26053656975152), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816)⟩,⟨powerIntervalFromScaled (241939403728048461/500000000000000000:ℚ) (3446809304294,3452251785189), powerIntervalFromScaled (536324148806400007/1000000000000000000:ℚ) (4008589046502,4014020711201)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22477674175781,22562907846971), powerIntervalFromScaled (60254715499/41115955200:ℚ) (22656801716876,22743558199688)⟩,⟨powerIntervalFromScaled (60129552835706533/500000000000000000:ℚ) (446957834113,449020183220), powerIntervalFromScaled (2063508543615387/12500000000000000:ℚ) (711432600377,714223363967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19036416331437,19093769138562)⟩,⟨powerIntervalFromScaled (2498727782792113/12500000000000000:ℚ) (942072084185,945374285215), powerIntervalFromScaled (120094924308693467/500000000000000000:ℚ) (1233372337740,1237201766508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26389401499365,26509335259956)⟩,⟨powerIntervalFromScaled (244401849298956533/500000000000000000:ℚ) (3498406113706,3503852947162), powerIntervalFromScaled (6770729868950387/12500000000000000:ℚ) (4067224318628,4072647830552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (60254715499/41115955200:ℚ) (22656801716876,22743558199688), powerIntervalFromScaled (151194485779/102789888000:ℚ) (22836686878505,22924979330236)⟩,⟨powerIntervalFromScaled (120405791780791253/1000000000000000000:ℚ) (447757994732,449822844153), powerIntervalFromScaled (165551758032724009/1000000000000000000:ℚ) (714413396883,717211411436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19036416331437,19093769138562), powerIntervalFromScaled (371798021/274106368:ℚ) (19200397070057,19259015807426)⟩,⟨powerIntervalFromScaled (201044594248275991/1000000000000000000:ℚ) (950009834545,953328010800), powerIntervalFromScaled (241632746763108747/1000000000000000000:ℚ) (1244259121513,1248106104721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26389401499365,26509335259956), powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500)⟩,⟨powerIntervalFromScaled (493665770029691253/1000000000000000000:ℚ) (3549583643919,3555033680886), powerIntervalFromScaled (546929805759124009/1000000000000000000:ℚ) (4125434711614,4130848891381)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (22836686878505,22924979330236), powerIntervalFromScaled (303504365621/205579776000:ℚ) (23017330052732,23107171665988)⟩,⟨powerIntervalFromScaled (120461450291672549/1000000000000000000:ℚ) (448061726576,450127524532), powerIntervalFromScaled (82965601877875611/500000000000000000:ℚ) (716817282198,719621130888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19200397070057,19259015807426), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19365127269176,19425024362827)⟩,⟨powerIntervalFromScaled (101141763280174389/500000000000000000:ℚ) (958612307869,961947686021), powerIntervalFromScaled (243167530553127451/1000000000000000000:ℚ) (1255872576269,1259738129879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26845079961224,26969242140202)⟩,⟨powerIntervalFromScaled (498464888156372549/1000000000000000000:ℚ) (3600330055678,3605782189824), powerIntervalFromScaled (276069125588575611/500000000000000000:ℚ) (4183207819690,4188611534558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (303504365621/205579776000:ℚ) (23017330052732,23107171665988), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23198731630380,23290135632978)⟩,⟨powerIntervalFromScaled (1881655151277599/15625000000000000:ℚ) (447867880897,449933073520), powerIntervalFromScaled (6648754191895611/40000000000000000:ℚ) (718641337683,721449605296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19365127269176,19425024362827), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121)⟩,⟨powerIntervalFromScaled (8144607295532389/40000000000000000:ℚ) (967886093558,971239887682), powerIntervalFromScaled (3824911698028651/15625000000000000:ℚ) (1268219887230,1272105009989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26845079961224,26969242140202), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659)⟩,⟨powerIntervalFromScaled (7862514383296349/15625000000000000:ℚ) (3650633728148,3656086895393), powerIntervalFromScaled (22291343226619611/40000000000000000:ℚ) (4240531449608,4245923613015)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23198731630380,23290135632978), powerIntervalFromScaled (305735153747/205579776000:ℚ) (23380892001039,23473871655912)⟩,⟨powerIntervalFromScaled (12029907963377743/100000000000000000:ℚ) (447175843595,449238874141), powerIntervalFromScaled (16641454661119619/100000000000000000:ℚ) (719883103968,722694375926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19696837723391,19759328957124)⟩,⟨powerIntervalFromScaled (20503972326760381/100000000000000000:ℚ) (977838161657,981211572024), powerIntervalFromScaled (24651334862702257/100000000000000000:ℚ) (1281308571517,1285214243725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27304916529485,27433382693324)⟩,⟨powerIntervalFromScaled (50787373583507743/100000000000000000:ℚ) (3700483254343,3705936432391), powerIntervalFromScaled (56236565035239619/100000000000000000:ℚ) (4297393616374,4302773187466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (305735153747/205579776000:ℚ) (23380892001039,23473871655912), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23563811553073,23658380158175)⟩,⟨powerIntervalFromScaled (120080751016133199/1000000000000000000:ℚ) (445985538441,448044846487), powerIntervalFromScaled (83259057972293997/500000000000000000:ℚ) (720540581459,723353442839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19696837723391,19759328957124), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19863818812157,19927625904118)⟩,⟨powerIntervalFromScaled (103278654730556003/500000000000000000:ℚ) (988475858591,991870070440), powerIntervalFromScaled (248324676748666801/1000000000000000000:ℚ) (1295146474205,1299073656471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27304916529485,27433382693324), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526)⟩,⟨powerIntervalFromScaled (512483203860733199/1000000000000000000:ℚ) (3749867436787,3755319644654), powerIntervalFromScaled (283692158789843997/500000000000000000:ℚ) (4353782539194,4359148522345)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23563811553073,23658380158175), powerIntervalFromScaled (307965941873/205579776000:ℚ) (23747490673630,23843661561843)⟩,⟨powerIntervalFromScaled (23954159172857459/200000000000000000:ℚ) (444297431337,446351451984), powerIntervalFromScaled (166529400818397071/1000000000000000000:ℚ) (720612231496,723425266033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19863818812157,19927625904118), powerIntervalFromScaled (1115394063/806195200:ℚ) (20031551028780,20096686553867)⟩,⟨powerIntervalFromScaled (208168099979202929/1000000000000000000:ℚ) (999806902537,1003223084835), powerIntervalFromScaled (50045695645462541/200000000000000000:ℚ) (1309741764137,1313691396129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526), powerIntervalFromScaled (649651937/403097600:ℚ) (27768915826900,27901761962481)⟩,⟨powerIntervalFromScaled (103405839098497459/200000000000000000:ℚ) (3798775283378,3804225580909), powerIntervalFromScaled (572339440882197071/1000000000000000000:ℚ) (4409686637583,4415038081915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (307965941873/205579776000:ℚ) (23747490673630,23843661561843), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23931929748649,24029716287688)⟩,⟨powerIntervalFromScaled (59684533681387231/500000000000000000:ℚ) (442112535674,444159698752), powerIntervalFromScaled (83224120253534371/500000000000000000:ℚ) (720096978140,722908767227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20031551028780,20096686553867), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (104936126299615629/500000000000000000:ℚ) (1011839378451,1015278682642), powerIntervalFromScaled (126112448561112769/500000000000000000:ℚ) (1325102929516,1329075928697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27768915826900,27901761962481), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (260755791344887231/500000000000000000:ℚ) (3847196003453,3852643490837), powerIntervalFromScaled (288615439984734371/500000000000000000:ℚ) (4465094527674,4470430526572)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T13Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T13Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T13Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T13Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T13Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T13Pack4Fast.wy smallRowParametersB4T13Pack4Fast.wz smallRowParametersB4T13Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T14Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7915779273129/8000000000000:ℚ),(6830299273129/8000000000000:ℚ),(-226951/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458137985980009753/500000000000000000:ℚ) (8795926210321,8797597952266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (441643947346759753/500000000000000000:ℚ) (8335207722669,8337456305353)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871), powerIntervalFromScaled (1776981197/6424368000:ℚ) (630932222129,639093180596)⟩,⟨powerIntervalFromScaled (403965306437686957/500000000000000000:ℚ) (7312921582295,7316312268848), powerIntervalFromScaled (241771722064061227/250000000000000000:ℚ) (9520805004966,9521497558203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815)⟩,⟨powerIntervalFromScaled (352108937376736957/500000000000000000:ℚ) (5977810062546,5982367816676), powerIntervalFromScaled (221980034976561227/250000000000000000:ℚ) (8399425148058,8401595541085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121), powerIntervalFromScaled (837540147/2141456000:ℚ) (1328732104743,1341264604142)⟩,⟨powerIntervalFromScaled (368856735260386957/500000000000000000:ℚ) (6399602515455,6403835076609), powerIntervalFromScaled (230241073714286227/250000000000000000:ℚ) (8862042288624,8863628275973)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (630932222129,639093180596), powerIntervalFromScaled (1401204777/4282912000:ℚ) (905189035919,915359430779)⟩,⟨powerIntervalFromScaled (56119968404549341/62500000000000000:ℚ) (8538581311639,8540579786265), powerIntervalFromScaled (972101986686400251/1000000000000000000:ℚ) (9593336881596,9593926856711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2040331883158,2055471739033)⟩,⟨powerIntervalFromScaled (48994266477961841/62500000000000000:ℚ) (6996107554971,6999810545621), powerIntervalFromScaled (868966304300200251/1000000000000000000:ℚ) (8137661776398,8140146272442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1328732104743,1341264604142), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1725675382997,1739835272686)⟩,⟨powerIntervalFromScaled (50966994392630591/62500000000000000:ℚ) (7413296069562,7416583530892), powerIntervalFromScaled (902321998425000251/1000000000000000000:ℚ) (8600079276200,8602000701792)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (905189035919,915359430779), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296)⟩,⟨powerIntervalFromScaled (227404530156525363/250000000000000000:ℚ) (8702306701473,8704098611927), powerIntervalFromScaled (979923039855350551/1000000000000000000:ℚ) (9706799665186,9707227551048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2040331883158,2055471739033), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020)⟩,⟨powerIntervalFromScaled (196624221888425363/250000000000000000:ℚ) (7030031849000,7033702396654), powerIntervalFromScaled (866408755131450551/1000000000000000000:ℚ) (8102543138980,8105068836520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1725675382997,1739835272686), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2178527559714,2194023978927)⟩,⟨powerIntervalFromScaled (203677668965750363/250000000000000000:ℚ) (7403144296921,7406442290213), powerIntervalFromScaled (897874405147550551/1000000000000000000:ℚ) (8537952192592,8539951452046)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261)⟩,⟨powerIntervalFromScaled (453373872566148207/500000000000000000:ℚ) (8662043400896,8663886535420), powerIntervalFromScaled (973559245283797189/1000000000000000000:ℚ) (9614445626489,9615005595927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353)⟩,⟨powerIntervalFromScaled (387881426811548207/500000000000000000:ℚ) (6889702450585,6893505615452), powerIntervalFromScaled (850841708907897189/1000000000000000000:ℚ) (7889833224170,7892603626213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2178527559714,2194023978927), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2688206577242,2704682565114)⟩,⟨powerIntervalFromScaled (399587266923498207/500000000000000000:ℚ) (7196926608894,7200434043649), powerIntervalFromScaled (878995248902497189/1000000000000000000:ℚ) (8275838516984,8278158735201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956)⟩,⟨powerIntervalFromScaled (444747193533438609/500000000000000000:ℚ) (8421284851228,8423428462393), powerIntervalFromScaled (476635850769560807/500000000000000000:ℚ) (9321909426129,9322879054711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392)⟩,⟨powerIntervalFromScaled (375970815911638609/500000000000000000:ℚ) (6581520640082,6585600080320), powerIntervalFromScaled (411294118398510807/500000000000000000:ℚ) (7508412887235,7511600674072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2688206577242,2704682565114), powerIntervalFromScaled (762384863/1284873600:ℚ) (3255553201673,3272590447063)⟩,⟨powerIntervalFromScaled (384534163478088609/500000000000000000:ℚ) (6802640307794,6806523629257), powerIntervalFromScaled (422985316456510807/500000000000000000:ℚ) (7823645426618,7826490251735)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (461187244448512769/500000000000000000:ℚ) (8881960075352,8883520085442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (392507737392562769/500000000000000000:ℚ) (7010611322012,7014300471921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3255553201673,3272590447063), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (401067339916462769/500000000000000000:ℚ) (7236074636030,7239542975624)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (51477517/75580800:ℚ) (4379183345080,4396034248942)⟩,⟨powerIntervalFromScaled (3440432875529/5000000000000:ℚ) (5777971125292,5782667752210), powerIntervalFromScaled (830888812529628719/1000000000000000000:ℚ) (7619845069280,7622913818133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5882235786316,5896771845954)⟩,⟨powerIntervalFromScaled (2690064077023/5000000000000:ℚ) (4027121937236,4032551161506), powerIntervalFromScaled (684229670274228719/1000000000000000000:ℚ) (5730512257886,5735240374689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (5111228189/6424368000:ℚ) (6116372813450,6130374423746)⟩,⟨powerIntervalFromScaled (2573262788127/5000000000000:ℚ) (3773181154130,3778632568462), powerIntervalFromScaled (684229670274228719/1000000000000000000:ℚ) (5730512257886,5735240374689)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4379183345080,4396034248942), powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186)⟩,⟨powerIntervalFromScaled (274705088872089193/500000000000000000:ℚ) (4152915575677,4158324926020), powerIntervalFromScaled (373909437566801793/500000000000000000:ℚ) (6528641004714,6532765730340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5882235786316,5896771845954), powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603)⟩,⟨powerIntervalFromScaled (200887152201239193/500000000000000000:ℚ) (2623778031412,2628983211165), powerIntervalFromScaled (298756815505001793/500000000000000000:ℚ) (4697182686901,4702443066905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5111228189/6424368000:ℚ) (6116372813450,6130374423746), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832)⟩,⟨powerIntervalFromScaled (174327311389789193/500000000000000000:ℚ) (2130892376358,2135777917889), powerIntervalFromScaled (287049964148301793/500000000000000000:ℚ) (4429603214119,4434949224549)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7659026894696,7668533551014)⟩,⟨powerIntervalFromScaled (418084701451349449/1000000000000000000:ℚ) (2781537798232,2786814910551), powerIntervalFromScaled (42262270653575659/62500000000000000:ℚ) (5632063989854,5636855568153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9055559881761,9059739299114)⟩,⟨powerIntervalFromScaled (278964126641349449/1000000000000000000:ℚ) (1536239073061,1540507704012), powerIntervalFromScaled (33009655673450659/62500000000000000:ℚ) (3919313752843,3924755384776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832), powerIntervalFromScaled (2136844021/2141456000:ℚ) (9953753535330,9953968139333)⟩,⟨powerIntervalFromScaled (189541242619449449/1000000000000000000:ℚ) (871328860148,874484199700), powerIntervalFromScaled (29678329813069409/62500000000000000:ℚ) (3352887568639,3358319177200)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7659026894696,7668533551014), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (74383211576313773/250000000000000000:ℚ) (1688586045032,1693040847690), powerIntervalFromScaled (308818689797713043/500000000000000000:ℚ) (4931119430561,4936286400949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9055559881761,9059739299114), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621)⟩,⟨powerIntervalFromScaled (43182760309213773/250000000000000000:ℚ) (760328753892,763236172475), powerIntervalFromScaled (238992040444463043/500000000000000000:ℚ) (3385373775923,3390809580526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2136844021/2141456000:ℚ) (9953753535330,9953968139333), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (9905843890813773/250000000000000000:ℚ) (87657404405,88274623901), powerIntervalFromScaled (194082357766013043/500000000000000000:ℚ) (2494407954520,2499543688215)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885)⟩,⟨powerIntervalFromScaled (94336001228390247/500000000000000000:ℚ) (865471956785,868614764497), powerIntervalFromScaled (573250505298211923/1000000000000000000:ℚ) (4419990035221,4425338685038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453)⟩,⟨powerIntervalFromScaled (42447215399990247/500000000000000000:ℚ) (268136207763,269577399954), powerIntervalFromScaled (448743405627111923/1000000000000000000:ℚ) (3085889422191,3091268448787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (453519761/377904000:ℚ) (14774728677992,14801702175507)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (316345082401611923/1000000000000000000:ℚ) (1847530014422,1852157321481)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13141029974088,13157814183049)⟩,⟨powerIntervalFromScaled (222426167818343823/1000000000000000000:ℚ) (1101875564383,1105481310688), powerIntervalFromScaled (55167358225428673/125000000000000000:ℚ) (3011465302208,3016823693038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905)⟩,⟨powerIntervalFromScaled (131711150332743823/1000000000000000000:ℚ) (510776852572,513032237390), powerIntervalFromScaled (42268633120441173/125000000000000000:ℚ) (2037348338249,2042155200862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14774728677992,14801702175507), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16138887724446,16175025434587)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19498427516478673/125000000000000000:ℚ) (654679329964,657328407027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13141029974088,13157814183049), powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084)⟩,⟨powerIntervalFromScaled (37332753367907973/200000000000000000:ℚ) (851988767802,855102501645), powerIntervalFromScaled (84574497761246453/200000000000000000:ℚ) (2828400738450,2833696629055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370)⟩,⟨powerIntervalFromScaled (22136795522187973/200000000000000000:ℚ) (395726735431,397624391316), powerIntervalFromScaled (66541743214986453/200000000000000000:ℚ) (1989434670588,1994198785261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16138887724446,16175025434587), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17567397188826,17613712901055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25960508871512027/200000000000000000:ℚ) (499953442568,502176967087)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15771522479063,15805136915596)⟩,⟨powerIntervalFromScaled (3094230167565343/20000000000000000:ℚ) (646837027768,649465965423), powerIntervalFromScaled (204189306846524693/500000000000000000:ℚ) (2687303541095,2692539330681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078)⟩,⟨powerIntervalFromScaled (1903115034601343/20000000000000000:ℚ) (317006555249,318631386688), powerIntervalFromScaled (166445320876374693/500000000000000000:ℚ) (1991031030656,1995796596906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17567397188826,17613712901055), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19060615193643,19118154398837)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3531804798916657/20000000000000000:ℚ) (785383866161,788349231510)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15771522479063,15805136915596), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800)⟩,⟨powerIntervalFromScaled (126664065786463693/1000000000000000000:ℚ) (482317027764,484487887633), powerIntervalFromScaled (49741853908314407/125000000000000000:ℚ) (2587070090948,2592256547294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078), powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214)⟩,⟨powerIntervalFromScaled (85236553745063693/1000000000000000000:ℚ) (269723229149,271170580945), powerIntervalFromScaled (42348408981726907/125000000000000000:ℚ) (2042992843309,2047804631109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19060615193643,19118154398837), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20618888082119,20688727076544)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (219560360387936307/1000000000000000000:ℚ) (1081107444342,1084675801063)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17912890050173,17961751237411)⟩,⟨powerIntervalFromScaled (88890584727788029/500000000000000000:ℚ) (793167818652,796150943100), powerIntervalFromScaled (20179803672362821/62500000000000000:ℚ) (1903771929781,1908455325546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304)⟩,⟨powerIntervalFromScaled (73030746083138029/500000000000000000:ℚ) (594472638070,596963395520), powerIntervalFromScaled (17609280650569071/62500000000000000:ℚ) (1558789881744,1563087432151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20618888082119,20688727076544), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21422525319511,21498927215448)⟩,⟨powerIntervalFromScaled (1294735166030929/62500000000000000:ℚ) (33847426874,34133834506), powerIntervalFromScaled (87968214174061971/500000000000000000:ℚ) (781120941315,784076532328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17912890050173,17961751237411), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147)⟩,⟨powerIntervalFromScaled (168926172322892747/1000000000000000000:ℚ) (735881122075,738730817336), powerIntervalFromScaled (159309918231651539/500000000000000000:ℚ) (1867055814925,1871702878405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321)⟩,⟨powerIntervalFromScaled (147345864805492747/1000000000000000000:ℚ) (602158507903,604669962109), powerIntervalFromScaled (143567431745851539/500000000000000000:ℚ) (1602710388286,1607062880261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21422525319511,21498927215448), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22242551225563,22325796271752)⟩,⟨powerIntervalFromScaled (16171845235248461/500000000000000000:ℚ) (65077304941,65564453098), powerIntervalFromScaled (192305372537607253/1000000000000000000:ℚ) (890036808505,893231787336)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19421383554065,19481718727969)⟩,⟨powerIntervalFromScaled (2013790796033363/12500000000000000:ℚ) (686423822309,689153012397), powerIntervalFromScaled (4928210278903651/15625000000000000:ℚ) (1839483663149,1844102739976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121)⟩,⟨powerIntervalFromScaled (1876195129593363/12500000000000000:ℚ) (618718669454,621274224606), powerIntervalFromScaled (9187144134441677/31250000000000000:ℚ) (1659154466596,1663574951591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22242551225563,22325796271752), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23079006126288,23169378194572)⟩,⟨powerIntervalFromScaled (1342126467652073/31250000000000000:ℚ) (98657915013,99335195144), powerIntervalFromScaled (2595783537220387/12500000000000000:ℚ) (996247139129,999656439821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19421383554065,19481718727969), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (15432148331750381/100000000000000000:ℚ) (644445779632,647068548433), powerIntervalFromScaled (156620822296862769/500000000000000000:ℚ) (1820996731252,1825596700595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (15432148331750381/100000000000000000:ℚ) (644445779632,647068548433), powerIntervalFromScaled (151159632611512769/500000000000000000:ℚ) (1728593372798,1733093607167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23079006126288,23169378194572), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23931929748649,24029716287688)⟩,⟨powerIntervalFromScaled (26260306314287231/500000000000000000:ℚ) (132541855612,133393397373), powerIntervalFromScaled (22199900978879619/100000000000000000:ℚ) (1098772032993,1102372229085)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T14Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T14Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (415781385875159753/500000000000000000:ℚ) (7628915648279,7631974600836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (432067036322409753/500000000000000000:ℚ) (8071349318421,8073911423998)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515)⟩,⟨powerIntervalFromScaled (273384865841736957/500000000000000000:ℚ) (4123663194699,4129077676505), powerIntervalFromScaled (186670256209086227/250000000000000000:ℚ) (6514070556725,6518207649104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815)⟩,⟨powerIntervalFromScaled (352108937376736957/500000000000000000:ℚ) (5977810062546,5982367816676), powerIntervalFromScaled (221980034976561227/250000000000000000:ℚ) (8399425148058,8401595541085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2749949787003,2766511982845)⟩,⟨powerIntervalFromScaled (297594366325236957/500000000000000000:ℚ) (4670390127071,4675660119944), powerIntervalFromScaled (200232487176786227/250000000000000000:ℚ) (7220133866480,7223618163239)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347)⟩,⟨powerIntervalFromScaled (38766315325999341/62500000000000000:ℚ) (4961885131102,4967038577063), powerIntervalFromScaled (711827479702700251/1000000000000000000:ℚ) (6072828098366,6077316332743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2040331883158,2055471739033)⟩,⟨powerIntervalFromScaled (48994266477961841/62500000000000000:ℚ) (6996107554971,6999810545621), powerIntervalFromScaled (868966304300200251/1000000000000000000:ℚ) (8137661776398,8140146272442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2749949787003,2766511982845), powerIntervalFromScaled (894817157/1511616000:ℚ) (3239138873614,3256166770460)⟩,⟨powerIntervalFromScaled (41489922531543091/62500000000000000:ℚ) (5481687730419,5486571310959), powerIntervalFromScaled (760200230199000251/1000000000000000000:ℚ) (6687855388398,6691841866603)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347), powerIntervalFromScaled (331943657/513949440:ℚ) (3906695396151,3923811276607)⟩,⟨powerIntervalFromScaled (160432986523750363/250000000000000000:ℚ) (5215933010547,5220964141180), powerIntervalFromScaled (343232314622562091/500000000000000000:ℚ) (5757998039849,5762707989896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2040331883158,2055471739033), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2244951173531,2260604262225)⟩,⟨powerIntervalFromScaled (202013161883300363/250000000000000000:ℚ) (7314542389061,7317931424893), powerIntervalFromScaled (424955388682062091/500000000000000000:ℚ) (7877170078144,7879954782684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3239138873614,3256166770460), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3499849942882,3516981829963)⟩,⟨powerIntervalFromScaled (170603722689850363/250000000000000000:ℚ) (5708224727634,5712967432167), powerIntervalFromScaled (365015039159262091/500000000000000000:ℚ) (6302042002029,6306353540722)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3906695396151,3923811276607), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (636680885713511359/1000000000000000000:ℚ) (5155805080985,5160866850091), powerIntervalFromScaled (679772403832150551/1000000000000000000:ℚ) (5675821526204,5680585209500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2244951173531,2260604262225), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020)⟩,⟨powerIntervalFromScaled (805386344197511359/1000000000000000000:ℚ) (7279155874426,7282580828798), powerIntervalFromScaled (845946826094150551/1000000000000000000:ℚ) (7823322377723,7826167564058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3499849942882,3516981829963), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3771383718752,3788527865656)⟩,⟨powerIntervalFromScaled (674149743833911359/1000000000000000000:ℚ) (5607070126564,5611877412630), powerIntervalFromScaled (720456949159050551/1000000000000000000:ℚ) (6181156408484,6185562701991)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258)⟩,⟨powerIntervalFromScaled (314311960216298207/500000000000000000:ℚ) (5060355690239,5065463958968), powerIntervalFromScaled (26804331153544969/40000000000000000:ℚ) (5557818006829,5562655762708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020), powerIntervalFromScaled (371798021/685265920:ℚ) (2685734456612,2702206856296)⟩,⟨powerIntervalFromScaled (399711052364398207/500000000000000000:ℚ) (7200198149438,7203702329114), powerIntervalFromScaled (33548893599852969/40000000000000000:ℚ) (7725485578206,7728439248920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3771383718752,3788527865656), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4053796778691,4070857226610)⟩,⟨powerIntervalFromScaled (331278533848698207/500000000000000000:ℚ) (5466165451488,5471058183866), powerIntervalFromScaled (28303610563484969/40000000000000000:ℚ) (6019860826744,6024388088185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701)⟩,⟨powerIntervalFromScaled (308797524562816341/500000000000000000:ℚ) (4930623553569,4935790739620), powerIntervalFromScaled (657513051505297189/1000000000000000000:ℚ) (5405214905542,5410142941048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2685734456612,2702206856296), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353)⟩,⟨powerIntervalFromScaled (395095387180216341/500000000000000000:ℚ) (7078531169604,7082154915198), powerIntervalFromScaled (828274559212697189/1000000000000000000:ℚ) (7584693297869,7587799859806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4053796778691,4070857226610), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4347144080111,4364020745531)⟩,⟨powerIntervalFromScaled (323834318271316341/500000000000000000:ℚ) (5286886668175,5291880324951), powerIntervalFromScaled (691468327004797189/1000000000000000000:ℚ) (5819685705710,5824354177531)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701), powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886)⟩,⟨powerIntervalFromScaled (288324155386938609/500000000000000000:ℚ) (4458483909807,4463821805214), powerIntervalFromScaled (324987435240810807/500000000000000000:ℚ) (5314532350214,5319511023341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392)⟩,⟨powerIntervalFromScaled (375970815911638609/500000000000000000:ℚ) (6581520640082,6585600080320), powerIntervalFromScaled (411294118398510807/500000000000000000:ℚ) (7508412887235,7511600674072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4347144080111,4364020745531), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4966853714170,4983046549570)⟩,⟨powerIntervalFromScaled (299011358352738609/500000000000000000:ℚ) (4703055995700,4708314238142), powerIntervalFromScaled (340038441313060807/500000000000000000:ℚ) (5679552168162,5684313450053)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (304799004752612769/500000000000000000:ℚ) (4837228427112,4842434906716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (392507737392562769/500000000000000000:ℚ) (7010611322012,7014300471921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4966853714170,4983046549570), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (315502314291612769/500000000000000000:ℚ) (5088500352042,5093595184547)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7624436260782,7634060705728)⟩,⟨powerIntervalFromScaled (56919363973/156250000000:ℚ) (2272508095233,2277501244850), powerIntervalFromScaled (506885404686828719/1000000000000000000:ℚ) (3689921806235,3695375065497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5882235786316,5896771845954)⟩,⟨powerIntervalFromScaled (2690064077023/5000000000000:ℚ) (4027121937236,4032551161506), powerIntervalFromScaled (684229670274228719/1000000000000000000:ℚ) (5730512257886,5735240374689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2301965011/2569747200:ℚ) (7893105013940,7901795716320)⟩,⟨powerIntervalFromScaled (21094401773/62500000000:ℚ) (2031705013695,2036506928973), powerIntervalFromScaled (506885404686828719/1000000000000000000:ℚ) (3689921806235,3695375065497)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7624436260782,7634060705728), powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895)⟩,⟨powerIntervalFromScaled (118249858986639193/500000000000000000:ℚ) (1205669061012,1209453173540), powerIntervalFromScaled (211646791781701793/500000000000000000:ℚ) (2832534336405,2837831827869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5882235786316,5896771845954), powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603)⟩,⟨powerIntervalFromScaled (200887152201239193/500000000000000000:ℚ) (2623778031412,2628983211165), powerIntervalFromScaled (298756815505001793/500000000000000000:ℚ) (4697182686901,4702443066905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2301965011/2569747200:ℚ) (7893105013940,7901795716320), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9629723440016,9631413519057)⟩,⟨powerIntervalFromScaled (88723678728539193/500000000000000000:ℚ) (790983547694,793961700219), powerIntervalFromScaled (198213354123801793/500000000000000000:ℚ) (2572696545944,2577875461156)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717)⟩,⟨powerIntervalFromScaled (127153032881049449/1000000000000000000:ℚ) (485051452326,487230539437), powerIntervalFromScaled (22641339880781909/62500000000000000:ℚ) (2254019509727,2258999371091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9055559881761,9059739299114)⟩,⟨powerIntervalFromScaled (278964126641349449/1000000000000000000:ℚ) (1536239073061,1540507704012), powerIntervalFromScaled (33009655673450659/62500000000000000:ℚ) (3919313752843,3924755384776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9629723440016,9631413519057), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11544411927929,11552162037600)⟩,⟨powerIntervalFromScaled (29721852792749449/1000000000000000000:ℚ) (57485714598,57926676679), powerIntervalFromScaled (18934513652981909/62500000000000000:ℚ) (1733906213885,1738412377456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (9905843890813773/250000000000000000:ℚ) (87657404405,88274623901), powerIntervalFromScaled (163015698406563043/500000000000000000:ℚ) (1931125762346,1935835542363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9055559881761,9059739299114), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621)⟩,⟨powerIntervalFromScaled (43182760309213773/250000000000000000:ℚ) (760328753892,763236172475), powerIntervalFromScaled (238992040444463043/500000000000000000:ℚ) (3385373775923,3390809580526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11544411927929,11552162037600), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (114549438136063043/500000000000000000:ℚ) (1150716305199,1154407710899)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254)⟩,⟨powerIntervalFromScaled (34151589609940247/500000000000000000:ℚ) (194888917067,196029041214), powerIntervalFromScaled (233087526753723541/1000000000000000000:ℚ) (1180231441898,1183973112983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621), powerIntervalFromScaled (371798021/342632960:ℚ) (11910302236430,11920035852557)⟩,⟨powerIntervalFromScaled (94884599144790247/500000000000000000:ℚ) (872866896648,876025517386), powerIntervalFromScaled (365485849979223541/1000000000000000000:ℚ) (2283518202008,2288519158848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14762494862149,14789388777083)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48583047081509753/500000000000000000:ℚ) (326881840681,328542359152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778)⟩,⟨powerIntervalFromScaled (49697119893403571/1000000000000000000:ℚ) (122219415478,123019412588), powerIntervalFromScaled (228336713117511923/1000000000000000000:ℚ) (1145103612950,1148785333776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11910302236430,11920035852557), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453)⟩,⟨powerIntervalFromScaled (158117040725903571/1000000000000000000:ℚ) (667835726698,670518277516), powerIntervalFromScaled (349111351382811923/1000000000000000000:ℚ) (2134989443168,2139878289551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14762494862149,14789388777083), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15929157224935,15963849509264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (141389557455196429/1000000000000000000:ℚ) (566782052897,569197006404)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351)⟩,⟨powerIntervalFromScaled (85748433388143823/1000000000000000000:ℚ) (272103270480,273559833775), powerIntervalFromScaled (91229249736414603/500000000000000000:ℚ) (823974322265,827026629734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13492031111582,13510927762094)⟩,⟨powerIntervalFromScaled (187114809913843823/1000000000000000000:ℚ) (855011173438,858131451877), powerIntervalFromScaled (145111672743714603/500000000000000000:ℚ) (1628068567861,1632451965147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15929157224935,15963849509264), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16530242368439,16569111391975)⟩,⟨powerIntervalFromScaled (3690577019285397/500000000000000000:ℚ) (7445959265,7525825797), powerIntervalFromScaled (118703553074256177/1000000000000000000:ℚ) (438500536598,440536327741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849)⟩,⟨powerIntervalFromScaled (20789123639686261/250000000000000000:ℚ) (260120607254,261530473846), powerIntervalFromScaled (22940067361916173/125000000000000000:ℚ) (831021183412,834089073554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13492031111582,13510927762094), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905)⟩,⟨powerIntervalFromScaled (44278421388286261/250000000000000000:ℚ) (788802111487,791775289605), powerIntervalFromScaled (35532147096603673/125000000000000000:ℚ) (1579197360781,1583520664740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16530242368439,16569111391975), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17143201952376,17186436147519)⟩,⟨powerIntervalFromScaled (2445493614108827/125000000000000000:ℚ) (31122302267,31389553208), powerIntervalFromScaled (33758373352063739/250000000000000000:ℚ) (529792440532,532102979651)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086)⟩,⟨powerIntervalFromScaled (16457031427867973/200000000000000000:ℚ) (256131145626,257525284877), powerIntervalFromScaled (186310782308985803/1000000000000000000:ℚ) (849625823952,852734430088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14605052704883,14630926707371)⟩,⟨powerIntervalFromScaled (33695215002167973/200000000000000000:ℚ) (733005959297,735848787518), powerIntervalFromScaled (279668517446185803/1000000000000000000:ℚ) (1541934103194,1546210083584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17143201952376,17186436147519), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17768064296214,17815854602286)⟩,⟨powerIntervalFromScaled (30384907651314197/1000000000000000000:ℚ) (59377179744,59829781772), powerIntervalFromScaled (30003342896132027/200000000000000000:ℚ) (618241533524,620795827324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925)⟩,⟨powerIntervalFromScaled (83150456530056999/1000000000000000000:ℚ) (260092894335,261502651992), powerIntervalFromScaled (38168681696326453/200000000000000000:ℚ) (880126299124,883300352597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14605052704883,14630926707371), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370)⟩,⟨powerIntervalFromScaled (161216595485556999/1000000000000000000:ℚ) (687132464569,689863417786), powerIntervalFromScaled (55294043145346453/200000000000000000:ℚ) (1516129737348,1520372165909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17768064296214,17815854602286), powerIntervalFromScaled (100510561/75580800:ℚ) (18404857311453,18457397143710)⟩,⟨powerIntervalFromScaled (7966188681273547/200000000000000000:ℚ) (88332000497,88952959861), powerIntervalFromScaled (163638350748443001/1000000000000000000:ℚ) (702330743789,705099251478)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806)⟩,⟨powerIntervalFromScaled (1715355443145343/20000000000000000:ℚ) (272193318705,273650229905), powerIntervalFromScaled (197132033666283207/1000000000000000000:ℚ) (923005933744,926269355733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15765188365953,15798759646594)⟩,⟨powerIntervalFromScaled (3106984705569343/20000000000000000:ℚ) (650753009193,653392020820), powerIntervalFromScaled (274674583527583207/1000000000000000000:ℚ) (1501703237563,1505926625042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18404857311453,18457397143710), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19053608514131,19111093733654)⟩,⟨powerIntervalFromScaled (47889513363316793/1000000000000000000:ℚ) (115752489879,116519539782), powerIntervalFromScaled (3517683468550657/20000000000000000:ℚ) (780780552378,783735361437)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16710120490236,16750259594553)⟩,⟨powerIntervalFromScaled (115930894618741069/1000000000000000000:ℚ) (423554292882,425542553510), powerIntervalFromScaled (87878203007549343/500000000000000000:ℚ) (779948473549,782901370196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15765188365953,15798759646594), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16062611695271,16098222231728)⟩,⟨powerIntervalFromScaled (181134630901241069/1000000000000000000:ℚ) (815216976343,818249793987), powerIntervalFromScaled (122430044925049343/500000000000000000:ℚ) (1268719661352,1272605572432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19053608514131,19111093733654), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19382476929333,19442509046690)⟩,⟨powerIntervalFromScaled (41990962483850657/500000000000000000:ℚ) (263917944903,265342696896), powerIntervalFromScaled (153294050594958931/1000000000000000000:ℚ) (638160098158,640766588421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16710120490236,16750259594553), powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993)⟩,⟨powerIntervalFromScaled (119000667361058241/1000000000000000000:ℚ) (440111922703,442152792537), powerIntervalFromScaled (89900113491774693/500000000000000000:ℚ) (806420155340,809433254696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16062611695271,16098222231728), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078)⟩,⟨powerIntervalFromScaled (179736192652558241/1000000000000000000:ℚ) (805998785208,809010936490), powerIntervalFromScaled (122275553240024693/500000000000000000:ℚ) (1266371269554,1270253473849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19382476929333,19442509046690), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19714345036747,19776973921175)⟩,⟨powerIntervalFromScaled (43717708463075307/500000000000000000:ℚ) (279994035662,281480918699), powerIntervalFromScaled (157891751257141759/1000000000000000000:ℚ) (666439991285,669119009325)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17224128642014,17267946943149)⟩,⟨powerIntervalFromScaled (122517652951563693/1000000000000000000:ℚ) (459328380488,461429149042), powerIntervalFromScaled (184289276194333943/1000000000000000000:ℚ) (836133829935,839212970064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16666351093525,16706180308907)⟩,⟨powerIntervalFromScaled (178694316375763693/1000000000000000000:ℚ) (799152709895,802149411698), powerIntervalFromScaled (244598230438433943/1000000000000000000:ℚ) (1266729340107,1270612110011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19714345036747,19776973921175), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20049216169874,20114491988237)⟩,⟨powerIntervalFromScaled (90536465917266057/1000000000000000000:ℚ) (294684912661,296227370390), powerIntervalFromScaled (162136851557236307/1000000000000000000:ℚ) (692895264365,695640515443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17224128642014,17267946943149), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581)⟩,⟨powerIntervalFromScaled (7905221722592727/62500000000000000:ℚ) (481308770347,483476590800), powerIntervalFromScaled (47306272431542807/250000000000000000:ℚ) (869197179829,872347965074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16666351093525,16706180308907), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16972674323541,17014683594918)⟩,⟨powerIntervalFromScaled (11125658314236477/62500000000000000:ℚ) (794669751471,797656289493), powerIntervalFromScaled (61250711143767807/250000000000000000:ℚ) (1269805119742,1273692741968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20049216169874,20114491988237), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20387093639637,20455066854698)⟩,⟨powerIntervalFromScaled (23320915764957193/250000000000000000:ℚ) (307897622456,309489131072), powerIntervalFromScaled (10376737059388523/62500000000000000:ℚ) (717429609860,720234942731)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17746440581451,17794071471562)⟩,⟨powerIntervalFromScaled (65450008783757593/500000000000000000:ℚ) (506168025118,508409885252), powerIntervalFromScaled (194609176861187201/1000000000000000000:ℚ) (905725595264,908953365694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16972674323541,17014683594918), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17281971304378,17326208194710)⟩,⟨powerIntervalFromScaled (88843172626357593/500000000000000000:ℚ) (792547149343,795528861908), powerIntervalFromScaled (245766306346987201/1000000000000000000:ℚ) (1275615238699,1279511996777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20387093639637,20455066854698), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20727980734711,20798702103422)⟩,⟨powerIntervalFromScaled (95675625262612799/1000000000000000000:ℚ) (319551042420,321185112231), powerIntervalFromScaled (84781522809242407/500000000000000000:ℚ) (739955504292,742814902258)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17746440581451,17794071471562), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249)⟩,⟨powerIntervalFromScaled (33942175153199511/250000000000000000:ℚ) (534030250415,536352941742), powerIntervalFromScaled (25055377628464407/125000000000000000:ℚ) (945841753272,949151553326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17281971304378,17326208194710), powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214)⟩,⟨powerIntervalFromScaled (44430807104074511/250000000000000000:ℚ) (792788548725,795770810505), powerIntervalFromScaled (30861243591876907/125000000000000000:ℚ) (1284181762885,1288091919428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20727980734711,20798702103422), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21071880721844,21145401293661)⟩,⟨powerIntervalFromScaled (12213874287285593/125000000000000000:ℚ) (329575092380,331245266103), powerIntervalFromScaled (43185276857100489/250000000000000000:ℚ) (760393769556,763301340075)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18277072553433,18328650865852)⟩,⟨powerIntervalFromScaled (70545603305738029/500000000000000000:ℚ) (565028060728,567438145955), powerIntervalFromScaled (20672808069312713/100000000000000000:ℚ) (989675192067,993071738460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17909500554904,17958336616122)⟩,⟨powerIntervalFromScaled (89061315792238029/500000000000000000:ℚ) (795404131342,798392336919), powerIntervalFromScaled (24837508111162713/100000000000000000:ℚ) (1295532222139,1299460000870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21071880721844,21145401293661), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21418796846166,21495167961390)⟩,⟨powerIntervalFromScaled (9938843592647287/100000000000000000:ℚ) (337910128526,339609977045), powerIntervalFromScaled (87780251471161971/500000000000000000:ℚ) (778673213564,781623176655)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18277072553433,18328650865852), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18545513575373,18599116607795)⟩,⟨powerIntervalFromScaled (73434559350923399/500000000000000000:ℚ) (599301922094,601805701107), powerIntervalFromScaled (13341611888256571/62500000000000000:ℚ) (1037361887178,1040849536177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17909500554904,17958336616122), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304)⟩,⟨powerIntervalFromScaled (89442989225473399/500000000000000000:ℚ) (800410707742,803410254966), powerIntervalFromScaled (15638936879062821/62500000000000000:ℚ) (1309699614918,1313649182427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21418796846166,21495167961390), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21768732331503,21848005619636)⟩,⟨powerIntervalFromScaled (6294164941324679/62500000000000000:ℚ) (344506485701,346229601856), powerIntervalFromScaled (89009891241126601/500000000000000000:ℚ) (794730338304,797717013938)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18545513575373,18599116607795), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18816040610304,18871702604881)⟩,⟨powerIntervalFromScaled (153103994149492747/1000000000000000000:ℚ) (636999513107,639602987681), powerIntervalFromScaled (110328780315117243/500000000000000000:ℚ) (1089043834748,1092626548914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18548966667060,18602595864222)⟩,⟨powerIntervalFromScaled (180014668215392747/1000000000000000000:ℚ) (807831770403,810848043485), powerIntervalFromScaled (126217470089317243/500000000000000000:ℚ) (1326722389959,1330697837194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21768732331503,21848005619636), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22121690380673,22203917758800)⟩,⟨powerIntervalFromScaled (50832157491382757/500000000000000000:ℚ) (349324144008,351064134870), powerIntervalFromScaled (180117521242407253/1000000000000000000:ℚ) (808509106083,811526900714)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18816040610304,18871702604881), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447)⟩,⟨powerIntervalFromScaled (159797365206643203/1000000000000000000:ℚ) (678275113282,680983950727), powerIntervalFromScaled (114152390225101539/500000000000000000:ℚ) (1144868646465,1148549960961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18548966667060,18602595864222), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321)⟩,⟨powerIntervalFromScaled (181510076419243203/1000000000000000000:ℚ) (817697507679,820735859958), powerIntervalFromScaled (127506087387301539/500000000000000000:ℚ) (1346644405934,1350649729403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22121690380673,22203917758800), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22477674175781,22562907846971)⟩,⟨powerIntervalFromScaled (51130098293348461/500000000000000000:ℚ) (352332502866,354082980861), powerIntervalFromScaled (181852318445756797/1000000000000000000:ℚ) (819960756837,823004149196)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19363360616737,19423243965523)⟩,⟨powerIntervalFromScaled (2086884249090863/12500000000000000:ℚ) (723289025180,726108521160), powerIntervalFromScaled (236408816358308747/1000000000000000000:ℚ) (1204989159578,1208772148156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321), powerIntervalFromScaled (371798021/274106368:ℚ) (19200397070057,19259015807426)⟩,⟨powerIntervalFromScaled (2292169446712113/12500000000000000:ℚ) (830044779343,833110515681), powerIntervalFromScaled (257955916617508747/1000000000000000000:ℚ) (1369514870242,1373553952924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22477674175781,22562907846971), powerIntervalFromScaled (151194485779/102789888000:ℚ) (22836686878505,22924979330236)⟩,⟨powerIntervalFromScaled (102493037671291253/1000000000000000000:ℚ) (353510251102,355264824309), powerIntervalFromScaled (2290284956800387/12500000000000000:ℚ) (829043671069,832107197338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19363360616737,19423243965523), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19640157508588,19702203598980)⟩,⟨powerIntervalFromScaled (87282801472524389/500000000000000000:ℚ) (772207034486,775142075213), powerIntervalFromScaled (7655344184929177/31250000000000000:ℚ) (1269563064638,1273450305400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19200397070057,19259015807426), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121)⟩,⟨powerIntervalFromScaled (92803218365474389/500000000000000000:ℚ) (844917055386,848015414141), powerIntervalFromScaled (8164605268304177/31250000000000000:ℚ) (1395388258476,1399464850430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (22836686878505,22924979330236), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23198731630380,23290135632978)⟩,⟨powerIntervalFromScaled (3198800383095823/31250000000000000:ℚ) (352845326034,354597587913), powerIntervalFromScaled (92113800227375611/500000000000000000:ℚ) (835723274307,838801512758)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19640157508588,19702203598980), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19919048254413,19983292027680)⟩,⟨powerIntervalFromScaled (18264341621200381/100000000000000000:ℚ) (825199910229,828254934237), powerIntervalFromScaled (253992698228966801/1000000000000000000:ℚ) (1338752552764,1342746093800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19863818812157,19927625904118)⟩,⟨powerIntervalFromScaled (18821002856820381/100000000000000000:ℚ) (862364320314,865500454843), powerIntervalFromScaled (264947714310566801/1000000000000000000:ℚ) (1424324216212,1428441914891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23198731630380,23290135632978), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23563811553073,23658380158175)⟩,⟨powerIntervalFromScaled (101864713950233199/1000000000000000000:ℚ) (350334958176,352078477013), powerIntervalFromScaled (18486539683749619/100000000000000000:ℚ) (839971980135,843059535307)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19919048254413,19983292027680), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (191185619703402929/1000000000000000000:ℚ) (882442945851,885621905531), powerIntervalFromScaled (131737587279462769/500000000000000000:ℚ) (1412723983561,1416825308549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19863818812157,19927625904118), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (191185619703402929/1000000000000000000:ℚ) (882442945851,885621905531), powerIntervalFromScaled (134499059392262769/500000000000000000:ℚ) (1456387444962,1460549675230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23563811553073,23658380158175), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23931929748649,24029716287688)⟩,⟨powerIntervalFromScaled (50500577653537231/500000000000000000:ℚ) (345985801605,347714109917), powerIntervalFromScaled (185134873402897071/1000000000000000000:ℚ) (841769169745,844860656251)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T14Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T14Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T14Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T14Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T14Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T14Pack4Fast.wy smallRowParametersB4T14Pack4Fast.wz smallRowParametersB4T14Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T15Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8112700273129/8000000000000:ℚ),(7812148273129/8000000000000:ℚ),(-122401/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458137985980009753/500000000000000000:ℚ) (8795926210321,8797597952266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871), powerIntervalFromScaled (1776981197/6424368000:ℚ) (630932222129,639093180596)⟩,⟨powerIntervalFromScaled (403965306437686957/500000000000000000:ℚ) (7312921582295,7316312268848), powerIntervalFromScaled (241771722064061227/250000000000000000:ℚ) (9520805004966,9521497558203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121), powerIntervalFromScaled (232871063/642436800:ℚ) (1128399793966,1139908906680)⟩,⟨powerIntervalFromScaled (378924520133486957/500000000000000000:ℚ) (6657527069025,6661540318250), powerIntervalFromScaled (230241073714286227/250000000000000000:ℚ) (8862042288624,8863628275973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815)⟩,⟨powerIntervalFromScaled (352108937376736957/500000000000000000:ℚ) (5977810062546,5982367816676), powerIntervalFromScaled (221980034976561227/250000000000000000:ℚ) (8399425148058,8401595541085)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (630932222129,639093180596), powerIntervalFromScaled (1401204777/4282912000:ℚ) (905189035919,915359430779)⟩,⟨powerIntervalFromScaled (56119968404549341/62500000000000000:ℚ) (8538581311639,8540579786265), powerIntervalFromScaled (972101986686400251/1000000000000000000:ℚ) (9593336881596,9593926856711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1128399793966,1139908906680), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1385023911533,1397817564185)⟩,⟨powerIntervalFromScaled (53104605070761841/62500000000000000:ℚ) (7873945973689,7876734314913), powerIntervalFromScaled (922355229502700251/1000000000000000000:ℚ) (8881687956948,8883248322387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2040331883158,2055471739033)⟩,⟨powerIntervalFromScaled (48994266477961841/62500000000000000:ℚ) (6996107554971,6999810545621), powerIntervalFromScaled (868966304300200251/1000000000000000000:ℚ) (8137661776398,8140146272442)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (905189035919,915359430779), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296)⟩,⟨powerIntervalFromScaled (227404530156525363/250000000000000000:ℚ) (8702306701473,8704098611927), powerIntervalFromScaled (979923039855350551/1000000000000000000:ℚ) (9706799665186,9707227551048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1385023911533,1397817564185), powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961)⟩,⟨powerIntervalFromScaled (216430602039900363/250000000000000000:ℚ) (8093126894733,8095663601247), powerIntervalFromScaled (931939552293950551/1000000000000000000:ℚ) (9017433565288,9018815142027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2040331883158,2055471739033), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020)⟩,⟨powerIntervalFromScaled (196624221888425363/250000000000000000:ℚ) (7030031849000,7033702396654), powerIntervalFromScaled (866408755131450551/1000000000000000000:ℚ) (8102543138980,8105068836520)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261)⟩,⟨powerIntervalFromScaled (453373872566148207/500000000000000000:ℚ) (8662043400896,8663886535420), powerIntervalFromScaled (973559245283797189/1000000000000000000:ℚ) (9614445626489,9615005595927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1983541108839,1998521942818)⟩,⟨powerIntervalFromScaled (434895298038298207/500000000000000000:ℚ) (8148990729216,8151461886150), powerIntervalFromScaled (929853309004497189/1000000000000000000:ℚ) (8987829678653,8989250505596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353)⟩,⟨powerIntervalFromScaled (387881426811548207/500000000000000000:ℚ) (6889702450585,6893505615452), powerIntervalFromScaled (850841708907897189/1000000000000000000:ℚ) (7889833224170,7892603626213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956)⟩,⟨powerIntervalFromScaled (444747193533438609/500000000000000000:ℚ) (8421284851228,8423428462393), powerIntervalFromScaled (476635850769560807/500000000000000000:ℚ) (9321909426129,9322879054711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1983541108839,1998521942818), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2326152991158,2341985184523)⟩,⟨powerIntervalFromScaled (431064426605088609/500000000000000000:ℚ) (8043882575009,8046476590895), powerIntervalFromScaled (458218589876660807/500000000000000000:ℚ) (8798196990208,8799865799042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392)⟩,⟨powerIntervalFromScaled (375970815911638609/500000000000000000:ℚ) (6581520640082,6585600080320), powerIntervalFromScaled (411294118398510807/500000000000000000:ℚ) (7508412887235,7511600674072)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (461187244448512769/500000000000000000:ℚ) (8881960075352,8883520085442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2326152991158,2341985184523), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (447537350442212769/500000000000000000:ℚ) (8498917616354,8500965437178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (392507737392562769/500000000000000000:ℚ) (7010611322012,7014300471921)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (51477517/75580800:ℚ) (4379183345080,4396034248942)⟩,⟨powerIntervalFromScaled (3440432875529/5000000000000:ℚ) (5777971125292,5782667752210), powerIntervalFromScaled (830888812529628719/1000000000000000000:ℚ) (7619845069280,7622913818133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (698613189/1070728000:ℚ) (3992996082930,4010082504049)⟩,⟨powerIntervalFromScaled (7266817495951/10000000000000:ℚ) (6259675903571,6264021044502), powerIntervalFromScaled (830888812529628719/1000000000000000000:ℚ) (7619845069280,7622913818133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5882235786316,5896771845954)⟩,⟨powerIntervalFromScaled (2690064077023/5000000000000:ℚ) (4027121937236,4032551161506), powerIntervalFromScaled (684229670274228719/1000000000000000000:ℚ) (5730512257886,5735240374689)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4379183345080,4396034248942), powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186)⟩,⟨powerIntervalFromScaled (274705088872089193/500000000000000000:ℚ) (4152915575677,4158324926020), powerIntervalFromScaled (373909437566801793/500000000000000000:ℚ) (6528641004714,6532765730340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3992996082930,4010082504049), powerIntervalFromScaled (232871063/321218400:ℚ) (5008151854692,5024285823613)⟩,⟨powerIntervalFromScaled (319080063500739193/500000000000000000:ℚ) (5173391003913,5178443918907), powerIntervalFromScaled (393218800674301793/500000000000000000:ℚ) (7029254310035,7032925603994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5882235786316,5896771845954), powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603)⟩,⟨powerIntervalFromScaled (200887152201239193/500000000000000000:ℚ) (2623778031412,2628983211165), powerIntervalFromScaled (298756815505001793/500000000000000000:ℚ) (4697182686901,4702443066905)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7659026894696,7668533551014)⟩,⟨powerIntervalFromScaled (418084701451349449/1000000000000000000:ℚ) (2781537798232,2786814910551), powerIntervalFromScaled (42262270653575659/62500000000000000:ℚ) (5632063989854,5636855568153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5008151854692,5024285823613), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6147121001291,6161049300144)⟩,⟨powerIntervalFromScaled (568833126538349449/1000000000000000000:ℚ) (4370104612069,4375466459656), powerIntervalFromScaled (47819336061256909/62500000000000000:ℚ) (6751320462923,6755250262520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9055559881761,9059739299114)⟩,⟨powerIntervalFromScaled (278964126641349449/1000000000000000000:ℚ) (1536239073061,1540507704012), powerIntervalFromScaled (33009655673450659/62500000000000000:ℚ) (3919313752843,3924755384776)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7659026894696,7668533551014), powerIntervalFromScaled (159992501/171316480:ℚ) (8632687948680,8638593488423)⟩,⟨powerIntervalFromScaled (100178999039163773/250000000000000000:ℚ) (2613643457410,2618843544394), powerIntervalFromScaled (277022290453924283/500000000000000000:ℚ) (4204417078239,4209816653907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6147121001291,6161049300144), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6763598912313,6775911360494)⟩,⟨powerIntervalFromScaled (146746052237388773/250000000000000000:ℚ) (4576230820943,4581532782936), powerIntervalFromScaled (352617585124174283/500000000000000000:ℚ) (5990484963756,5995033572767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9055559881761,9059739299114), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963717153738,9963885606068)⟩,⟨powerIntervalFromScaled (67046696098038773/250000000000000000:ℚ) (1449946684864,1454100054556), powerIntervalFromScaled (207195641100674283/500000000000000000:ℚ) (2745557361843,2750819263572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8632687948680,8638593488423), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (351321973365063489/1000000000000000000:ℚ) (2154855123961,2159759829901), powerIntervalFromScaled (260135637098513043/500000000000000000:ℚ) (3833778106561,3839226463565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6763598912313,6775911360494), powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441)⟩,⟨powerIntervalFromScaled (576162328514663489/1000000000000000000:ℚ) (4452971684861,4458311150564), powerIntervalFromScaled (353590088916863043/500000000000000000:ℚ) (6014742395537,6019273391858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963717153738,9963885606068), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621)⟩,⟨powerIntervalFromScaled (226520168296663489/1000000000000000000:ℚ) (1131761583959,1135420118484), powerIntervalFromScaled (193584176845613043/500000000000000000:ℚ) (2485018859563,2490149172183)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10764485887671,10768192088091)⟩,⟨powerIntervalFromScaled (152476787368090247/500000000000000000:ℚ) (1750739185232,1755263975568), powerIntervalFromScaled (489992949650323541/1000000000000000000:ℚ) (3510902137941,3516349855320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441), powerIntervalFromScaled (232871063/256974720:ℚ) (8091592754299,8099566315936)⟩,⟨powerIntervalFromScaled (285908075975840247/500000000000000000:ℚ) (4403772128857,4409125161237), powerIntervalFromScaled (715715153241623541/1000000000000000000:ℚ) (6121555718246,6126007445353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621), powerIntervalFromScaled (371798021/342632960:ℚ) (11910302236430,11920035852557)⟩,⟨powerIntervalFromScaled (94884599144790247/500000000000000000:ℚ) (872866896648,876025517386), powerIntervalFromScaled (365485849979223541/1000000000000000000:ℚ) (2283518202008,2288519158848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10764485887671,10768192088091), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885)⟩,⟨powerIntervalFromScaled (261894612382703571/1000000000000000000:ℚ) (1400306451609,1404390092682), powerIntervalFromScaled (463692986258711923/1000000000000000000:ℚ) (3237900384608,3243313363291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8091592754299,8099566315936), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8803506643842,8808726211928)⟩,⟨powerIntervalFromScaled (574122772278403571/1000000000000000000:ℚ) (4429861838254,4435207777249), powerIntervalFromScaled (730982299595911923/1000000000000000000:ℚ) (6314106981825,6318408874061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11910302236430,11920035852557), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453)⟩,⟨powerIntervalFromScaled (158117040725903571/1000000000000000000:ℚ) (667835726698,670518277516), powerIntervalFromScaled (349111351382811923/1000000000000000000:ℚ) (2134989443168,2139878289551)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13141029974088,13157814183049)⟩,⟨powerIntervalFromScaled (222426167818343823/1000000000000000000:ℚ) (1101875564383,1105481310688), powerIntervalFromScaled (55167358225428673/125000000000000000:ℚ) (3011465302208,3016823693038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8803506643842,8808726211928), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9547619243401,9549675234291)⟩,⟨powerIntervalFromScaled (583240062694143823/1000000000000000000:ℚ) (4533464516593,4538780054759), powerIntervalFromScaled (94138702943353673/125000000000000000:ℚ) (6596526306913,6600592781751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905)⟩,⟨powerIntervalFromScaled (131711150332743823/1000000000000000000:ℚ) (510776852572,513032237390), powerIntervalFromScaled (42268633120441173/125000000000000000:ℚ) (2037348338249,2042155200862)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13141029974088,13157814183049), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13774722326277,13795351572511)⟩,⟨powerIntervalFromScaled (50406717699367973/200000000000000000:ℚ) (1323628462352,1327599230105), powerIntervalFromScaled (369832290177485803/1000000000000000000:ℚ) (2323474569847,2328503201399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9547619243401,9549675234291), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931807420584,9932123516490)⟩,⟨powerIntervalFromScaled (127671278819787973/200000000000000000:ℚ) (5175725753016,5180777485856), powerIntervalFromScaled (729173363246185803/1000000000000000000:ℚ) (6291193401915,6295513585329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14605052704883,14630926707371)⟩,⟨powerIntervalFromScaled (33695215002167973/200000000000000000:ℚ) (733005959297,735848787518), powerIntervalFromScaled (279668517446185803/1000000000000000000:ℚ) (1541934103194,1546210083584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13774722326277,13795351572511), powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084)⟩,⟨powerIntervalFromScaled (237196384714156999/1000000000000000000:ℚ) (1210883854194,1214676568443), powerIntervalFromScaled (71900650717466453/200000000000000000:ℚ) (2228883262532,2233844696852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931807420584,9932123516490), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10322581824523,10324113385402)⟩,⟨powerIntervalFromScaled (649690025082356999/1000000000000000000:ℚ) (5311115317800,5316095854474), powerIntervalFromScaled (148758948831326453/200000000000000000:ℚ) (6477157577316,6481325783664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14605052704883,14630926707371), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370)⟩,⟨powerIntervalFromScaled (161216595485556999/1000000000000000000:ℚ) (687132464569,689863417786), powerIntervalFromScaled (55294043145346453/200000000000000000:ℚ) (1516129737348,1520372165909)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15089920939966,15118961120407)⟩,⟨powerIntervalFromScaled (4466581757943343/20000000000000000:ℚ) (1108444927659,1112062379568), powerIntervalFromScaled (350162555467883207/1000000000000000000:ℚ) (2144428746509,2149325162674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10322581824523,10324113385402), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10721070390863,10724559109100)⟩,⟨powerIntervalFromScaled (13255385780557343/20000000000000000:ℚ) (5468734645423,5473625867522), powerIntervalFromScaled (760338035329683207/1000000000000000000:ℚ) (6689634317058,6693619218662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15765188365953,15798759646594)⟩,⟨powerIntervalFromScaled (3106984705569343/20000000000000000:ℚ) (650753009193,653392020820), powerIntervalFromScaled (274674583527583207/1000000000000000000:ℚ) (1501703237563,1505926625042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15089920939966,15118961120407), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15771522479063,15805136915596)⟩,⟨powerIntervalFromScaled (210443162514441069/1000000000000000000:ℚ) (1015880629410,1019327651602), powerIntervalFromScaled (170910091005274693/500000000000000000:ℚ) (2069884724659,2074719660952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10721070390863,10724559109100), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11127609139584,11133166231898)⟩,⟨powerIntervalFromScaled (677640230884241069/1000000000000000000:ℚ) (5649718855928,5654499239765), powerIntervalFromScaled (389352618460424693/500000000000000000:ℚ) (6928079452651,6931846766239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15765188365953,15798759646594), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078)⟩,⟨powerIntervalFromScaled (150887405866241069/1000000000000000000:ℚ) (623513669206,626081870110), powerIntervalFromScaled (137146719705924693/500000000000000000:ℚ) (1498646699024,1502866025950)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15771522479063,15805136915596), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16469187603348,16507627621151)⟩,⟨powerIntervalFromScaled (198549585151363693/1000000000000000000:ℚ) (932760997894,936044333193), powerIntervalFromScaled (83621426505317807/250000000000000000:ℚ) (2005044834086,2009823061862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11127609139584,11133166231898), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11542217696356,11549956073651)⟩,⟨powerIntervalFromScaled (694316739901363693/1000000000000000000:ℚ) (5854895504758,5859539867272), powerIntervalFromScaled (199719259992292807/250000000000000000:ℚ) (7192995984290,7196507326982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16972674323541,17014683594918)⟩,⟨powerIntervalFromScaled (147843987774663693/1000000000000000000:ℚ) (605147797649,607667262052), powerIntervalFromScaled (68834536652142807/250000000000000000:ℚ) (1507029329911,1511259770964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16469187603348,16507627621151), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800)⟩,⟨powerIntervalFromScaled (93829441621857593/500000000000000000:ℚ) (858661500126,861789661696), powerIntervalFromScaled (41021039854751907/125000000000000000:ℚ) (1949726042138,1954453434494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11542217696356,11549956073651), powerIntervalFromScaled (232871063/214145600:ℚ) (11964915397950,11974949643994)⟩,⟨powerIntervalFromScaled (356406100162157593/500000000000000000:ℚ) (6085158733868,6089637784508), powerIntervalFromScaled (102608163692151907/125000000000000000:ℚ) (7485348824784,7488560945451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16972674323541,17014683594918), powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214)⟩,⟨powerIntervalFromScaled (73115685601157593/500000000000000000:ℚ) (595487413110,597980911594), powerIntervalFromScaled (34727455852339407/125000000000000000:ℚ) (1527000228395,1531256869958)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17912890050173,17961751237411)⟩,⟨powerIntervalFromScaled (88890584727788029/500000000000000000:ℚ) (793167818652,796150943100), powerIntervalFromScaled (20179803672362821/62500000000000000:ℚ) (1903771929781,1908455325546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11964915397950,11974949643994), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12395721301280,12408167652005)⟩,⟨powerIntervalFromScaled (366569763998088029/500000000000000000:ℚ) (6341466993165,6345746883606), powerIntervalFromScaled (52792594110025321/62500000000000000:ℚ) (7806158607881,7809022957503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304)⟩,⟨powerIntervalFromScaled (73030746083138029/500000000000000000:ℚ) (594472638070,596963395520), powerIntervalFromScaled (17609280650569071/62500000000000000:ℚ) (1558789881744,1563087432151)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17912890050173,17961751237411), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147)⟩,⟨powerIntervalFromScaled (168926172322892747/1000000000000000000:ℚ) (735881122075,738730817336), powerIntervalFromScaled (159309918231651539/500000000000000000:ℚ) (1867055814925,1871702878405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12395721301280,12408167652005), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12834654192017,12849630515408)⟩,⟨powerIntervalFromScaled (755311203096792747/1000000000000000000:ℚ) (6624840470370,6628882343318), powerIntervalFromScaled (435168355676301539/500000000000000000:ℚ) (8156499226258,8158961529581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321)⟩,⟨powerIntervalFromScaled (147345864805492747/1000000000000000000:ℚ) (602158507903,604669962109), powerIntervalFromScaled (143567431745851539/500000000000000000:ℚ) (1602710388286,1607062880261)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19421383554065,19481718727969)⟩,⟨powerIntervalFromScaled (2013790796033363/12500000000000000:ℚ) (686423822309,689153012397), powerIntervalFromScaled (4928210278903651/15625000000000000:ℚ) (1839483663149,1844102739976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12834654192017,12849630515408), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13281732592805,13299358369350)⟩,⟨powerIntervalFromScaled (9741741244307113/12500000000000000:ℚ) (6936358309922,6940117848199), powerIntervalFromScaled (28057551762179177/31250000000000000:ℚ) (8537495267370,8539495096796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121)⟩,⟨powerIntervalFromScaled (1876195129593363/12500000000000000:ℚ) (618718669454,621274224606), powerIntervalFromScaled (9187144134441677/31250000000000000:ℚ) (1659154466596,1663574951591)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19421383554065,19481718727969), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19808671052032,19872042830157)⟩,⟨powerIntervalFromScaled (19376833596430381/100000000000000000:ℚ) (899989398407,903205226595), powerIntervalFromScaled (275870093681266801/1000000000000000000:ℚ) (1511303340026,1515539421138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13281732592805,13299358369350), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13508332077809,13527327884808)⟩,⟨powerIntervalFromScaled (82823983049920381/100000000000000000:ℚ) (7584226677152,7587333739418), powerIntervalFromScaled (889835189807266801/1000000000000000000:ℚ) (8426019556740,8428157356015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19863818812157,19927625904118)⟩,⟨powerIntervalFromScaled (18821002856820381/100000000000000000:ℚ) (862364320314,865500454843), powerIntervalFromScaled (264947714310566801/1000000000000000000:ℚ) (1424324216212,1428441914891)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19808671052032,19872042830157), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (191185619703402929/1000000000000000000:ℚ) (882442945851,885621905531), powerIntervalFromScaled (137256447398512769/500000000000000000:ℚ) (1500406352385,1504628018105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13508332077809,13527327884808), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (842099647888402929/1000000000000000000:ℚ) (7771173585472,7774076822710), powerIntervalFromScaled (452273396109662769/500000000000000000:ℚ) (8631210525995,8633092699817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19863818812157,19927625904118), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (191185619703402929/1000000000000000000:ℚ) (882442945851,885621905531), powerIntervalFromScaled (134499059392262769/500000000000000000:ℚ) (1456387444962,1460549675230)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T15Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T15Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (415781385875159753/500000000000000000:ℚ) (7628915648279,7631974600836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515)⟩,⟨powerIntervalFromScaled (273384865841736957/500000000000000000:ℚ) (4123663194699,4129077676505), powerIntervalFromScaled (186670256209086227/250000000000000000:ℚ) (6514070556725,6518207649104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121), powerIntervalFromScaled (232871063/642436800:ℚ) (1128399793966,1139908906680)⟩,⟨powerIntervalFromScaled (378924520133486957/500000000000000000:ℚ) (6657527069025,6661540318250), powerIntervalFromScaled (230241073714286227/250000000000000000:ℚ) (8862042288624,8863628275973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815)⟩,⟨powerIntervalFromScaled (352108937376736957/500000000000000000:ℚ) (5977810062546,5982367816676), powerIntervalFromScaled (221980034976561227/250000000000000000:ℚ) (8399425148058,8401595541085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (35820862054043091/62500000000000000:ℚ) (4418669684878,4424018694792), powerIntervalFromScaled (747074214250650551/1000000000000000000:ℚ) (6519104269832,6523237095265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1128399793966,1139908906680), powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961)⟩,⟨powerIntervalFromScaled (51316548247161841/62500000000000000:ℚ) (7488017782841,7491227092987), powerIntervalFromScaled (957601964050650551/1000000000000000000:ℚ) (9384107737766,9384991388133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1662289045991,1676220561815), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020)⟩,⟨powerIntervalFromScaled (46364953209293091/62500000000000000:ℚ) (6452186546276,6456375624278), powerIntervalFromScaled (904213038848150551/1000000000000000000:ℚ) (8626538074908,8628426150590)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701)⟩,⟨powerIntervalFromScaled (301583564194148207/500000000000000000:ℚ) (4762537883622,4767773868264), powerIntervalFromScaled (682227647750197189/1000000000000000000:ℚ) (5705926747814,5710670949114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1983541108839,1998521942818)⟩,⟨powerIntervalFromScaled (434895298038298207/500000000000000000:ℚ) (8148990729216,8151461886150), powerIntervalFromScaled (929853309004497189/1000000000000000000:ℚ) (8987829678653,8989250505596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2460062959660,2476161862020), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353)⟩,⟨powerIntervalFromScaled (387881426811548207/500000000000000000:ℚ) (6889702450585,6893505615452), powerIntervalFromScaled (850841708907897189/1000000000000000000:ℚ) (7889833224170,7892603626213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701), powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886)⟩,⟨powerIntervalFromScaled (288324155386938609/500000000000000000:ℚ) (4458483909807,4463821805214), powerIntervalFromScaled (324987435240810807/500000000000000000:ℚ) (5314532350214,5319511023341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1983541108839,1998521942818), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2326152991158,2341985184523)⟩,⟨powerIntervalFromScaled (431064426605088609/500000000000000000:ℚ) (8043882575009,8046476590895), powerIntervalFromScaled (458218589876660807/500000000000000000:ℚ) (8798196990208,8799865799042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2922030538402,2938799367353), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392)⟩,⟨powerIntervalFromScaled (375970815911638609/500000000000000000:ℚ) (6581520640082,6585600080320), powerIntervalFromScaled (411294118398510807/500000000000000000:ℚ) (7508412887235,7511600674072)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (304799004752612769/500000000000000000:ℚ) (4837228427112,4842434906716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2326152991158,2341985184523), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (447537350442212769/500000000000000000:ℚ) (8498917616354,8500965437178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3426745252151,3443857398392), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (392507737392562769/500000000000000000:ℚ) (7010611322012,7014300471921)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7624436260782,7634060705728)⟩,⟨powerIntervalFromScaled (56919363973/156250000000:ℚ) (2272508095233,2277501244850), powerIntervalFromScaled (506885404686828719/1000000000000000000:ℚ) (3689921806235,3695375065497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (698613189/1070728000:ℚ) (3992996082930,4010082504049)⟩,⟨powerIntervalFromScaled (7266817495951/10000000000000:ℚ) (6259675903571,6264021044502), powerIntervalFromScaled (830888812529628719/1000000000000000000:ℚ) (7619845069280,7622913818133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5882235786316,5896771845954)⟩,⟨powerIntervalFromScaled (2690064077023/5000000000000:ℚ) (4027121937236,4032551161506), powerIntervalFromScaled (684229670274228719/1000000000000000000:ℚ) (5730512257886,5735240374689)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7624436260782,7634060705728), powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895)⟩,⟨powerIntervalFromScaled (118249858986639193/500000000000000000:ℚ) (1205669061012,1209453173540), powerIntervalFromScaled (211646791781701793/500000000000000000:ℚ) (2832534336405,2837831827869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3992996082930,4010082504049), powerIntervalFromScaled (232871063/321218400:ℚ) (5008151854692,5024285823613)⟩,⟨powerIntervalFromScaled (319080063500739193/500000000000000000:ℚ) (5173391003913,5178443918907), powerIntervalFromScaled (393218800674301793/500000000000000000:ℚ) (7029254310035,7032925603994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5882235786316,5896771845954), powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603)⟩,⟨powerIntervalFromScaled (200887152201239193/500000000000000000:ℚ) (2623778031412,2628983211165), powerIntervalFromScaled (298756815505001793/500000000000000000:ℚ) (4697182686901,4702443066905)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717)⟩,⟨powerIntervalFromScaled (127153032881049449/1000000000000000000:ℚ) (485051452326,487230539437), powerIntervalFromScaled (22641339880781909/62500000000000000:ℚ) (2254019509727,2258999371091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5008151854692,5024285823613), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6147121001291,6161049300144)⟩,⟨powerIntervalFromScaled (568833126538349449/1000000000000000000:ℚ) (4370104612069,4375466459656), powerIntervalFromScaled (47819336061256909/62500000000000000:ℚ) (6751320462923,6755250262520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7377700716741,7388144049603), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9055559881761,9059739299114)⟩,⟨powerIntervalFromScaled (278964126641349449/1000000000000000000:ℚ) (1536239073061,1540507704012), powerIntervalFromScaled (33009655673450659/62500000000000000:ℚ) (3919313752843,3924755384776)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124)⟩,⟨powerIntervalFromScaled (31211514121638773/250000000000000000:ℚ) (472193577714,474333776976), powerIntervalFromScaled (131219299062774283/500000000000000000:ℚ) (1404576281325,1408666021453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6147121001291,6161049300144), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6763598912313,6775911360494)⟩,⟨powerIntervalFromScaled (146746052237388773/250000000000000000:ℚ) (4576230820943,4581532782936), powerIntervalFromScaled (352617585124174283/500000000000000000:ℚ) (5990484963756,5995033572767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9055559881761,9059739299114), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963717153738,9963885606068)⟩,⟨powerIntervalFromScaled (67046696098038773/250000000000000000:ℚ) (1449946684864,1454100054556), powerIntervalFromScaled (207195641100674283/500000000000000000:ℚ) (2745557361843,2750819263572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (93412502623063489/1000000000000000000:ℚ) (308521796856,310115601516), powerIntervalFromScaled (122251950131163043/500000000000000000:ℚ) (1266012606280,1269894243880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6763598912313,6775911360494), powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441)⟩,⟨powerIntervalFromScaled (576162328514663489/1000000000000000000:ℚ) (4452971684861,4458311150564), powerIntervalFromScaled (353590088916863043/500000000000000000:ℚ) (6014742395537,6019273391858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963717153738,9963885606068), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621)⟩,⟨powerIntervalFromScaled (226520168296663489/1000000000000000000:ℚ) (1131761583959,1135420118484), powerIntervalFromScaled (193584176845613043/500000000000000000:ℚ) (2485018859563,2490149172183)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254)⟩,⟨powerIntervalFromScaled (34151589609940247/500000000000000000:ℚ) (194888917067,196029041214), powerIntervalFromScaled (233087526753723541/1000000000000000000:ℚ) (1180231441898,1183973112983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441), powerIntervalFromScaled (232871063/256974720:ℚ) (8091592754299,8099566315936)⟩,⟨powerIntervalFromScaled (285908075975840247/500000000000000000:ℚ) (4403772128857,4409125161237), powerIntervalFromScaled (715715153241623541/1000000000000000000:ℚ) (6121555718246,6126007445353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621), powerIntervalFromScaled (371798021/342632960:ℚ) (11910302236430,11920035852557)⟩,⟨powerIntervalFromScaled (94884599144790247/500000000000000000:ℚ) (872866896648,876025517386), powerIntervalFromScaled (365485849979223541/1000000000000000000:ℚ) (2283518202008,2288519158848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778)⟩,⟨powerIntervalFromScaled (49697119893403571/1000000000000000000:ℚ) (122219415478,123019412588), powerIntervalFromScaled (228336713117511923/1000000000000000000:ℚ) (1145103612950,1148785333776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8091592754299,8099566315936), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8803506643842,8808726211928)⟩,⟨powerIntervalFromScaled (574122772278403571/1000000000000000000:ℚ) (4429861838254,4435207777249), powerIntervalFromScaled (730982299595911923/1000000000000000000:ℚ) (6314106981825,6318408874061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11910302236430,11920035852557), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453)⟩,⟨powerIntervalFromScaled (158117040725903571/1000000000000000000:ℚ) (667835726698,670518277516), powerIntervalFromScaled (349111351382811923/1000000000000000000:ℚ) (2134989443168,2139878289551)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351)⟩,⟨powerIntervalFromScaled (85748433388143823/1000000000000000000:ℚ) (272103270480,273559833775), powerIntervalFromScaled (91229249736414603/500000000000000000:ℚ) (823974322265,827026629734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8803506643842,8808726211928), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9171526540348,9175216426556)⟩,⟨powerIntervalFromScaled (620685943467643823/1000000000000000000:ℚ) (4966873315674,4972024542202), powerIntervalFromScaled (352591952035364603/500000000000000000:ℚ) (5989846012900,5994395083874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12953112229675,12968783527453), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13492031111582,13510927762094)⟩,⟨powerIntervalFromScaled (187114809913843823/1000000000000000000:ℚ) (855011173438,858131451877), powerIntervalFromScaled (145111672743714603/500000000000000000:ℚ) (1628068567861,1632451965147)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849)⟩,⟨powerIntervalFromScaled (20789123639686261/250000000000000000:ℚ) (260120607254,261530473846), powerIntervalFromScaled (22940067361916173/125000000000000000:ℚ) (831021183412,834089073554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9171526540348,9175216426556), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9547619243401,9549675234291)⟩,⟨powerIntervalFromScaled (157160649478636261/250000000000000000:ℚ) (5060576301338,5065684465647), powerIntervalFromScaled (89538454237028673/125000000000000000:ℚ) (6128992681273,6133438785913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13492031111582,13510927762094), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905)⟩,⟨powerIntervalFromScaled (44278421388286261/250000000000000000:ℚ) (788802111487,791775289605), powerIntervalFromScaled (35532147096603673/125000000000000000:ℚ) (1579197360781,1583520664740)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086)⟩,⟨powerIntervalFromScaled (16457031427867973/200000000000000000:ℚ) (256131145626,257525284877), powerIntervalFromScaled (186310782308985803/1000000000000000000:ℚ) (849625823952,852734430088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9547619243401,9549675234291), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931807420584,9932123516490)⟩,⟨powerIntervalFromScaled (127671278819787973/200000000000000000:ℚ) (5175725753016,5180777485856), powerIntervalFromScaled (729173363246185803/1000000000000000000:ℚ) (6291193401915,6295513585329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14042667701401,14064964357905), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14605052704883,14630926707371)⟩,⟨powerIntervalFromScaled (33695215002167973/200000000000000000:ℚ) (733005959297,735848787518), powerIntervalFromScaled (279668517446185803/1000000000000000000:ℚ) (1541934103194,1546210083584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925)⟩,⟨powerIntervalFromScaled (83150456530056999/1000000000000000000:ℚ) (260092894335,261502651992), powerIntervalFromScaled (38168681696326453/200000000000000000:ℚ) (880126299124,883300352597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931807420584,9932123516490), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10322581824523,10324113385402)⟩,⟨powerIntervalFromScaled (649690025082356999/1000000000000000000:ℚ) (5311115317800,5316095854474), powerIntervalFromScaled (148758948831326453/200000000000000000:ℚ) (6477157577316,6481325783664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14605052704883,14630926707371), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370)⟩,⟨powerIntervalFromScaled (161216595485556999/1000000000000000000:ℚ) (687132464569,689863417786), powerIntervalFromScaled (55294043145346453/200000000000000000:ℚ) (1516129737348,1520372165909)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806)⟩,⟨powerIntervalFromScaled (1715355443145343/20000000000000000:ℚ) (272193318705,273650229905), powerIntervalFromScaled (197132033666283207/1000000000000000000:ℚ) (923005933744,926269355733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10322581824523,10324113385402), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10721070390863,10724559109100)⟩,⟨powerIntervalFromScaled (13255385780557343/20000000000000000:ℚ) (5468734645423,5473625867522), powerIntervalFromScaled (760338035329683207/1000000000000000000:ℚ) (6689634317058,6693619218662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15179216342544,15208847681370), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15765188365953,15798759646594)⟩,⟨powerIntervalFromScaled (3106984705569343/20000000000000000:ℚ) (650753009193,653392020820), powerIntervalFromScaled (274674583527583207/1000000000000000000:ℚ) (1501703237563,1505926625042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806), powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993)⟩,⟨powerIntervalFromScaled (90151880574741069/1000000000000000000:ℚ) (292850016914,294385593996), powerIntervalFromScaled (102594877788424693/500000000000000000:ℚ) (978888196901,982263668169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10721070390863,10724559109100), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11127609139584,11133166231898)⟩,⟨powerIntervalFromScaled (677640230884241069/1000000000000000000:ℚ) (5649718855928,5654499239765), powerIntervalFromScaled (389352618460424693/500000000000000000:ℚ) (6928079452651,6931846766239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15765188365953,15798759646594), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078)⟩,⟨powerIntervalFromScaled (150887405866241069/1000000000000000000:ℚ) (623513669206,626081870110), powerIntervalFromScaled (137146719705924693/500000000000000000:ℚ) (1498646699024,1502866025950)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581)⟩,⟨powerIntervalFromScaled (96317002308363693/1000000000000000000:ℚ) (322699132158,324344590206), powerIntervalFromScaled (53757298091117807/250000000000000000:ℚ) (1048528723399,1052037230215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11127609139584,11133166231898), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11542217696356,11549956073651)⟩,⟨powerIntervalFromScaled (694316739901363693/1000000000000000000:ℚ) (5854895504758,5859539867272), powerIntervalFromScaled (199719259992292807/250000000000000000:ℚ) (7192995984290,7196507326982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16362998073190,16400694482078), powerIntervalFromScaled (21936083239/17131648000:ℚ) (16972674323541,17014683594918)⟩,⟨powerIntervalFromScaled (147843987774663693/1000000000000000000:ℚ) (605147797649,607667262052), powerIntervalFromScaled (68834536652142807/250000000000000000:ℚ) (1507029329911,1511259770964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249)⟩,⟨powerIntervalFromScaled (52138421699407593/500000000000000000:ℚ) (362574422465,364360319445), powerIntervalFromScaled (28332814666614407/125000000000000000:ℚ) (1132805299698,1136465656413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11542217696356,11549956073651), powerIntervalFromScaled (232871063/214145600:ℚ) (11964915397950,11974949643994)⟩,⟨powerIntervalFromScaled (356406100162157593/500000000000000000:ℚ) (6085158733868,6089637784508), powerIntervalFromScaled (102608163692151907/125000000000000000:ℚ) (7485348824784,7488560945451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (16972674323541,17014683594918), powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214)⟩,⟨powerIntervalFromScaled (73115685601157593/500000000000000000:ℚ) (595487413110,597980911594), powerIntervalFromScaled (34727455852339407/125000000000000000:ℚ) (1527000228395,1531256869958)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18277072553433,18328650865852)⟩,⟨powerIntervalFromScaled (70545603305738029/500000000000000000:ℚ) (565028060728,567438145955), powerIntervalFromScaled (20672808069312713/100000000000000000:ℚ) (989675192067,993071738460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11964915397950,11974949643994), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12179303644034,12190529310459)⟩,⟨powerIntervalFromScaled (377451681075388029/500000000000000000:ℚ) (6619592378858,6623638825364), powerIntervalFromScaled (81130809646292713/100000000000000000:ℚ) (7357821923636,7361166684980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17594245551463,17640757935214), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17909500554904,17958336616122)⟩,⟨powerIntervalFromScaled (89061315792238029/500000000000000000:ℚ) (795404131342,798392336919), powerIntervalFromScaled (24837508111162713/100000000000000000:ℚ) (1295532222139,1299460000870)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18277072553433,18328650865852), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18545513575373,18599116607795)⟩,⟨powerIntervalFromScaled (73434559350923399/500000000000000000:ℚ) (599301922094,601805701107), powerIntervalFromScaled (13341611888256571/62500000000000000:ℚ) (1037361887178,1040849536177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12179303644034,12190529310459), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12395721301280,12408167652005)⟩,⟨powerIntervalFromScaled (382982007140423399/500000000000000000:ℚ) (6762388643185,6766308467496), powerIntervalFromScaled (51452667572000321/62500000000000000:ℚ) (7517179563369,7520358073376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17909500554904,17958336616122), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304)⟩,⟨powerIntervalFromScaled (89442989225473399/500000000000000000:ℚ) (800410707742,803410254966), powerIntervalFromScaled (15638936879062821/62500000000000000:ℚ) (1309699614918,1313649182427)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18545513575373,18599116607795), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18816040610304,18871702604881)⟩,⟨powerIntervalFromScaled (153103994149492747/1000000000000000000:ℚ) (636999513107,639602987681), powerIntervalFromScaled (110328780315117243/500000000000000000:ℚ) (1089043834748,1092626548914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12395721301280,12408167652005), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12614170709486,12627867211813)⟩,⟨powerIntervalFromScaled (777487533456292747/1000000000000000000:ℚ) (6912188920830,6915971117402), powerIntervalFromScaled (417818394019767243/500000000000000000:ℚ) (7683819501297,7686818817319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18227739779889,18278948010304), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18548966667060,18602595864222)⟩,⟨powerIntervalFromScaled (180014668215392747/1000000000000000000:ℚ) (807831770403,810848043485), powerIntervalFromScaled (126217470089317243/500000000000000000:ℚ) (1326722389959,1330697837194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18816040610304,18871702604881), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447)⟩,⟨powerIntervalFromScaled (159797365206643203/1000000000000000000:ℚ) (678275113282,680983950727), powerIntervalFromScaled (114152390225101539/500000000000000000:ℚ) (1144868646465,1148549960961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12614170709486,12627867211813), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12834654192017,12849630515408)⟩,⟨powerIntervalFromScaled (789475414710543203/1000000000000000000:ℚ) (7069130481959,7072763337784), powerIntervalFromScaled (424245885266001539/500000000000000000:ℚ) (7857880277066,7860686710733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18548966667060,18602595864222), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321)⟩,⟨powerIntervalFromScaled (181510076419243203/1000000000000000000:ℚ) (817697507679,820735859958), powerIntervalFromScaled (127506087387301539/500000000000000000:ℚ) (1346644405934,1350649729403)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19363360616737,19423243965523)⟩,⟨powerIntervalFromScaled (2086884249090863/12500000000000000:ℚ) (723289025180,726108521160), powerIntervalFromScaled (236408816358308747/1000000000000000000:ℚ) (1204989159578,1208772148156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12834654192017,12849630515408), powerIntervalFromScaled (232871063/205579776:ℚ) (13057174056047,13073460070922)⟩,⟨powerIntervalFromScaled (10024114117342113/12500000000000000:ℚ) (7233354040141,7236825106810), powerIntervalFromScaled (861808960705108747/1000000000000000000:ℚ) (8039503566118,8042102656635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18873184632893,18929283898321), powerIntervalFromScaled (371798021/274106368:ℚ) (19200397070057,19259015807426)⟩,⟨powerIntervalFromScaled (2292169446712113/12500000000000000:ℚ) (830044779343,833110515681), powerIntervalFromScaled (257955916617508747/1000000000000000000:ℚ) (1369514870242,1373553952924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19363360616737,19423243965523), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19640157508588,19702203598980)⟩,⟨powerIntervalFromScaled (87282801472524389/500000000000000000:ℚ) (772207034486,775142075213), powerIntervalFromScaled (7655344184929177/31250000000000000:ℚ) (1269563064638,1273450305400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13057174056047,13073460070922), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13281732592805,13299358369350)⟩,⟨powerIntervalFromScaled (407425062954024389/500000000000000000:ℚ) (7405003662163,7408299727996), powerIntervalFromScaled (27362177187085427/31250000000000000:ℚ) (8228834095029,8231210582583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19200397070057,19259015807426), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121)⟩,⟨powerIntervalFromScaled (92803218365474389/500000000000000000:ℚ) (844917055386,848015414141), powerIntervalFromScaled (8164605268304177/31250000000000000:ℚ) (1395388258476,1399464850430)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19640157508588,19702203598980), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19919048254413,19983292027680)⟩,⟨powerIntervalFromScaled (18264341621200381/100000000000000000:ℚ) (825199910229,828254934237), powerIntervalFromScaled (253992698228966801/1000000000000000000:ℚ) (1338752552764,1342746093800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13281732592805,13299358369350), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13508332077809,13527327884808)⟩,⟨powerIntervalFromScaled (82823983049920381/100000000000000000:ℚ) (7584226677152,7587333739418), powerIntervalFromScaled (889835189807266801/1000000000000000000:ℚ) (8426019556740,8428157356015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19530607347772,19591795261121), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19863818812157,19927625904118)⟩,⟨powerIntervalFromScaled (18821002856820381/100000000000000000:ℚ) (862364320314,865500454843), powerIntervalFromScaled (264947714310566801/1000000000000000000:ℚ) (1424324216212,1428441914891)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19919048254413,19983292027680), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (191185619703402929/1000000000000000000:ℚ) (882442945851,885621905531), powerIntervalFromScaled (131737587279462769/500000000000000000:ℚ) (1412723983561,1416825308549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13508332077809,13527327884808), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (842099647888402929/1000000000000000000:ℚ) (7771173585472,7774076822710), powerIntervalFromScaled (452273396109662769/500000000000000000:ℚ) (8631210525995,8633092699817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19863818812157,19927625904118), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (191185619703402929/1000000000000000000:ℚ) (882442945851,885621905531), powerIntervalFromScaled (134499059392262769/500000000000000000:ℚ) (1456387444962,1460549675230)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T15Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T15Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T15Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T15Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T15Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T15Pack4Fast.wy smallRowParametersB4T15Pack4Fast.wz smallRowParametersB4T15Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7885804273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3333780273129/8000000000000:ℚ)):ℝ)*|v|^p+(((12653/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6760792273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6487488273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-254819/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7915779273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6830299273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-226951/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8112700273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7812148273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-122401/200000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB4T12Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB4T13Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB4T14Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB4T15Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
